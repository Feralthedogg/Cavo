use super::{MAX_COMPLETIONS, Module, NameQuery, SourceFile, Span, Visibility, Workspace};
use super::{item_names, quote, range, same_module};
use crate::symbol::Interner;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    sync::OnceLock,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ExportSource {
    Bundled,
    Local,
    Dependency,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Export<'a> {
    namespace: Cow<'a, str>,
    name: &'a str,
    kind: u8,
    source: ExportSource,
}

impl Workspace {
    pub(super) fn import_items(
        &self,
        module: &Module,
        source: &SourceFile,
        query: &NameQuery<'_>,
    ) -> Vec<String> {
        let insertion = self.import_point(module);
        if insertion >= query.path.start {
            return Vec::new();
        }
        let edits = ImportEdits::new(source, insertion, query);
        let scope = ImportScope::new(self, module);
        let project = self.project_exports(module, &scope, query.prefix);
        let bundled = bundled_exports()
            .iter()
            .filter(|&&(_, name, _)| name.starts_with(query.prefix) && !scope.roots.contains("std"))
            .map(|&(namespace, name, kind)| Export {
                namespace: Cow::Borrowed(namespace),
                name,
                kind,
                source: ExportSource::Bundled,
            });
        bundled
            .chain(project)
            .filter_map(|export| export.completion(query, &scope, &edits))
            .take(MAX_COMPLETIONS + 1)
            .collect()
    }

    fn import_point(&self, module: &Module) -> u32 {
        module
            .imports
            .last()
            .map(|import| import.span)
            .or(module.declaration)
            .and_then(|span| self.original_span(span))
            .map_or(0, |(_, _, span)| span.end)
    }

    fn project_exports<'a>(
        &'a self,
        module: &Module,
        scope: &ImportScope<'a>,
        prefix: &str,
    ) -> BTreeSet<Export<'a>> {
        let ast = &self.compilation.ast;
        let symbols = &self.compilation.symbols;
        let mut exports = BTreeSet::new();
        for other in ast.modules.iter().filter(|m| self.uri(m.file).is_some()) {
            if same_module(other, module) {
                continue;
            }
            let Some((namespace, source)) = scope.namespace(other, symbols) else {
                continue;
            };
            let visibility = if scope.package.is_some() && source == ExportSource::Local {
                Visibility::Package
            } else {
                Visibility::Public
            };
            item_names(ast, other, visibility, |name, kind| {
                let name = symbols.get(name.symbol);
                if name.starts_with(prefix) {
                    exports.insert(Export {
                        namespace: Cow::Owned(namespace.clone()),
                        name,
                        kind,
                        source,
                    });
                }
            });
        }
        exports
    }
}

struct ImportScope<'a> {
    package: Option<&'a str>,
    dependencies: BTreeMap<&'a str, &'a str>,
    roots: BTreeSet<&'a str>,
    imports: BTreeSet<&'a str>,
}

impl<'a> ImportScope<'a> {
    fn new(workspace: &'a Workspace, module: &Module) -> Self {
        let symbols = &workspace.compilation.symbols;
        let package = module
            .name
            .first()
            .map(|name| symbols.get(name.symbol))
            .filter(|name| name.starts_with("__cavo_pkg_"));
        let mut scope = Self {
            package,
            dependencies: BTreeMap::new(),
            roots: BTreeSet::new(),
            imports: BTreeSet::new(),
        };
        if let Some(key) = &workspace.package_key
            && let Some(package) = package
        {
            for (alias, namespace) in key.dependency_namespaces(package) {
                scope.dependencies.entry(namespace).or_insert(alias);
                scope.roots.insert(alias);
            }
        }
        for peer in workspace
            .compilation
            .ast
            .modules
            .iter()
            .filter(|m| workspace.uri(m.file).is_some())
        {
            let path = peer.name.as_slice();
            let root = match package {
                None => path.first(),
                Some(package)
                    if path
                        .first()
                        .is_some_and(|name| symbols.get(name.symbol) == package) =>
                {
                    path.get(1)
                }
                Some(_) => None,
            };
            scope
                .roots
                .extend(root.map(|name| symbols.get(name.symbol)));
            if same_module(peer, module) {
                scope.imports.extend(
                    peer.imports.iter().filter_map(|import| {
                        import.path.last().map(|name| symbols.get(name.symbol))
                    }),
                );
            }
        }
        scope
    }

    fn namespace(&self, module: &Module, symbols: &Interner) -> Option<(String, ExportSource)> {
        let names = module.name.iter().map(|name| symbols.get(name.symbol));
        let mut path = names;
        let dependency = if let Some(package) = self.package {
            let owner = path.next()?;
            if owner == package {
                None
            } else {
                Some(*self.dependencies.get(owner)?)
            }
        } else {
            None
        };
        let path = dependency.into_iter().chain(path).collect::<Vec<_>>();
        let source = if dependency.is_some() {
            ExportSource::Dependency
        } else {
            ExportSource::Local
        };
        (!path.is_empty()).then(|| (path.join("::"), source))
    }
}

impl Export<'_> {
    fn completion(
        &self,
        query: &NameQuery<'_>,
        scope: &ImportScope<'_>,
        edits: &ImportEdits,
    ) -> Option<String> {
        let namespace = self.namespace.as_ref();
        let alias = namespace.rsplit("::").next()?;
        if !query.qualifier.is_empty() && query.qualifier != alias && query.qualifier != namespace {
            return None;
        }
        let occupied = scope.imports.contains(alias)
            || query
                .scope
                .as_ref()
                .is_some_and(|scope| scope.has_qualifier(alias))
            || (scope.roots.contains(alias)
                && (self.source == ExportSource::Dependency || alias != namespace));
        let add_import = match self.source {
            ExportSource::Dependency => {
                !occupied && alias != namespace && query.qualifier != namespace
            }
            _ if occupied => return None,
            _ => true,
        };
        let qualifier = if add_import && query.qualifier != namespace {
            alias
        } else {
            namespace
        };
        Some(edits.completion(self, query, qualifier, add_import))
    }
}

struct ImportEdits {
    name_range: String,
    path_range: String,
    import_range: String,
    before: &'static str,
    after: &'static str,
}

impl ImportEdits {
    fn new(source: &SourceFile, insertion: u32, query: &NameQuery<'_>) -> Self {
        let newline = import_newline(source, insertion);
        let (before, after) = if insertion == 0 {
            ("", newline)
        } else {
            (newline, "")
        };
        Self {
            name_range: range(source, query.replacement),
            path_range: range(source, query.path),
            import_range: range(source, Span::new(source.id, insertion, insertion)),
            before,
            after,
        }
    }

    fn completion(
        &self,
        export: &Export<'_>,
        query: &NameQuery<'_>,
        qualifier: &str,
        add_import: bool,
    ) -> String {
        let label = format!("{qualifier}::{}", export.name);
        let (replacement, new_text, filter) = if qualifier == query.qualifier {
            (&self.name_range, export.name, Cow::Borrowed(export.name))
        } else if query.qualifier.is_empty() {
            (&self.path_range, label.as_str(), Cow::Borrowed(export.name))
        } else {
            (
                &self.path_range,
                label.as_str(),
                Cow::Owned(format!("{}::{}", query.qualifier, export.name)),
            )
        };
        let additional = if add_import {
            let import = format!("{}import {};{}", self.before, export.namespace, self.after);
            format!(
                r#","additionalTextEdits":[{{"range":{},"newText":{}}}]"#,
                self.import_range,
                quote(&import)
            )
        } else {
            String::new()
        };
        format!(
            r#"{{"label":{},"filterText":{},"kind":{},"detail":{},"sortText":{},"textEdit":{{"range":{replacement},"newText":{}}}{additional}}}"#,
            quote(&label),
            quote(&filter),
            export.kind,
            quote(&export.namespace),
            quote(&format!("z_{label}")),
            quote(new_text),
        )
    }
}

fn import_newline(source: &SourceFile, insertion: u32) -> &'static str {
    let starts = &source.line_starts()[1..];
    let next = starts.partition_point(|&start| start <= insertion);
    let end = starts.get(next).or_else(|| starts.last());
    let Some(&end) = end else { return "\n" };
    let text = &source.text().as_bytes()[..end as usize];
    if text.ends_with(b"\r\n") {
        "\r\n"
    } else if text.ends_with(b"\r") {
        "\r"
    } else {
        "\n"
    }
}

type BundledExport = (&'static str, &'static str, u8);

fn bundled_exports() -> &'static [BundledExport] {
    const TABLE: &str = include_str!(concat!(env!("OUT_DIR"), "/stdlib-exports.tsv"));
    static EXPORTS: OnceLock<Vec<BundledExport>> = OnceLock::new();
    EXPORTS.get_or_init(|| {
        TABLE
            .lines()
            .flat_map(|row| {
                let mut columns = row.split('\t');
                let namespace = columns.next().expect("bundled namespace");
                columns.map(move |item| {
                    let (name, kind) = item.split_once(':').expect("bundled export record");
                    (namespace, name, kind.parse().expect("bundled export kind"))
                })
            })
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bundled_export_index_matches_live_modules() {
        let mut compilation = crate::Compilation::with_std();
        for &(module, _, _) in crate::stdlib::IMPORTED {
            compilation.load_std_module(module);
        }
        assert!(
            compilation.diagnostics.is_empty(),
            "{:?}",
            compilation.diagnostics
        );
        let mut parsed = BTreeSet::new();
        let symbols = &compilation.symbols;
        for module in &compilation.ast.modules {
            if let [root, leaf] = module.name.as_slice()
                && symbols.get(root.symbol) == "std"
            {
                let namespace = format!("std::{}", symbols.get(leaf.symbol));
                item_names(
                    &compilation.ast,
                    module,
                    Visibility::Public,
                    |name, kind| {
                        parsed.insert((
                            namespace.clone(),
                            symbols.get(name.symbol).to_owned(),
                            kind,
                        ));
                    },
                );
            }
        }
        let indexed = bundled_exports()
            .iter()
            .map(|&(namespace, name, kind)| (namespace.to_owned(), name.to_owned(), kind));
        assert!(
            parsed.into_iter().eq(indexed),
            "the bundled index differs from the parsed declarations"
        );
    }
}
