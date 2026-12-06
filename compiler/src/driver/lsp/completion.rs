use super::{
    BTreeMap, SourceFile, Span, completion_kind, members::Methods, quote, range,
    workspace::Workspace,
};
use crate::{
    sema::visible_from,
    syntax::ast::{Ast, Module, Name, Visibility},
    types::TyId,
};
use std::{collections::BTreeSet, sync::OnceLock};

mod scope;
use scope::PathScope;

const MAX_COMPLETIONS: usize = 128;

struct NameQuery<'a> {
    qualifier: &'a str,
    prefix: &'a str,
    replacement: Span,
    scope: Option<PathScope<'a>>,
}

impl Workspace {
    pub fn completion(&self, cursor: Span) -> String {
        let Some((_, source, original)) = self.original_span(cursor) else {
            return "[]".into();
        };
        let before = &source.text()[..original.start as usize];
        let identifier_start = before.trim_end_matches(identifier_byte).len();
        if let Some(receiver) = before[..identifier_start].strip_suffix('.') {
            let prefix = &before[identifier_start..];
            let items = self
                .variant_items(cursor, receiver.len(), prefix)
                .unwrap_or_else(|| self.member_items(cursor, receiver.trim_end().len(), prefix));
            return completion_list(items);
        }
        let path = before
            .rsplit(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | ':')))
            .next()
            .unwrap_or("");
        self.complete_path(cursor, source, original.start, path)
    }

    fn complete_path(&self, cursor: Span, source: &SourceFile, end: u32, path: &str) -> String {
        let (qualifier, prefix) = path.rsplit_once("::").unwrap_or(("", path));
        let ast = &self.compilation.ast;
        let Some(module) = ast.modules.iter().find(|m| m.file == cursor.file) else {
            return "[]".into();
        };
        let start = end - prefix.len() as u32;
        let query = NameQuery {
            qualifier,
            prefix,
            replacement: Span::new(source.id, start, end),
            scope: PathScope::resolve(self, cursor.file, end - path.len() as u32, qualifier),
        };
        // Look up the scope of the token even when the cursor touches the end of an arm.
        let anchor = self
            .mapped_span(cursor.file, start, start)
            .unwrap_or(cursor);
        let mut items = self.name_items(module, anchor, &query);
        let needs_import =
            qualifier.is_empty() || query.scope.as_ref().is_none_or(|scope| !scope.has_target());
        if needs_import && !prefix.is_empty() && items.len() < MAX_COMPLETIONS {
            items.extend(self.import_items(module, source, &query));
        }
        completion_list(items)
    }

    fn member_items(&self, cursor: Span, end: usize, prefix: &str) -> Vec<String> {
        let Some(receiver) = self.receiver(cursor.file, end) else {
            return Vec::new();
        };
        let mut items = BTreeMap::new();
        for (name, detail) in receiver.fields(prefix) {
            items.insert(name, (5, detail));
        }
        let Methods {
            selections,
            mut instantiated,
        } = receiver.methods(prefix);
        for (name, selection) in selections {
            let detail = receiver.method_label(&selection, &mut instantiated);
            items.insert(name, (2, detail));
        }
        items
            .into_iter()
            .map(|(name, (kind, detail))| {
                format!(
                    r#"{{"label":{},"kind":{kind},"detail":{}}}"#,
                    quote(&name),
                    quote(&detail)
                )
            })
            .collect()
    }

    fn variant_items(&self, cursor: Span, dot: usize, prefix: &str) -> Option<Vec<String>> {
        let start = u32::try_from(dot).ok()?;
        let dot = self.mapped_span(cursor.file, start, start + 1)?;
        let (view, dot) = self.view(dot);
        let navigation = view.compilation.navigation.as_ref()?;
        let owner = *navigation.contextual_patterns.get(&dot)?;
        let requester = navigation.module(dot.file)?;
        let program = view.program.as_ref()?;
        let members = program.enums.iter().find(|item| item.definition == owner)?;
        let symbols = &view.compilation.symbols;
        let detail = quote(symbols.get(program.definitions[owner].name));
        Some(
            members
                .variants
                .iter()
                .filter_map(|&id| {
                    let variant = &program.definitions[id];
                    let name = symbols.get(variant.name);
                    (name.starts_with(prefix)
                        && visible_from(
                            program,
                            symbols,
                            variant.visibility,
                            variant.module,
                            requester,
                        ))
                    .then(|| format!(r#"{{"label":{},"kind":20,"detail":{detail}}}"#, quote(name)))
                })
                .take(MAX_COMPLETIONS + 1)
                .collect(),
        )
    }

    fn name_items(&self, module: &Module, anchor: Span, query: &NameQuery<'_>) -> Vec<String> {
        let (view, point) = self.view(anchor);
        let bare = query.qualifier.is_empty();
        let prefix = query.prefix;
        let mut names = query.scope.as_ref().map_or_else(
            || self.parsed_completion_names(module, query.qualifier, prefix),
            |scope| scope.names(bare, prefix),
        );
        if bare && let Some(navigation) = &view.compilation.navigation {
            for local in navigation.visible_locals(point) {
                let name = view.compilation.symbols.get(local.name);
                if name.starts_with(prefix) {
                    names.insert(name, CompletionName::Local(local.ty));
                }
            }
        }
        names
            .into_iter()
            .take(MAX_COMPLETIONS + 1)
            .map(|(name, entry)| entry.item(name, view))
            .collect()
    }

    // A declaration error can stop semantic analysis before constructing module scopes.
    fn parsed_completion_names(
        &self,
        module: &Module,
        qualifier: &str,
        prefix: &str,
    ) -> BTreeMap<&str, CompletionName> {
        let ast = &self.compilation.ast;
        let symbol = |name: Name| self.compilation.symbols.get(name.symbol);
        let same_scope = ast.modules.iter().filter(|peer| {
            peer.name
                .iter()
                .map(|name| name.symbol)
                .eq(module.name.iter().map(|name| name.symbol))
        });
        let mut candidates = BTreeMap::new();
        if !qualifier.is_empty() {
            let imported = same_scope.flat_map(|peer| &peer.imports).find(|import| {
                let names = import.path.iter().copied().map(symbol);
                names.clone().last() == Some(qualifier)
                    || names.collect::<Vec<_>>().join("::") == qualifier
            });
            for imported in ast.modules.iter().filter(|candidate| {
                let names = candidate.name.iter().map(|n| n.symbol);
                imported
                    .is_some_and(|import| names.clone().eq(import.path.iter().map(|n| n.symbol)))
                    || candidate
                        .name
                        .iter()
                        .copied()
                        .map(symbol)
                        .eq(qualifier.split("::"))
            }) {
                item_names(ast, imported, true, |name, kind| {
                    let name = symbol(name);
                    if name.starts_with(prefix) {
                        candidates.insert(name, CompletionName::Item(kind));
                    }
                });
            }
            return candidates;
        }
        for peer in same_scope {
            item_names(ast, peer, false, |name, kind| {
                let name = symbol(name);
                if name.starts_with(prefix) {
                    candidates.insert(name, CompletionName::Item(kind));
                }
            });
            for alias in peer.imports.iter().filter_map(|import| import.path.last()) {
                let name = symbol(*alias);
                if name.starts_with(prefix) {
                    candidates.entry(name).or_insert(CompletionName::Item(9));
                }
            }
        }
        candidates
    }
}

enum CompletionName {
    Item(u8),
    Local(TyId),
    Method(String),
}

impl CompletionName {
    fn item(self, name: &str, view: &Workspace) -> String {
        let label = quote(name);
        match self {
            Self::Item(kind) => format!(r#"{{"label":{label},"kind":{kind}}}"#),
            Self::Method(detail) => {
                format!(
                    r#"{{"label":{label},"kind":2,"detail":{}}}"#,
                    quote(&detail)
                )
            }
            Self::Local(ty) => {
                if let Some(program) = &view.program
                    && ty != TyId::ERROR
                {
                    let detail =
                        program
                            .types
                            .display(ty, &view.compilation.symbols, &program.definitions);
                    format!(
                        r#"{{"label":{label},"kind":6,"detail":{}}}"#,
                        quote(&detail)
                    )
                } else {
                    format!(r#"{{"label":{label},"kind":6}}"#)
                }
            }
        }
    }
}

fn identifier_byte(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn completion_list(mut items: Vec<String>) -> String {
    let incomplete = items.len() > MAX_COMPLETIONS;
    items.truncate(MAX_COMPLETIONS);
    format!(
        r#"{{"isIncomplete":{incomplete},"items":[{}]}}"#,
        items.join(",")
    )
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Export {
    namespace: String,
    name: String,
    kind: u8,
}

impl Workspace {
    fn import_items(
        &self,
        module: &Module,
        source: &SourceFile,
        query: &NameQuery<'_>,
    ) -> Vec<String> {
        let insertion = self.import_point(module, source);
        if insertion >= query.replacement.start {
            return Vec::new();
        }
        let qualifier = query.qualifier;
        let prefix = query.prefix;
        let symbols = &self.compilation.symbols;
        let imported = |alias| {
            query.scope.as_ref().map_or_else(
                || {
                    module
                        .imports
                        .iter()
                        .filter_map(|import| import.path.last())
                        .any(|name| symbols.get(name.symbol) == alias)
                },
                |scope| scope.has_alias(alias),
            )
        };
        let current = module
            .name
            .iter()
            .map(|name| symbols.get(name.symbol))
            .collect::<Vec<_>>()
            .join("::");
        let additional = range(source, Span::new(source.id, insertion, insertion));
        let replacement = range(source, query.replacement);
        let local = self.local_exports(module, &current);
        let local = local
            .iter()
            .map(|export| (export.namespace.as_str(), export.name.as_str(), export.kind));
        bundled_exports().iter().copied().chain(local).filter_map(|(namespace, name, kind)| {
            if !name.starts_with(prefix) {
                return None;
            }
            let alias = namespace.rsplit("::").next()?;
            if imported(alias)
                || !(qualifier.is_empty() || qualifier == alias || qualifier == namespace)
            {
                return None;
            }
            let label = format!("{alias}::{name}");
            let new_text = if qualifier.is_empty() { &label } else { name };
            let import = format!("{}import {};{}", if insertion == 0 { "" } else { "\n" },
                namespace, if insertion == 0 { "\n" } else { "" });
            Some(format!(
                r#"{{"label":{},"filterText":{},"kind":{},"detail":{},"sortText":{},"textEdit":{{"range":{replacement},"newText":{}}},"additionalTextEdits":[{{"range":{additional},"newText":{}}}]}}"#,
                quote(&label), quote(name), kind, quote(namespace),
                quote(&format!("z_{label}")), quote(new_text), quote(&import),
            ))
        }).take(MAX_COMPLETIONS + 1).collect()
    }

    fn import_point(&self, module: &Module, source: &super::SourceFile) -> u32 {
        if let Some(import) = module.imports.last()
            && let Some((_, _, span)) = self.original_span(import.span)
        {
            return span.end;
        }
        if let Some(name) = module.name.last()
            && let Some((_, _, span)) = self.original_span(name.span)
            && span.end > 0
            && let Some(semicolon) = source.text()[span.end as usize..].find(';')
        {
            return span.end + semicolon as u32 + 1;
        }
        // Preserve the underlying file's original first line, including a BOM
        // if the compiler accepts it.
        0
    }

    fn local_exports(&self, module: &Module, current: &str) -> Vec<Export> {
        let ast = &self.compilation.ast;
        let symbols = &self.compilation.symbols;
        let package = current
            .split("::")
            .next()
            .filter(|p| p.starts_with("__cavo_pkg_"));
        let mut exports = BTreeSet::new();
        for other in ast
            .modules
            .iter()
            .filter(|m| self.uri(m.file).is_some() && m.name != module.name)
        {
            let mut names = other.name.iter().map(|n| symbols.get(n.symbol));
            if let Some(package) = package
                && names.next() != Some(package)
            {
                continue;
            }
            let namespace = names.collect::<Vec<_>>().join("::");
            if !namespace.is_empty()
                && current != namespace
                && !package.is_some_and(|package| {
                    current
                        .strip_prefix(package)
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        == Some(namespace.as_str())
                })
            {
                item_names(ast, other, true, |name, kind| {
                    exports.insert(Export {
                        namespace: namespace.clone(),
                        name: symbols.get(name.symbol).into(),
                        kind,
                    });
                });
            }
        }
        exports.into_iter().collect()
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

fn item_names(ast: &Ast, module: &Module, public: bool, mut emit: impl FnMut(Name, u8)) {
    for item in module.items.iter().map(|&id| ast.item(id)) {
        let Some(name) = item.name else { continue };
        if public && item.visibility != Visibility::Public {
            continue;
        }
        emit(name, completion_kind::of_item(&item.kind));
    }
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
                item_names(&compilation.ast, module, true, |name, kind| {
                    parsed.insert((namespace.clone(), symbols.get(name.symbol).to_owned(), kind));
                });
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
