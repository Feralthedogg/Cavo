use super::{Graph, Source};
use crate::{
    diagnostic::Diagnostic,
    source::{FileCache, FileId, Offsets, SourceMap, SourceOrigin},
    symbol::{Interner, Symbol},
    syntax::{
        ast::{Ast, Name},
        lexer, parser,
        token::{Keyword, Token, TokenKind as T},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::Arc,
};

pub(crate) type EditorNamesCache = FileCache<ScannedNames>;

pub(super) struct EditorSources<'a> {
    pub previous: Option<&'a EditorNamesCache>,
    pub current: &'a mut EditorNamesCache,
}

pub(crate) struct MappedSource<'a> {
    pub source: Source,
    pub path: PathBuf,
    pub offsets: Offsets,
    original: &'a str,
}

impl MappedSource<'_> {
    pub(crate) fn add_to(self, sources: &mut SourceMap) -> Result<FileId, &'static str> {
        let origin = SourceOrigin::new(self.path, self.original, self.offsets);
        sources.add_with_origin(self.source.name, self.source.text, origin)
    }
}

pub(super) fn sources<'a, Content>(
    graph: &'a Graph<Content>,
    test: Option<&'a Source>,
    mut editor: Option<&mut EditorSources<'_>>,
) -> Result<Vec<MappedSource<'a>>, String> {
    let mut output = Vec::new();
    validate(graph)?;
    for index in 0..graph.packages.len() {
        let test = test.filter(|_| index == graph.root);
        output.extend(package_sources(graph, index, test, editor.as_deref_mut())?);
    }
    output.sort_by(|a, b| a.source.name.cmp(&b.source.name));
    Ok(output)
}

pub(super) fn validate<Content>(graph: &Graph<Content>) -> Result<(), String> {
    let mut namespaces = BTreeMap::new();
    for package in &graph.packages {
        if namespaces.insert(&package.namespace, &package.id).is_some() {
            return Err("duplicate package namespace".into());
        }
    }
    Ok(())
}

pub(super) fn package_sources<'a, Content>(
    graph: &'a Graph<Content>,
    index: usize,
    test: Option<&'a Source>,
    editor: Option<&mut EditorSources<'_>>,
) -> Result<Vec<MappedSource<'a>>, String> {
    let package = &graph.packages[index];
    let inputs = PackageNames::scan(
        package.sources.iter().chain(test),
        &package.directory,
        editor,
    )?;
    let namespace = Namespace {
        prefix: &package.namespace,
        symbols: &inputs.symbols,
        roots: &inputs.roots,
        import_names: &inputs.import_names,
        aliases: package
            .dependencies
            .iter()
            .map(|(alias, index)| (alias.as_str(), graph.packages[*index].namespace.as_str()))
            .collect(),
    };
    if namespace
        .roots
        .iter()
        .any(|&root| namespace.aliases.contains_key(namespace.symbols.get(root)))
    {
        return Err("a package module root conflicts with a dependency alias".into());
    }
    inputs
        .files
        .into_iter()
        .map(|input| {
            let source = input.source;
            let is_test = test.is_some_and(|test| std::ptr::eq(test, source));
            let sites = input.sites.map_err(str::to_owned)?;
            let edits = namespace.edits(&sites, is_test);
            let (text, offsets) = Offsets::rewrite(&source.text, edits);
            Ok(MappedSource {
                source: Source {
                    name: format!("{}/{}", package.namespace, source.name),
                    text,
                },
                path: package.directory.join(&source.name),
                offsets,
                original: &source.text,
            })
        })
        .collect()
}

struct PackageNames<'a> {
    symbols: Interner,
    roots: BTreeSet<Symbol>,
    import_names: BTreeSet<Symbol>,
    files: Vec<InputNames<'a>>,
}

struct InputNames<'a> {
    source: &'a Source,
    sites: Result<Vec<NameSite>, &'static str>,
}

impl<'a> PackageNames<'a> {
    fn scan(
        sources: impl Iterator<Item = &'a Source>,
        directory: &Path,
        mut editor: Option<&mut EditorSources<'_>>,
    ) -> Result<Self, String> {
        let mut names = Self {
            symbols: Interner::default(),
            roots: BTreeSet::new(),
            import_names: BTreeSet::new(),
            files: Vec::new(),
        };
        let recovering = editor.is_some();
        let mut diagnostics = Vec::new();
        for (index, source) in sources.enumerate() {
            if source.text.len() > u32::MAX as usize || index >= u32::MAX as usize {
                return Err("source exceeds the 32-bit source map limit".into());
            }
            if let Some(cached) = editor.as_deref_mut().and_then(|editor| {
                editor.current.retain(
                    editor.previous,
                    &directory.join(&source.name),
                    &source.text,
                    ScannedNames::scan,
                )
            }) {
                names.append(source, cached);
                continue;
            }
            // Each input is parsed independently before package names are rewritten.
            let file = FileId(0);
            diagnostics.clear();
            let tokens = lexer::lex_text(file, &source.text, &mut names.symbols, &mut diagnostics);
            let root = read_root(
                file,
                &tokens,
                &mut names.symbols,
                &mut diagnostics,
                recovering,
            );
            if !recovering && !diagnostics.is_empty() {
                return Err(render_parse_errors(directory, source, &diagnostics));
            }
            names.roots.extend(root);
            // A later syntax error takes precedence over a reserved-name error.
            names.files.push(InputNames {
                source,
                sites: name_sites(&tokens, &names.symbols, &mut names.import_names),
            });
        }
        Ok(names)
    }

    fn append(&mut self, source: &'a Source, scanned: &ScannedNames) {
        let mut intern = |name: Symbol| self.symbols.intern_shared(&scanned.names[name.0 as usize]);
        self.roots.extend(scanned.root.map(&mut intern));
        self.import_names
            .extend(scanned.import_names.iter().copied().map(&mut intern));
        let sites = scanned
            .sites
            .as_ref()
            .map(|sites| {
                sites
                    .iter()
                    .map(|site| NameSite {
                        name: Name {
                            symbol: intern(site.name.symbol),
                            ..site.name
                        },
                        role: site.role,
                    })
                    .collect()
            })
            .map_err(|&error| error);
        self.files.push(InputNames { source, sites });
    }
}

/// Names and positions from the original text. Package aliases and module
/// roots are still resolved across the current set of files before rewriting.
pub(crate) struct ScannedNames {
    names: Vec<Arc<str>>,
    root: Option<Symbol>,
    import_names: BTreeSet<Symbol>,
    sites: Result<Vec<NameSite>, &'static str>,
}

impl ScannedNames {
    fn scan(text: &str) -> Self {
        let mut symbols = Interner::default();
        let mut diagnostics = Vec::new();
        let file = FileId(0);
        let tokens = lexer::lex_text(file, text, &mut symbols, &mut diagnostics);
        let root = parser::module_root(file, &tokens, &mut symbols, &mut diagnostics);
        let mut import_names = BTreeSet::new();
        let sites = name_sites(&tokens, &symbols, &mut import_names);
        Self {
            names: symbols.into_names(),
            root,
            import_names,
            sites,
        }
    }
}

fn read_root(
    file: FileId,
    tokens: &[Token],
    symbols: &mut Interner,
    diagnostics: &mut Vec<Diagnostic>,
    editor: bool,
) -> Option<Symbol> {
    if editor {
        return parser::module_root(file, tokens, symbols, diagnostics);
    }
    let mut ast = Ast::default();
    parser::parse(file, tokens, symbols, &mut ast, diagnostics);
    ast.modules.first()?.name.first().map(|name| name.symbol)
}

fn render_parse_errors(directory: &Path, source: &Source, diagnostics: &[Diagnostic]) -> String {
    let mut sources = SourceMap::default();
    sources
        .add(directory.join(&source.name), source.text.clone())
        .expect("the scanned source fits in a single-file source map");
    let mut output = String::from("package source has parse errors before namespace resolution\n");
    for diagnostic in diagnostics {
        output.push_str(&diagnostic.render(&sources));
    }
    output
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NameRole {
    Module,
    Import,
    Qualified,
}

struct NameSite {
    name: Name,
    role: NameRole,
}

fn name_sites(
    tokens: &[Token],
    symbols: &Interner,
    import_names: &mut BTreeSet<Symbol>,
) -> Result<Vec<NameSite>, &'static str> {
    let mut sites = Vec::new();
    let mut declaration = None;
    for (index, token) in tokens.iter().enumerate() {
        let symbol = match token.kind {
            T::Ident(symbol) => symbol,
            T::Keyword(Keyword::Module) => {
                declaration = Some(NameRole::Module);
                continue;
            }
            T::Keyword(Keyword::Import) => {
                declaration = Some(NameRole::Import);
                import_names.extend(import_name(&tokens[index + 1..]));
                continue;
            }
            T::Semicolon => {
                declaration = None;
                continue;
            }
            _ => continue,
        };
        if symbols.get(symbol).starts_with("__cavo_pkg_") {
            return Err("__cavo_pkg_ is a reserved package namespace");
        }
        if index > 0 && tokens[index - 1].kind == T::ColonColon {
            continue;
        }
        let qualified = tokens
            .get(index + 1)
            .is_some_and(|next| next.kind == T::ColonColon);
        if let Some(role) = declaration
            .take()
            .or(qualified.then_some(NameRole::Qualified))
        {
            sites.push(NameSite {
                name: Name {
                    symbol,
                    span: token.span,
                },
                role,
            });
        }
    }
    Ok(sites)
}

fn import_name(tokens: &[Token]) -> Option<Symbol> {
    let last = tokens
        .iter()
        .take_while(|token| matches!(token.kind, T::Ident(_) | T::ColonColon))
        .last()?;
    match last.kind {
        T::Ident(name) => Some(name),
        _ => None,
    }
}

struct Namespace<'a> {
    prefix: &'a str,
    symbols: &'a Interner,
    roots: &'a BTreeSet<Symbol>,
    import_names: &'a BTreeSet<Symbol>,
    aliases: BTreeMap<&'a str, &'a str>,
}

impl Namespace<'_> {
    fn edits(&self, sites: &[NameSite], is_test: bool) -> BTreeMap<(u32, u32), String> {
        let mut edits = BTreeMap::new();
        for site in sites {
            if let Some(replacement) = self.replacement(site) {
                edits.insert((site.name.span.start, site.name.span.end), replacement);
            }
        }
        if !sites.iter().any(|site| site.role == NameRole::Module) {
            let module = if is_test { "::__cavo_test" } else { "" };
            edits.insert((0, 0), format!("module {}{module};\n", self.prefix));
        }
        edits
    }

    fn replacement(&self, site: &NameSite) -> Option<String> {
        let name = self.symbols.get(site.name.symbol);
        if site.role != NameRole::Module
            && let Some(&alias) = self.aliases.get(name)
        {
            return Some(
                if site.role == NameRole::Qualified && self.import_names.contains(&site.name.symbol)
                {
                    // Both spellings survive in checked package headers. Semantic
                    // lookup determines whether this module has a matching import.
                    format!("{alias}__{name}")
                } else {
                    alias.to_owned()
                },
            );
        }
        let local = match site.role {
            NameRole::Module => true,
            NameRole::Import => name != "std" || self.roots.contains(&site.name.symbol),
            NameRole::Qualified => self.roots.contains(&site.name.symbol),
        };
        local.then(|| format!("{}::{name}", self.prefix))
    }
}

pub(crate) fn package_qualifier(name: &str) -> Option<(&str, &str)> {
    let suffix = name.strip_prefix("__cavo_pkg_")?;
    let (identity, import) = suffix.split_once("__")?;
    if identity.len() != 24
        || !identity.bytes().all(|byte| byte.is_ascii_hexdigit())
        || !super::is_identifier(import)
    {
        return None;
    }
    Some((&name[..name.len() - import.len() - 2], import))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn editor_extracts_module_names_from_incomplete_packages() {
        let sources = [
            Source {
                name: "editor.cavo".into(),
                text: "/* 한국어 */ module app::nested;\ni32 incomplete(".into(),
            },
            Source {
                name: "bad-header.cavo".into(),
                text: "module ignored::; i32 main() { return 0; }".into(),
            },
        ];
        let mut cache = EditorNamesCache::default();
        let mut inputs = EditorSources {
            previous: None,
            current: &mut cache,
        };
        let editor =
            PackageNames::scan(sources.iter(), Path::new("package"), Some(&mut inputs)).unwrap();
        let roots: Vec<_> = editor
            .roots
            .iter()
            .map(|&root| editor.symbols.get(root))
            .collect();
        assert_eq!(roots, ["app"]);
        let Err(error) = PackageNames::scan(sources.iter(), Path::new("package"), None) else {
            panic!("strict package parsing accepted a broken module header");
        };
        assert!(error.contains("error[E-PARSE-"), "{error}");
        assert!(error.contains("editor.cavo:2:16"), "{error}");
    }
}
