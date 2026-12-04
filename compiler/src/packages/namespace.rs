use super::{Graph, Package, Source};
use crate::{
    Compilation,
    syntax::{
        lexer,
        token::{Keyword, TokenKind as T},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

pub(crate) struct MappedSource {
    pub source: Source,
    pub path: PathBuf,
    pub offsets: Offsets,
}

#[derive(Default)]
pub(crate) struct Offsets(Vec<(std::ops::Range<u32>, std::ops::Range<u32>)>);

impl Offsets {
    pub(crate) fn original(&self, byte: u32) -> u32 {
        Self::translate(
            byte,
            self.0
                .iter()
                .map(|(original, rewritten)| (rewritten, original)),
        )
    }

    pub(crate) fn rewritten(&self, byte: u32) -> u32 {
        Self::translate(
            byte,
            self.0
                .iter()
                .map(|(original, rewritten)| (original, rewritten)),
        )
    }

    fn translate<'a>(
        byte: u32,
        edits: impl Iterator<Item = (&'a std::ops::Range<u32>, &'a std::ops::Range<u32>)>,
    ) -> u32 {
        let mut delta = 0;
        for (from, to) in edits {
            if byte < from.start {
                break;
            }
            if byte < from.end {
                return to.start + (byte - from.start).min(to.end - to.start);
            }
            delta = i64::from(to.end) - i64::from(from.end);
        }
        (i64::from(byte) + delta) as u32
    }
}

pub(super) fn sources(
    graph: &Graph,
    test: Option<&Source>,
    editor: bool,
) -> Result<Vec<MappedSource>, String> {
    let mut output = Vec::new();
    validate(graph)?;
    for index in 0..graph.packages.len() {
        let test = test.filter(|_| index == graph.root);
        output.extend(package_sources(graph, index, test, editor)?);
    }
    output.sort_by(|a, b| a.source.name.cmp(&b.source.name));
    Ok(output)
}

pub(super) fn validate(graph: &Graph) -> Result<(), String> {
    let mut namespaces = BTreeMap::new();
    for package in &graph.packages {
        if namespaces.insert(&package.namespace, &package.id).is_some() {
            return Err("duplicate package namespace".into());
        }
    }
    Ok(())
}

pub(super) fn package_sources(
    graph: &Graph,
    index: usize,
    test: Option<&Source>,
    editor: bool,
) -> Result<Vec<MappedSource>, String> {
    let package = &graph.packages[index];
    let inputs = package.sources.iter().chain(test);
    let roots = roots(inputs.clone(), editor)?;
    let aliases: BTreeMap<_, _> = package
        .dependencies
        .iter()
        .map(|(alias, index)| (alias.clone(), graph.packages[*index].namespace.clone()))
        .collect();
    if roots.iter().any(|root| aliases.contains_key(root)) {
        return Err("a package module root conflicts with a dependency alias".into());
    }
    inputs
        .map(|source| {
            let is_test = test.is_some_and(|test| std::ptr::eq(test, source));
            let (text, offsets) = rewrite(source, package, &roots, &aliases, is_test)?;
            Ok(MappedSource {
                source: Source {
                    name: format!("{}/{}", package.namespace, source.name),
                    text,
                },
                path: package.directory.join(&source.name),
                offsets,
            })
        })
        .collect()
}

fn roots<'a>(
    sources: impl Iterator<Item = &'a Source>,
    editor: bool,
) -> Result<BTreeSet<String>, String> {
    let mut compilation = Compilation::default();
    for source in sources {
        let id = compilation
            .sources
            .add(&source.name, source.text.clone())
            .map_err(str::to_owned)?;
        compilation.parse(id);
    }
    if !editor && !compilation.diagnostics.is_empty() {
        return Err("package source has parse errors before namespace resolution".into());
    }
    Ok(compilation
        .ast
        .modules
        .iter()
        .filter_map(|m| m.name.first())
        .map(|name| compilation.symbols.get(name.symbol).to_owned())
        .collect())
}

fn rewrite(
    source: &Source,
    package: &Package,
    roots: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
    is_test: bool,
) -> Result<(String, Offsets), String> {
    let mut compilation = Compilation::default();
    let id = compilation
        .sources
        .add(&source.name, source.text.clone())
        .map_err(str::to_owned)?;
    let tokens = lexer::lex(
        compilation.sources.file(id),
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    let mut edits = BTreeMap::new();
    let mut declaration = None;
    let mut has_module = false;
    for (index, token) in tokens.iter().enumerate() {
        if matches!(token.kind, T::Keyword(Keyword::Module | Keyword::Import)) {
            declaration = Some(token.kind);
            continue;
        }
        let T::Ident(symbol) = token.kind else {
            if token.kind == T::Semicolon {
                declaration = None;
            }
            continue;
        };
        let name = compilation.symbols.get(symbol);
        if name.starts_with("__cavo_pkg_") {
            return Err("__cavo_pkg_ is a reserved package namespace".into());
        }
        let first = index == 0 || tokens[index - 1].kind != T::ColonColon;
        if !first {
            continue;
        }
        if declaration == Some(T::Keyword(Keyword::Module)) {
            has_module = true;
        }
        let path = tokens
            .get(index + 1)
            .is_some_and(|token| token.kind == T::ColonColon);
        let replacement = replacement(name, declaration, path, package, roots, aliases);
        if let Some(replacement) = replacement {
            edits.insert((token.span.start, token.span.end), replacement);
        }
        declaration = None;
    }
    if !has_module {
        let module = if is_test { "::__cavo_test" } else { "" };
        edits.insert((0, 0), format!("module {}{module};\n", package.namespace));
    }
    Ok(apply_edits(&source.text, edits))
}

fn apply_edits(input: &str, edits: BTreeMap<(u32, u32), String>) -> (String, Offsets) {
    let mut text = String::with_capacity(input.len());
    let mut offsets = Vec::with_capacity(edits.len());
    let mut end = 0;
    for ((start, next), replacement) in edits {
        text.push_str(&input[end as usize..start as usize]);
        let from = text.len() as u32;
        text.push_str(&replacement);
        offsets.push((start..next, from..text.len() as u32));
        end = next;
    }
    text.push_str(&input[end as usize..]);
    (text, Offsets(offsets))
}

fn replacement(
    name: &str,
    declaration: Option<T>,
    path: bool,
    package: &Package,
    roots: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<String> {
    if declaration == Some(T::Keyword(Keyword::Module)) {
        return Some(format!("{}::{name}", package.namespace));
    }
    if declaration == Some(T::Keyword(Keyword::Import)) {
        if let Some(alias) = aliases.get(name) {
            return Some(alias.clone());
        }
        if name == "std" && !roots.contains(name) {
            return None;
        }
        return Some(format!("{}::{name}", package.namespace));
    }
    if path {
        aliases.get(name).cloned().or_else(|| {
            roots
                .contains(name)
                .then(|| format!("{}::{name}", package.namespace))
        })
    } else {
        None
    }
}
