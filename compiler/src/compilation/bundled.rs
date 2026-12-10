//! Parse immutable bundled sources once for editor snapshots. Each cached file
//! uses local arena, file and symbol IDs until appended to a compilation.
use crate::{
    source::{EmbeddedSource, FileId},
    stdlib,
    symbol::Interner,
    syntax::{ast::Ast, lexer, parser},
};
use std::{
    collections::HashMap,
    sync::{Arc, OnceLock},
};

struct Entry {
    text: &'static str,
    parsed: OnceLock<Option<ParsedSource>>,
}

pub(super) struct ParsedSource {
    pub(super) source: EmbeddedSource,
    ast: Ast,
    names: Vec<Arc<str>>,
}

pub(super) fn parsed(name: &str, text: &str) -> Option<&'static ParsedSource> {
    static SOURCES: OnceLock<HashMap<&'static str, Entry>> = OnceLock::new();
    let entries = SOURCES.get_or_init(|| {
        stdlib::SOURCES
            .iter()
            .copied()
            .chain(stdlib::IMPORTED.iter().map(|&(_, name, text)| (name, text)))
            .map(|(name, text)| {
                (
                    name,
                    Entry {
                        text,
                        parsed: OnceLock::new(),
                    },
                )
            })
            .collect()
    });
    let entry = entries.get(name)?;
    if !std::ptr::eq(entry.text, text) && entry.text != text {
        return None;
    }
    entry
        .parsed
        .get_or_init(|| ParsedSource::new(entry.text))
        .as_ref()
}

impl ParsedSource {
    fn new(text: &'static str) -> Option<Self> {
        let mut symbols = Interner::default();
        let mut diagnostics = Vec::new();
        let file = FileId(0);
        let tokens = lexer::lex_text(file, text, &mut symbols, &mut diagnostics);
        if !diagnostics.is_empty() {
            return None;
        }
        let mut ast = Ast::default();
        parser::parse(file, &tokens, &mut symbols, &mut ast, &mut diagnostics);
        if !diagnostics.is_empty() {
            return None;
        }
        Some(Self {
            source: EmbeddedSource::new(text),
            ast,
            names: symbols.into_names(),
        })
    }

    pub(super) fn append(&self, file: FileId, symbols: &mut Interner, ast: &mut Ast) {
        // Replay lexer and parser interning in order, including helper names
        // that never occur in the resulting syntax.
        let ids: Vec<_> = self
            .names
            .iter()
            .map(|name| symbols.intern_shared(name))
            .collect();
        ast.append_parsed_file(&self.ast, file, &ids);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Compilation, source::SourceMap};

    #[test]
    fn replay_preserves_symbols_spans_and_arena_references() {
        let source = "void render<'a>(&'a str payload) {\n    writer.print(f\"한글{payload}\");\n}";
        let mut direct = Compilation::default();
        let mut cached = Compilation::default();
        let prefix = "i32 unrelated(i32 x) { return x + 1; }";
        for compilation in [&mut direct, &mut cached] {
            compilation.symbols.intern("payload");
            let file = compilation
                .sources
                .add("prior.cavo", prefix.into())
                .unwrap();
            compilation.parse(file);
        }
        let file = direct.sources.add("format.cavo", source.into()).unwrap();
        direct.parse(file);
        let parsed = ParsedSource::new(source).unwrap();
        let file = cached.sources.add("format.cavo", source.into()).unwrap();
        parsed.append(file, &mut cached.symbols, &mut cached.ast);
        assert!(direct.diagnostics.is_empty());
        assert!(cached.diagnostics.is_empty());
        assert!(cached.symbols.entries().eq(direct.symbols.entries()));
        assert_eq!(format!("{:?}", cached.ast), format!("{:?}", direct.ast));
    }

    #[test]
    fn embedded_source_does_not_replace_modified_text() {
        let (name, text) = stdlib::SOURCES[0];
        assert!(parsed(name, "module replacement;").is_none());
        assert!(ParsedSource::new("`").is_none());
        assert!(ParsedSource::new("module missing").is_none());
        let compiled = parsed(name, text).unwrap();
        let mut sources = SourceMap::default();
        let shared = sources.add_embedded(name, &compiled.source).unwrap();
        let shared_again = sources.add_embedded(name, &compiled.source).unwrap();
        let owned = sources.add(name, text.to_owned()).unwrap();
        let shared = sources.file(shared);
        let owned = sources.file(owned);
        assert_eq!(shared.text(), text);
        assert!(std::ptr::eq(
            shared.text(),
            sources.file(shared_again).text()
        ));
        assert!((1..=text.lines().count() + 1).all(|n| shared.line(n) == owned.line(n)));
        assert_eq!(
            shared.location(text.len() as u32),
            owned.location(text.len() as u32)
        );
    }

    #[test]
    fn editor_and_compiler_load_the_same_transitive_std_sources() {
        let mut normal = Compilation::with_std();
        let mut editor = Compilation::with_editor_std(None);
        for compilation in [&mut normal, &mut editor] {
            let file = compilation
                .sources
                .add("fixture.cavo", "module fixture; import std::http;".into())
                .unwrap();
            compilation.parse(file);
            compilation.load_imported_std();
            assert!(compilation.diagnostics.is_empty());
            assert!(compilation.stdlib_imported.contains("url"));
            assert!(compilation.stdlib_imported.contains("tls_backend"));
            assert!(!compilation.stdlib_imported.contains("db"));
        }
        assert!(editor.symbols.entries().eq(normal.symbols.entries()));
        assert!(
            editor
                .sources
                .files()
                .iter()
                .map(|file| &file.path)
                .eq(normal.sources.files().iter().map(|file| &file.path))
        );
        assert_eq!(format!("{:?}", editor.ast), format!("{:?}", normal.ast));
    }
}
