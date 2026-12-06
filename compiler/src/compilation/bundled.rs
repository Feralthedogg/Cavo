//! Lex immutable bundled sources once for editor snapshots. Each parse still
//! owns the file and symbol IDs used in its syntax tree.
use crate::{
    source::{EmbeddedSource, FileId, Span},
    stdlib,
    symbol::Interner,
    syntax::{
        lexer,
        token::{Token, TokenKind},
    },
};
use std::{
    collections::HashMap,
    sync::{Arc, OnceLock},
};

struct Entry {
    text: &'static str,
    lexed: OnceLock<Option<LexedSource>>,
}

pub(super) struct LexedSource {
    pub(super) source: EmbeddedSource,
    tokens: Box<[PackedToken]>,
    kinds: Vec<TokenKind>,
    names: Vec<Arc<str>>,
}

struct PackedToken {
    kind: u32,
    start: u32,
    end: u32,
}

pub(super) fn lexed(name: &str, text: &str) -> Option<&'static LexedSource> {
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
                        lexed: OnceLock::new(),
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
        .lexed
        .get_or_init(|| LexedSource::new(entry.text))
        .as_ref()
}

impl LexedSource {
    fn new(text: &'static str) -> Option<Self> {
        let mut symbols = Interner::default();
        let mut diagnostics = Vec::new();
        let tokens = lexer::lex_text(FileId(0), text, &mut symbols, &mut diagnostics);
        if !diagnostics.is_empty() {
            return None;
        }
        let (tokens, kinds) = pack_tokens(tokens);
        Some(Self {
            source: EmbeddedSource::new(text),
            tokens,
            kinds,
            names: symbols.into_names(),
        })
    }

    pub(super) fn tokens(&self, file: FileId, symbols: &mut Interner) -> Vec<Token> {
        // The lexer interns some names without emitting them as symbols (for
        // example, format helpers). Replay every name in lexical order.
        let ids: Vec<_> = self
            .names
            .iter()
            .map(|name| symbols.intern_shared(name))
            .collect();
        let kinds: Vec<_> = self
            .kinds
            .iter()
            .copied()
            .map(|kind| match kind {
                TokenKind::Ident(id) => TokenKind::Ident(ids[id.0 as usize]),
                TokenKind::Lifetime(id) => TokenKind::Lifetime(ids[id.0 as usize]),
                kind => kind,
            })
            .collect();
        self.tokens
            .iter()
            .map(|token| Token {
                kind: kinds[token.kind as usize],
                span: Span::new(file, token.start, token.end),
            })
            .collect()
    }
}

fn pack_tokens(tokens: Vec<Token>) -> (Box<[PackedToken]>, Vec<TokenKind>) {
    // Large format specifications and repeated identifiers share a single
    // token kind. File IDs are supplied by the destination source map.
    let mut tags = HashMap::new();
    let mut kinds = Vec::new();
    let tokens = tokens
        .into_iter()
        .map(|token| {
            let kind = *tags.entry(token.kind).or_insert_with(|| {
                let next = u32::try_from(kinds.len()).expect("bundled token kind limit");
                kinds.push(token.kind);
                next
            });
            PackedToken {
                kind,
                start: token.span.start,
                end: token.span.end,
            }
        })
        .collect();
    (tokens, kinds)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Compilation, source::SourceMap};

    #[test]
    fn replay_preserves_lexer_symbols_tokens_and_spans() {
        let source = "void render<'a>(&'a str payload) {\n    writer.spawn(f\"한글{payload}\");\n}";
        let mut expected = Interner::default();
        expected.intern("unrelated");
        expected.intern("payload");
        let mut actual = expected.clone();
        let mut diagnostics = Vec::new();
        let file = FileId(19);
        let tokens = lexer::lex_text(file, source, &mut expected, &mut diagnostics);
        assert!(diagnostics.is_empty());
        assert_eq!(
            LexedSource::new(source).unwrap().tokens(file, &mut actual),
            tokens
        );
        assert!(actual.entries().eq(expected.entries()));
    }

    #[test]
    fn embedded_source_does_not_replace_modified_text() {
        let (name, text) = stdlib::SOURCES[0];
        assert!(lexed(name, "module replacement;").is_none());
        assert!(LexedSource::new("`").is_none());
        let compiled = lexed(name, text).unwrap();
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
        assert_eq!(editor.ast.items.len(), normal.ast.items.len());
        assert_eq!(editor.ast.expressions.len(), normal.ast.expressions.len());
    }
}
