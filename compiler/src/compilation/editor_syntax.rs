//! File-local editor syntax that can be installed into another compilation.
use super::Compilation;
use crate::{
    diagnostic::Diagnostic,
    source::FileId,
    symbol::Interner,
    syntax::{
        ast::Ast,
        lexer,
        parser::{self, ArgumentLists},
    },
};
use std::sync::Arc;

pub(crate) struct EditorParse {
    ast: Ast,
    names: Vec<Arc<str>>,
    arguments: ArgumentLists,
    diagnostics: Vec<Diagnostic>,
}

impl EditorParse {
    pub(crate) fn parse(source: &str) -> Self {
        let file = FileId(0);
        let mut symbols = Interner::default();
        let mut diagnostics = Vec::new();
        let tokens = lexer::lex_text(file, source, &mut symbols, &mut diagnostics);
        let mut ast = Ast::default();
        let arguments =
            parser::parse_for_editor(file, &tokens, &mut symbols, &mut ast, &mut diagnostics);
        Self {
            ast,
            names: symbols.into_names(),
            arguments,
            diagnostics,
        }
    }

    pub(crate) fn append(&self, compilation: &mut Compilation, file: FileId) -> ArgumentLists {
        // Lexer and parser recovery observe the compilation's diagnostic limit.
        // A clean fragment is independent of that limit, while an erroneous
        // fragment can replay its diagnostics with the same empty prefix.
        if !self.diagnostics.is_empty() && !compilation.diagnostics.is_empty() {
            return compilation.parse_editor(file);
        }
        let symbols: Vec<_> = self
            .names
            .iter()
            .map(|name| compilation.symbols.intern_shared(name))
            .collect();
        let first = compilation
            .ast
            .append_parsed_file(&self.ast, file, &symbols);
        compilation
            .diagnostics
            .extend(self.diagnostics.iter().cloned().map(|diagnostic| {
                diagnostic
                    .project(|mut span| {
                        debug_assert_eq!(span.file, FileId(0));
                        span.file = file;
                        Some(span)
                    })
                    .expect("file-local diagnostics can be relocated")
            }));
        self.arguments.relocated(file, first)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relocated_editor_parse_matches_nested_calls_and_recovery() {
        for (source, prior_errors) in [
            ("i32 main() { return outer(inner(1, 2), 3); }", 0),
            ("i32 main() { return outer(inner(1, 2), 3; }", 0),
            ("i32 main() { _ = f\"{1:!}\"; return 0; }", 100),
        ] {
            let mut direct = Compilation::default();
            let mut reused = Compilation::default();
            for compilation in [&mut direct, &mut reused] {
                compilation.symbols.intern("inner");
                let file = compilation
                    .sources
                    .add("prefix.cavo", "i32 first() { return 11; }".into())
                    .unwrap();
                compilation.parse_editor(file);
                compilation.diagnostics.resize_with(prior_errors, || {
                    Diagnostic::error(
                        "E-TEST",
                        "earlier diagnostic",
                        crate::source::Span::new(file, 0, 0),
                    )
                });
            }
            let direct_file = direct.sources.add("main.cavo", source.into()).unwrap();
            let reused_file = reused.sources.add("main.cavo", source.into()).unwrap();
            let expected = direct.parse_editor(direct_file);
            if prior_errors > 0 {
                assert!(direct.diagnostics.iter().any(|d| d.code == "E-FORMAT-SPEC"));
            }
            let actual = EditorParse::parse(source).append(&mut reused, reused_file);
            assert_eq!(direct.diagnostics, reused.diagnostics);
            assert!(direct.symbols.entries().eq(reused.symbols.entries()));
            assert_eq!(format!("{:?}", direct.ast), format!("{:?}", reused.ast));
            for offset in 0..source.len() as u32 {
                let location = |lists: &ArgumentLists| {
                    lists.at(offset).map(|list| {
                        (
                            list.callee,
                            list.expression,
                            list.count,
                            list.active(offset),
                            list.pipeline,
                        )
                    })
                };
                assert_eq!(
                    location(&expected),
                    location(&actual),
                    "{source} at {offset}"
                );
            }
        }
    }
}
