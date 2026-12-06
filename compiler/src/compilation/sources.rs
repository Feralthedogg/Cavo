//! Parse inputs and install bundled or verified source modules.
use super::{Compilation, bundled};
use crate::{
    external,
    source::FileId,
    stdlib,
    symbol::{Interner, Symbol},
    syntax::{self, ast::Module, token::Token},
};
use std::collections::BTreeSet;

impl Compilation {
    /// Compiler fixtures may use `default()` to supply isolated language items.
    /// Normal programs load the exact bundled sources, without filesystem search.
    pub fn with_std() -> Self {
        let mut compilation = Self::default();
        compilation.load_std();
        compilation
    }

    pub(crate) fn with_editor_std(symbols: Option<&Interner>) -> Self {
        let mut compilation = Self {
            symbols: symbols.cloned().unwrap_or_default(),
            reuse_bundled_tokens: true,
            ..Self::default()
        };
        compilation.load_std();
        compilation
    }

    pub(crate) fn with_interfaces(
        interfaces: impl IntoIterator<Item = stdlib::interface::Interface>,
    ) -> Self {
        let mut compilation = Self {
            bundled_interfaces: interfaces.into_iter().collect(),
            ..Self::default()
        };
        compilation.load_std();
        compilation
    }

    pub fn load_std(&mut self) {
        if self.stdlib_loaded {
            return;
        }
        self.stdlib_loaded = true;
        for &(name, text) in stdlib::SOURCES {
            self.load_bundled(name, text);
        }
    }

    pub(crate) fn load_bundled(&mut self, name: &str, text: &str) {
        let cached = self
            .reuse_bundled_tokens
            .then(|| bundled::lexed(name, text))
            .flatten();
        let file = match cached {
            Some(lexed) => self.sources.add_embedded(name, &lexed.source),
            None => self.sources.add(name, text.into()),
        }
        .unwrap_or_else(|message| panic!("invalid bundled standard library: {message}"));
        self.stdlib_files.insert(file);
        let first = self.ast.items.len();
        if let Some(lexed) = cached {
            let tokens = lexed.tokens(file, &mut self.symbols);
            self.parse_tokens(file, &tokens);
        } else {
            self.parse(file);
        }
        for interface in &self.bundled_interfaces {
            interface.bind(
                name,
                file,
                &mut self.ast.items[first..],
                &mut self.verified_modules,
            );
        }
    }

    pub(crate) fn imports_std_module(&self, expected: &str) -> bool {
        let (Some(root), Some(expected)) =
            (self.symbols.lookup("std"), self.symbols.lookup(expected))
        else {
            return false;
        };
        std_imports(&self.ast.modules, root).any(|module| module == expected)
    }

    pub(crate) fn load_std_module(&mut self, module: &'static str) {
        if self.stdlib_imported.insert(module) {
            for &(_, name, text) in stdlib::IMPORTED.iter().filter(|entry| entry.0 == module) {
                self.load_bundled(name, text);
            }
        }
    }

    pub(crate) fn can_reuse_bundled_bodies(&mut self) -> bool {
        if !self.stdlib_loaded || !self.diagnostics.is_empty() {
            return false;
        }
        self.load_imported_std();
        self.diagnostics.is_empty()
            && self.stdlib_imported.is_empty()
            && stdlib::body_scope::candidate(self)
    }

    /// Parse every import-only bundled module that a parsed module names, until
    /// no newly parsed module names another. Identity still covers all of them.
    pub(crate) fn load_imported_std(&mut self) {
        if !self.stdlib_loaded {
            return;
        }
        let Some(root) = self.symbols.lookup("std") else {
            return;
        };
        let mut first = 0;
        while first < self.ast.modules.len() {
            let imports: BTreeSet<_> = std_imports(&self.ast.modules[first..], root).collect();
            first = self.ast.modules.len();
            if imports.is_empty() {
                return;
            }
            let wanted: BTreeSet<_> = stdlib::IMPORTED
                .iter()
                .map(|entry| entry.0)
                .filter(|module| {
                    !self.stdlib_imported.contains(module)
                        && self
                            .symbols
                            .lookup(module)
                            .is_some_and(|id| imports.contains(&id))
                })
                .collect();
            if wanted.is_empty() {
                return;
            }
            // Preserve the manifest's source order for stable diagnostics.
            for &(module, name, text) in stdlib::IMPORTED {
                if wanted.contains(module) {
                    self.stdlib_imported.insert(module);
                    self.load_bundled(name, text);
                }
            }
        }
    }

    pub fn parse(&mut self, file: FileId) {
        let tokens = self.lex(file);
        self.parse_tokens(file, &tokens);
    }

    pub(crate) fn parse_editor(&mut self, file: FileId) -> syntax::parser::ArgumentLists {
        let tokens = self.lex(file);
        syntax::parser::parse_for_editor(
            file,
            &tokens,
            &mut self.symbols,
            &mut self.ast,
            &mut self.diagnostics,
        )
    }

    fn lex(&mut self, file: FileId) -> Vec<Token> {
        syntax::lexer::lex(
            self.sources.file(file),
            &mut self.symbols,
            &mut self.diagnostics,
        )
    }

    fn parse_tokens(&mut self, file: FileId, tokens: &[Token]) {
        syntax::parser::parse(
            file,
            tokens,
            &mut self.symbols,
            &mut self.ast,
            &mut self.diagnostics,
        );
    }

    pub fn add_external_summary(
        &mut self,
        path: impl AsRef<std::path::Path>,
        text: String,
    ) -> Option<external::Digest> {
        self.external_summaries
            .add(path, text, &mut self.sources, &mut self.diagnostics)
    }
    pub fn trust_summary(&mut self, digest: external::Digest) {
        self.external_summaries.trust(digest);
    }
}

fn std_imports(modules: &[Module], std_root: Symbol) -> impl Iterator<Item = Symbol> + '_ {
    modules.iter().flat_map(move |module| {
        module
            .imports
            .iter()
            .filter_map(move |import| match import.path.as_slice() {
                [root, leaf] if root.symbol == std_root => Some(leaf.symbol),
                _ => None,
            })
    })
}
