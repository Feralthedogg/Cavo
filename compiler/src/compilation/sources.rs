//! Parse inputs and install bundled or verified source modules.
use super::Compilation;
use crate::{external, source::FileId, stdlib, syntax};

impl Compilation {
    /// Compiler fixtures may use `default()` to supply isolated language items.
    /// Normal programs load the exact bundled sources, without filesystem search.
    pub fn with_std() -> Self {
        let mut compilation = Self::default();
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
        match self.sources.add(name, text.into()) {
            Ok(file) => {
                self.stdlib_files.insert(file);
                let first = self.ast.items.len();
                self.parse(file);
                for interface in &self.bundled_interfaces {
                    interface.bind(
                        name,
                        file,
                        &mut self.ast.items[first..],
                        &mut self.verified_modules,
                    );
                }
            }
            Err(message) => panic!("invalid bundled standard library: {message}"),
        }
    }

    pub(crate) fn imports_std_module(&self, expected: &str) -> bool {
        self.ast.modules.iter().any(|parsed| {
            parsed.imports.iter().any(|import| {
                matches!(import.path.as_slice(), [root, leaf]
                    if self.symbols.get(root.symbol) == "std"
                        && self.symbols.get(leaf.symbol) == expected)
            })
        })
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
        loop {
            let wanted: std::collections::BTreeSet<_> = stdlib::IMPORTED
                .iter()
                .map(|entry| entry.0)
                .filter(|module| {
                    !self.stdlib_imported.contains(module) && self.imports_std_module(module)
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
        let tokens = syntax::lexer::lex(
            self.sources.file(file),
            &mut self.symbols,
            &mut self.diagnostics,
        );
        syntax::parser::parse(
            file,
            &tokens,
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
