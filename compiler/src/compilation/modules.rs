use crate::{
    Compilation,
    diagnostic::{Diagnostic, report},
    source::Span,
};
use std::collections::BTreeSet;

impl Compilation {
    pub(crate) fn validate_input_modules(&mut self) -> Option<()> {
        self.validate_std_namespace()?;
        let files: BTreeSet<_> = self
            .ast
            .modules
            .iter()
            .filter(|m| {
                !self.stdlib_files.contains(&m.file) && !self.verified_modules.contains_key(&m.file)
            })
            .map(|m| m.file)
            .collect();
        if files.len() > 1 {
            self.require_explicit_module_declarations()?;
        }
        self.diagnostics.is_empty().then_some(())
    }

    fn validate_std_namespace(&mut self) -> Option<()> {
        if self.stdlib_files.is_empty() {
            return Some(());
        }
        for module in &self.ast.modules {
            if self.stdlib_files.contains(&module.file)
                || self.verified_modules.contains_key(&module.file)
            {
                continue;
            }
            if let Some(root) = module.name.first()
                && self.symbols.get(root.symbol) == "std"
            {
                report(
                    &mut self.diagnostics,
                    Diagnostic::error(
                        "E-MODULE-RESERVED",
                        "user source cannot extend the bundled std namespace",
                        root.span,
                    )
                    .primary_label("this namespace contains private standard-library storage")
                    .help("declare your own module and import the public std APIs"),
                );
            }
        }
        self.diagnostics.is_empty().then_some(())
    }

    pub(crate) fn require_explicit_module_declarations(&mut self) -> Option<()> {
        for module in &self.ast.modules {
            if module.name.is_empty()
                && !self.stdlib_files.contains(&module.file)
                && !self.verified_modules.contains_key(&module.file)
            {
                report(&mut self.diagnostics, Diagnostic::error("E-MODULE-DECL",
                    "this source file requires an explicit module declaration", Span::new(module.file, 0, 0))
                    .primary_label("declare the module before all imports and items")
                    .help("add `module package::path;`; only a single standalone CLI source may omit it"));
            }
        }
        self.diagnostics.is_empty().then_some(())
    }
}
