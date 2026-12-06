//! Resolve declarations and collect type-level obligations before ownership analysis.
use super::{Cancelled, Compilation};
use crate::{
    contracts, diagnostic::Diagnostic, hir, mir, obligations, sema, source, stdlib,
    types::TypeContext,
};
use std::{collections::HashSet, sync::atomic::AtomicBool};

impl Compilation {
    /// Typed interface extraction is not borrow/effect verification.
    pub fn check_types(&mut self) -> Option<hir::Program> {
        self.warnings.clear();
        self.local_analysis = None;
        self.mir_analysis = None;
        self.editor_effects = None;
        self.contract_context.snapshot = None;
        self.contract_audit = contracts::Audit::default();
        let output = self.resolve_hir()?;
        self.finish_types(output)
    }

    pub(super) fn finish_types(&mut self, mut output: hir::Program) -> Option<hir::Program> {
        // Scoped native checks allow only bundled implementations here.
        // Their destructor proofs must be established before the result is used.
        let cleanup = (!self.omit_bundled_bodies)
            .then(|| sema::validate_destructors(&mut output, &mut self.diagnostics))
            .flatten();
        obligations::collect(
            &mut output,
            &self.symbols,
            &self.sources,
            &mut self.diagnostics,
            &mut self.warnings,
        );
        // Resource annotations do not change the bodies, calls or type facts
        // used by the current destructor and defer checks.
        mir::effects::validate_defers(&mut output, &mut self.diagnostics, cleanup);
        self.contract_audit = contracts::Audit::collect(
            &output,
            &self.symbols,
            &self
                .verified_modules
                .keys()
                .copied()
                .chain(self.stdlib_files.iter().copied())
                .collect(),
        );
        if self.deny_local_assume {
            self.diagnostics.extend(self.contract_audit.deny_local());
        }
        self.diagnostics.is_empty().then_some(output)
    }

    fn resolve_hir(&mut self) -> Option<hir::Program> {
        self.load_imported_std();
        self.validate_input_modules()?;
        self.expand_derives()?;
        let output = self
            .resolve_source(None, None, None)
            .expect("ordinary source resolution has no cancellation signal");
        self.validate_hir(&output).then_some(output)
    }

    pub(super) fn resolve_editor_source(
        &mut self,
        bodies: Option<&HashSet<source::Span>>,
        types: Option<TypeContext>,
        cancel: Option<&AtomicBool>,
    ) -> Result<hir::Program, Cancelled> {
        let output = self.resolve_source(bodies, types, cancel)?;
        if !output.types.editor_slots_over_budget() {
            return Ok(output);
        }
        // Bound retained slots independently of the ordinary compiler's
        // limits. Discard diagnostics from the oversized speculative arena.
        drop(output);
        self.diagnostics.clear();
        self.warnings.clear();
        self.resolve_source(bodies, None, cancel)
    }

    fn resolve_source(
        &mut self,
        editor_bodies: Option<&HashSet<source::Span>>,
        editor_types: Option<TypeContext>,
        cancel: Option<&AtomicBool>,
    ) -> Result<hir::Program, Cancelled> {
        sema::check_with_modules(
            &self.ast,
            &self.sources,
            &self.symbols,
            &mut self.diagnostics,
            sema::ModuleProviders {
                verified: &self.verified_modules,
                bundled: &self.stdlib_files,
                omit_bundled_bodies: self.omit_bundled_bodies,
                navigation: self.navigation.as_mut(),
                native_function_roots: self.native_function_roots.as_ref(),
                editor_bodies,
                editor_types,
                cancel,
                warnings: Some(&mut self.warnings),
            },
            &self.derives,
            self.capture_interface_effects,
        )
    }

    pub(super) fn validate_hir(&mut self, output: &hir::Program) -> bool {
        if !self.diagnostics.is_empty() {
            return false;
        }
        if self.omit_bundled_bodies && !stdlib::body_scope::independent(output, &self.stdlib_files)
        {
            return false;
        }
        if let Err(error) = output.validate() {
            if let Some(source) = self.sources.files().first() {
                self.diagnostics.push(Diagnostic::error(
                    "E-HIR-INTERNAL",
                    format!("internal frontend invariant failed: {error}"),
                    source::Span::new(source.id, 0, 0),
                ));
            }
            return false;
        }
        true
    }

    pub(super) fn expand_derives(&mut self) -> Option<()> {
        if !self.diagnostics.is_empty() {
            return None;
        }
        self.derives.expand(
            &mut self.ast,
            &mut self.symbols,
            &self.stdlib_files,
            &mut self.diagnostics,
        );
        self.diagnostics.is_empty().then_some(())
    }
}
