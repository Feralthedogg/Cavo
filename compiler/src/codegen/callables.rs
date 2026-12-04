//! Finite direct-call lowering for the pinned runtime's image/ABI qualification.
//! Addresses outside the checked linked image never become callable by default.
use super::{body::Emitter, *};

pub(super) fn closed_types(
    program: &mut mono::Program,
    span: Span,
) -> Result<BTreeMap<hir::DefId, TyId>, Error> {
    program
        .mir
        .functions
        .iter()
        .map(|body| {
            let definition = body.definition;
            let ty = program.hir.definitions[definition].ty;
            // Function values close declaration lifetimes, just as MIR validation
            // does. Comparing raw declaration regions would lose HRTB candidates.
            let ty = program
                .hir
                .types
                .generalize_callable(ty, definition)
                .ok_or_else(|| {
                    super::problem(span, "native callable generalization limit exceeded")
                })?;
            Ok((definition, ty))
        })
        .collect()
}

impl Emitter<'_, '_> {
    pub(super) fn function_targets(&self, ty: TyId) -> Result<BTreeSet<hir::DefId>, Error> {
        if self.module.is_separate_library() {
            return Err(self.error(
                "indirect function dispatch in a library package requires whole-program compilation",
            ));
        }
        let types = &self.module.program.hir.types;
        let targets = self
            .module
            .callable_types
            .iter()
            .filter(|(_, signature)| types.compatible(**signature, ty))
            .map(|(&definition, _)| definition)
            .collect();
        self.bounded_targets(targets)
    }

    pub(super) fn dynamic_targets(
        &self,
        method: hir::DefId,
    ) -> Result<BTreeSet<hir::DefId>, Error> {
        if self.module.is_separate_library() {
            return Err(self.error(
                "dynamic trait dispatch in a library package requires whole-program compilation",
            ));
        }
        let targets = self
            .module
            .program
            .hir
            .vtables
            .iter()
            .flat_map(|table| &table.slots)
            .filter(|slot| {
                slot.declaration == method
                    && self.module.local_functions.contains(&slot.implementation)
            })
            .map(|slot| slot.implementation)
            .collect();
        self.bounded_targets(targets)
    }

    fn bounded_targets(
        &self,
        targets: BTreeSet<hir::DefId>,
    ) -> Result<BTreeSet<hir::DefId>, Error> {
        if targets.is_empty() || targets.len() > 128 {
            return Err(self.error("native indirect dispatch requires 1..128 compatible linked Cavo targets; rebuild the complete source image"));
        }
        Ok(targets)
    }

    pub(super) fn guarded_invoke(
        &mut self,
        callee: &str,
        destination: &str,
        slots: &[String],
        targets: &BTreeSet<hir::DefId>,
        labels: &[String],
    ) -> Result<(), Error> {
        for &definition in targets {
            let function = self.module.function(definition);
            let matches = self.ir.temp(format!("icmp eq ptr {callee}, {function}"));
            let invoke = self.ir.fresh("dispatch_call");
            let next = self.ir.fresh("dispatch_next");
            self.ir
                .line(format!("br i1 {matches}, label %{invoke}, label %{next}"));
            self.ir.start(&invoke);
            self.invoke(&function, destination, slots, labels)?;
            self.ir.start(&next);
        }
        self.abort()
    }
}
