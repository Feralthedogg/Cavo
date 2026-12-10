use super::*;
use crate::hir::callables;
use crate::types::GenericArg;

impl Body<'_, '_> {
    pub(super) fn bound_callable_target(
        &mut self,
        callee: ExprId,
        span: Span,
    ) -> Option<ResolvedCall> {
        let (target, borrowed) = match self.type_kind(self.ty(callee)) {
            Ty::Reference { inner, mutable, .. } => (*inner, Some(*mutable)),
            _ => (self.ty(callee), None),
        };
        let mut owners = hir::traits::parameter_owners(&self.context.program.types, target)?;
        owners.insert(self.definition);
        let candidates = owners
            .into_iter()
            .flat_map(|owner| callables::schemas(&self.context.program, owner))
            .filter(|bound| bound.source_subject == target)
            .collect();
        let bound = match callables::strongest(&mut self.context.program, candidates) {
            Ok(bound) => bound?,
            Err(error) => {
                self.context
                    .error("E-CALLABLE-BOUND", error.to_string(), span);
                return Some(ResolvedCall {
                    callee: self.add_expr(H::Error, TyId::ERROR, span),
                    leading_arguments: Vec::new(),
                    generic_arguments: Vec::new(),
                    prelude: Vec::new(),
                });
            }
        };
        let mut prelude = Vec::new();
        let receiver =
            self.closure_receiver(callee, target, borrowed, bound.kind, &mut prelude, span);
        let arguments = self.context.program.types.generic_arguments(bound.owner);
        let signature = self.context.program.types.generalize_callable(
            self.context.definition(bound.definition).ty,
            bound.definition,
        )?;
        let callee = self.add_expr(H::Definition(bound.definition), signature, span);
        Some(ResolvedCall {
            callee,
            leading_arguments: vec![receiver],
            generic_arguments: arguments,
            prelude,
        })
    }

    pub(super) fn infer_callable_arguments(
        &mut self,
        owner: DefId,
        slots: &mut generics::GenericSlots<'_>,
        result_hints: &[Option<GenericArg>],
        span: Span,
    ) {
        for bound in callables::schemas(&self.context.program, owner) {
            let Ty::Parameter {
                owner: found,
                index,
            } = self.type_kind(bound.subject)
            else {
                continue;
            };
            if *found != bound.definition {
                continue;
            }
            let index = *index as usize;
            let Some(GenericArg::Type(actual)) = slots
                .inferred
                .get(index)
                .copied()
                .flatten()
                .or(result_hints.get(index).copied().flatten())
            else {
                continue;
            };
            let Ok(actual) =
                callables::inference_signature(&mut self.context.program, actual, bound.kind)
            else {
                continue;
            };
            let Some(actual) = self.context.program.types.open_callable_binder(actual) else {
                continue;
            };
            let Some(pattern) = self.context.program.types.open_callable(bound.signature) else {
                continue;
            };
            self.infer_generic_with(pattern, actual, bound.definition, slots, 1, span);
        }
    }
}
