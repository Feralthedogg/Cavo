use super::*;
use crate::{
    hir::{ClosureKind, ExprKind as H, callables::Target},
    syntax::ast::UnaryOp,
    types::Ty,
};

impl Builder<'_> {
    pub(super) fn resolve_bound_call(
        &mut self,
        function: &mut hir::Function,
        index: usize,
        definition: hir::DefId,
        arguments: &[GenericArg],
    ) -> Result<Option<hir::traits::MethodSelection>, Error> {
        let bound = self.program.modular.callables[&definition].clone();
        let span = function.expressions[index].span;
        hir::callables::check_bound(&mut self.program, &bound, arguments)
            .map_err(|error| problem(span, "E-CALLABLE-BOUND", error.to_string()))?;
        let actual = self
            .program
            .types
            .substitute_generics(bound.subject, definition, arguments)
            .map_err(|error| problem(span, "E-MONO-TYPE", error.to_string()))?;
        let target = hir::callables::describe(&mut self.program, actual, bound.kind)
            .map_err(|error| problem(span, "E-CALLABLE-BOUND", error.to_string()))?
            .target;
        match target {
            Target::Pointer { ty, references } => {
                self.lower_pointer_bound(function, index, bound.kind, references, ty)?;
                Ok(None)
            }
            Target::Method {
                selection,
                environment,
                kind,
                references,
            } => {
                hir::traits::check_bounds(
                    &mut self.program,
                    selection.definition,
                    &selection.type_arguments,
                )
                .map_err(|error| problem(span, "E-CALLABLE-BOUND", error.to_string()))?;
                self.lower_method_receiver(
                    function,
                    index,
                    bound.kind,
                    kind,
                    references,
                    environment,
                )?;
                Ok(Some(selection))
            }
        }
    }

    fn lower_pointer_bound(
        &mut self,
        function: &mut hir::Function,
        index: usize,
        kind: ClosureKind,
        references: usize,
        ty: TyId,
    ) -> Result<(), Error> {
        let H::Call { arguments, .. } = &function.expressions[index].kind else {
            return Err(problem(
                function.expressions[index].span,
                "E-MONO-CALL",
                "callable bound must be an ordinary call",
            ));
        };
        let mut callee = arguments[0];
        for _ in 0..references + usize::from(kind != ClosureKind::FnOnce) {
            callee = self.bound_deref(function, callee)?;
        }
        function.expressions[callee].ty = ty;
        let H::Call {
            callee: target,
            arguments,
            parameter_types,
            type_arguments,
        } = &mut function.expressions[index].kind
        else {
            unreachable!();
        };
        *target = callee;
        arguments.remove(0);
        parameter_types.remove(0);
        type_arguments.clear();
        Ok(())
    }

    fn lower_method_receiver(
        &mut self,
        function: &mut hir::Function,
        index: usize,
        requested: ClosureKind,
        actual: ClosureKind,
        references: usize,
        environment: TyId,
    ) -> Result<(), Error> {
        if actual == ClosureKind::FnOnce {
            return Ok(());
        }
        let H::Call { arguments, .. } = &function.expressions[index].kind else {
            return Err(problem(
                function.expressions[index].span,
                "E-MONO-CALL",
                "callable bound must be an ordinary call",
            ));
        };
        let mut receiver = arguments[0];
        for _ in 0..references + usize::from(requested != ClosureKind::FnOnce) {
            receiver = self.bound_deref(function, receiver)?;
        }
        let region = self.program.types.fresh_region();
        let mutable = actual == ClosureKind::FnMut;
        let ty = self.program.types.intern(Ty::Reference {
            region,
            mutable,
            inner: environment,
        });
        let value = hir::ExprId(function.expressions.len() as u32);
        function.expressions.push(hir::Expr {
            kind: H::Unary {
                op: if mutable {
                    UnaryOp::BorrowMut
                } else {
                    UnaryOp::Borrow
                },
                operand: receiver,
            },
            ty,
            span: function.expressions[index].span,
        });
        let H::Call {
            arguments,
            parameter_types,
            ..
        } = &mut function.expressions[index].kind
        else {
            unreachable!();
        };
        arguments[0] = value;
        parameter_types[0] = ty;
        Ok(())
    }

    fn bound_deref(
        &mut self,
        function: &mut hir::Function,
        value: hir::ExprId,
    ) -> Result<hir::ExprId, Error> {
        let span = function.expressions[value].span;
        let Ty::Reference { inner, .. } = self.program.types.get(function.expressions[value].ty)
        else {
            return Err(problem(
                span,
                "E-MONO-CALL",
                "callable receiver is not a reference",
            ));
        };
        let ty = *inner;
        let id = hir::ExprId(function.expressions.len() as u32);
        function.expressions.push(hir::Expr {
            kind: H::Unary {
                op: UnaryOp::Dereference,
                operand: value,
            },
            ty,
            span,
        });
        Ok(id)
    }
}
