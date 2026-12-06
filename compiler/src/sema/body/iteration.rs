use super::*;
use crate::{
    hir::{BindingMode, MatchArm, Pattern, PatternKind, traits as model},
    types::GenericArg,
};

impl Body<'_, '_> {
    pub(super) fn iteration(
        &mut self,
        variable: &ast::Variable,
        source: ast::ExprId,
        body: &ast::Block,
        span: Span,
    ) -> S {
        let iterable = self.expression(source, None);
        let ty = self.receiver_type(iterable);
        match self.type_kind(ty) {
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
                let (local, body) = self.iteration_body(variable, *inner, body);
                S::ForIn {
                    local,
                    iterable,
                    body,
                }
            }
            Ty::Error => S::Error,
            _ => self.iterator_loop(variable, iterable, body, span),
        }
    }

    fn iteration_body(
        &mut self,
        variable: &ast::Variable,
        element: TyId,
        body: &ast::Block,
    ) -> (LocalId, hir::Block) {
        if !matches!(self.context.ast.ty(variable.ty).kind, TypeKind::Infer) {
            let declared = self.resolve_type(variable.ty);
            if !self.context.program.types.compatible(element, declared) {
                self.mismatch(element, declared, variable.name.span);
            }
        }
        if variable.initializer.is_some() {
            self.context.error(
                "E-PARSE-FOR",
                "for-in bindings cannot have initializers",
                variable.name.span,
            );
        }
        let before = self.states.clone();
        self.enter_name_scope(body.span);
        let local = self.bind(
            variable.name,
            element,
            !variable.constant,
            Init::Initialized,
        );
        self.record_editor_binding(local, body.span.start);
        self.loops.push(LoopState::new(self.function.locals.len()));
        let (body, _) = self.block(body);
        self.loops.pop();
        self.leave_name_scope();
        self.merge_loop(&before);
        (local, body)
    }

    fn iterator_loop(
        &mut self,
        variable: &ast::Variable,
        iterable: ExprId,
        body: &ast::Block,
        span: Span,
    ) -> S {
        let input_ty = self.ty(iterable);
        let begin = if self.iteration_method(input_ty, "Iterator", span).is_some() {
            iterable
        } else if let Some(method) = self.iteration_method(input_ty, "IntoIterator", span) {
            self.invoke_iteration(method, iterable, span)
        } else {
            return self.iterable_error(
                "for-in requires an array, slice, Iterator or IntoIterator",
                span,
            );
        };
        let ty = self.ty(begin);
        let Some(method) = self.iteration_method(ty, "Iterator", span) else {
            return self.iterable_error("into_iter must return an Iterator", span);
        };
        let iterator = self.pattern_temporary(ty, span);
        self.function.locals[iterator].mutable = true;
        let initialized = self.add_stmt(
            S::Declare {
                local: iterator,
                initializer: Some(begin),
            },
            span,
        );
        let next = self.iterator_next(iterator, method, span);
        let next_ty = self.ty(next);
        let Some(item) = crate::vector::option_value(&self.context.program, next_ty) else {
            return self.iterable_error("Iterator::next must return Option<Item>", span);
        };
        let (binding, body) = self.iteration_body(variable, item, body);
        let step = self.iterator_step(next, binding, body, span);
        let condition = self.add_expr(H::Constant(hir::Constant::Bool(true)), TyId::BOOL, span);
        let repeat = self.add_stmt(
            S::While {
                condition,
                body: hir::Block {
                    statements: vec![step],
                    span,
                },
            },
            span,
        );
        S::Block(hir::Block {
            statements: vec![initialized, repeat],
            span,
        })
    }

    fn iterator_next(
        &mut self,
        iterator: LocalId,
        method: model::MethodSelection,
        span: Span,
    ) -> ExprId {
        let ty = self.function.locals[iterator].ty;
        let place = self.add_expr(H::Local(iterator), ty, span);
        let region = self.context.program.types.fresh_region();
        let receiver_ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable: true,
            inner: ty,
        });
        let receiver = self.add_expr(
            H::Unary {
                op: U::BorrowMut,
                operand: place,
            },
            receiver_ty,
            span,
        );
        self.invoke_iteration(method, receiver, span)
    }

    fn iteration_method(
        &mut self,
        target: TyId,
        name: &str,
        span: Span,
    ) -> Option<model::MethodSelection> {
        let names = ["std", "iter", name]
            .into_iter()
            .map(|name| {
                self.context
                    .symbols
                    .lookup(name)
                    .map(|symbol| ast::Name { symbol, span })
            })
            .collect::<Option<Vec<_>>>()?;
        let owner = self.context.lookup(self.module, &names)?;
        let trait_ = self
            .context
            .program
            .traits
            .iter()
            .find(|item| item.definition == owner)?;
        let declaration = trait_.methods.first()?.definition;
        let reference = model::TraitRef {
            definition: owner,
            arguments: Vec::new(),
        };
        model::require_trait(&mut self.context.program, target, &reference).ok()?;
        let arguments = vec![GenericArg::Type(target)];
        model::select_method(&self.context.program, declaration, &arguments)
            .ok()
            .map(|selected| {
                selected.unwrap_or(model::MethodSelection {
                    definition: declaration,
                    type_arguments: arguments,
                })
            })
    }

    fn invoke_iteration(
        &mut self,
        method: model::MethodSelection,
        receiver: ExprId,
        span: Span,
    ) -> ExprId {
        let ty = self
            .context
            .program
            .types
            .generalize_callable(
                self.context.definition(method.definition).ty,
                method.definition,
            )
            .unwrap_or(TyId::ERROR);
        let callee = self.add_expr(H::Definition(method.definition), ty, span);
        self.call_resolved(
            calls::ResolvedCall {
                callee,
                leading_arguments: vec![receiver],
                generic_arguments: method.type_arguments,
                prelude: Vec::new(),
            },
            &[],
            &[],
            None,
            span,
        )
    }

    fn iterator_step(
        &mut self,
        next: ExprId,
        binding: LocalId,
        body: hir::Block,
        span: Span,
    ) -> StmtId {
        let ty = self.ty(next);
        let [some, none] =
            crate::vector::option_variants(&self.context.program).expect("checked Option");
        let item = self.function.locals[binding].ty;
        let mode = if self.context.is_copy_type(item) {
            BindingMode::Copy
        } else {
            BindingMode::Move
        };
        let binding = Pattern {
            kind: PatternKind::Binding {
                local: binding,
                mode,
            },
            ty: item,
            span,
        };
        let success = self.add_expr(H::BlockValue { body, value: None }, TyId::VOID, span);
        let leave = self.add_stmt(S::Break, span);
        let done = hir::Block {
            statements: vec![leave],
            span,
        };
        let exhausted = self.add_expr(
            H::BlockValue {
                body: done,
                value: None,
            },
            TyId::VOID,
            span,
        );
        let temporary = self.pattern_temporary(ty, span);
        let arms = [
            (some, vec![binding], success),
            (none, Vec::new(), exhausted),
        ]
        .into_iter()
        .map(|(definition, fields, value)| MatchArm {
            pattern: Pattern {
                kind: PatternKind::Variant { definition, fields },
                ty,
                span,
            },
            guard: None,
            value,
        })
        .collect();
        let step = self.add_expr(
            H::Match {
                subject: next,
                temporary,
                arms,
            },
            TyId::VOID,
            span,
        );
        self.add_stmt(S::Expression(step), span)
    }

    fn iterable_error(&mut self, message: &str, span: Span) -> S {
        self.context.error("E-TYPE-ITERABLE", message, span);
        S::Error
    }
}
