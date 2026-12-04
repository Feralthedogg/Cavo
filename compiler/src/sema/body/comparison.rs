use super::*;

impl Body<'_, '_> {
    pub(super) fn trait_equality(
        &mut self,
        op: B,
        left: ExprId,
        right: ExprId,
        span: Span,
    ) -> Option<ExprId> {
        if !matches!(op, B::Equal | B::NotEqual)
            || self.type_is_error(self.ty(left))
            || self.type_is_error(self.ty(right))
        {
            return None;
        }
        let definition = self.context.partial_eq?;
        let method = match self.equality_method(definition, self.ty(left), span) {
            Ok(method) => method,
            Err(()) => return Some(self.add_expr(H::Error, TyId::ERROR, span)),
        };
        let left = self.equality_borrow(left);
        let right = self.equality_borrow(right);
        let value = self.call_values(method, &[left, right], Some(TyId::BOOL), span);
        Some(if op == B::NotEqual {
            self.add_expr(
                H::Unary {
                    op: U::Not,
                    operand: value,
                },
                TyId::BOOL,
                span,
            )
        } else {
            value
        })
    }

    fn equality_method(
        &mut self,
        definition: DefId,
        target: TyId,
        span: Span,
    ) -> Result<DefId, ()> {
        let reference = crate::hir::traits::TraitRef {
            definition,
            arguments: Vec::new(),
        };
        if let Err(error) =
            crate::hir::traits::require_trait(&mut self.context.program, target, &reference)
        {
            report(
                self.context.diagnostics,
                Diagnostic::error(
                    "E-TYPE-OPERATOR",
                    format!("equality requires PartialEq: {error}"),
                    span,
                )
                .help("derive PartialEq, or provide a checked implementation for this type"),
            );
            return Err(());
        }
        self.context
            .program
            .traits
            .iter()
            .find(|t| t.definition == definition)
            .and_then(|t| t.methods.first())
            .map(|m| m.definition)
            .ok_or_else(|| {
                self.context.error(
                    "E-TYPE-OPERATOR",
                    "the standard PartialEq provider has no comparison method",
                    span,
                );
            })
    }

    fn equality_borrow(&mut self, value: ExprId) -> ExprId {
        let region = self.context.program.types.fresh_region();
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable: false,
            inner: self.ty(value),
        });
        self.add_expr(
            H::Unary {
                op: U::Borrow,
                operand: value,
            },
            ty,
            self.expr(value).span,
        )
    }
}
