use super::*;

impl Body<'_, '_> {
    pub(super) fn record_literal_origin(&mut self, target: &ast::RecordTarget) -> Option<Origin> {
        match target {
            ast::RecordTarget::Path(path) => self.record_origin(path),
            ast::RecordTarget::Type(owner) => {
                let ty = self.resolve_type(*owner);
                Some(Origin::Nominal(NominalOrigin {
                    ty,
                    alias: None,
                    seed: Seed::Fixed,
                }))
            }
            ast::RecordTarget::Variant { owner, name } => {
                let ty = self.resolve_type(*owner);
                let Ty::Named { definition, .. } = self.type_kind(ty) else {
                    return None;
                };
                let Some(&variant) = self.context.variants.get(&(*definition, name.symbol)) else {
                    self.context.error(
                        "E-VARIANT-FIELDS",
                        "this type has no variant with that name",
                        name.span,
                    );
                    return None;
                };
                Some(Origin::Variant {
                    definition: variant,
                    instance: Some(ty),
                })
            }
        }
    }

    pub(super) fn named_target(
        &mut self,
        variant: DefId,
        expected: Option<TyId>,
        span: Span,
    ) -> Option<Construction> {
        let Some(names) = self
            .context
            .program
            .named_variant_fields(variant)
            .map(<[_]>::to_vec)
        else {
            self.context.error(
                "E-VARIANT-FIELDS",
                "this variant has no named payload",
                span,
            );
            return None;
        };
        let hir::DefinitionKind::Variant { parent, .. } = self.context.definition(variant).kind
        else {
            unreachable!()
        };
        let Ty::Function { parameters, .. } = self.type_kind(self.context.definition(variant).ty)
        else {
            unreachable!("named constructor signature")
        };
        let fields: Vec<_> = names
            .into_iter()
            .zip(parameters)
            .map(|(name, &ty)| hir::Field {
                name,
                ty,
                visibility: ast::Visibility::Public,
                span,
            })
            .collect();
        let mut inferred = self.record_parameters(parent);
        if let Some(expected) = expected
            && let Ty::Named {
                definition,
                arguments,
            } = self.type_kind(expected)
            && *definition == parent
        {
            for (slot, &argument) in inferred.iter_mut().zip(arguments) {
                *slot = Some(argument);
            }
        }
        let mut construction = Construction::new(parent, inferred, None, &fields);
        construction.kind = Constructor::Variant(variant);
        Some(construction)
    }

    pub(super) fn named_constructor(
        &mut self,
        variant: DefId,
        fields: Vec<(u32, ExprId)>,
        ty: TyId,
        span: Span,
    ) -> ExprId {
        let count = self
            .context
            .program
            .named_variant_fields(variant)
            .expect("named constructor")
            .len();
        let mut values = vec![None; count];
        let mut statements = Vec::with_capacity(fields.len());
        for (index, value) in fields {
            let ty = self.ty(value);
            let source = self.expr(value).span;
            let local = self.pattern_temporary(ty, source);
            // Evaluate in source order; only the already-owned temporaries are
            // permuted into declaration order. Partial failure cleans them in
            // the ordinary MIR block/drop path.
            statements.push(self.add_stmt(
                S::Declare {
                    local,
                    initializer: Some(value),
                },
                source,
            ));
            let read = self.add_expr(H::Local(local), ty, source);
            values[index as usize] = Some(self.add_expr(
                H::Unary {
                    op: U::Move,
                    operand: read,
                },
                ty,
                source,
            ));
        }
        let Some(arguments) = values.into_iter().collect::<Option<Vec<_>>>() else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let value = self.call_values(variant, &arguments, Some(ty), span);
        self.add_expr(
            H::BlockValue {
                body: hir::Block { statements, span },
                value: Some(value),
            },
            ty,
            span,
        )
    }
}
