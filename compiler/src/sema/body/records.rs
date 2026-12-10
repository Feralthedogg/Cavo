use super::*;
mod named;
use crate::{
    sema::FieldShorthand,
    types::{GenericArg, GenericParamKind},
};

struct Construction {
    kind: Constructor,
    definition: DefId,
    fields: HashMap<Symbol, (usize, TyId, ast::Visibility)>,
    initialized: Vec<bool>,
    inferred: Vec<Option<GenericArg>>,
    fixed: Vec<bool>,
    alias: Option<(DefId, TyId)>,
}
enum Constructor {
    Record,
    Variant(DefId),
}
impl Construction {
    fn new(
        definition: DefId,
        inferred: Vec<Option<GenericArg>>,
        alias: Option<(DefId, TyId)>,
        fields: &[hir::Field],
    ) -> Self {
        let fixed = inferred.iter().map(Option::is_some).collect();
        Self {
            kind: Constructor::Record,
            definition,
            inferred,
            fixed,
            alias,
            initialized: vec![false; fields.len()],
            fields: fields
                .iter()
                .enumerate()
                .map(|(index, field)| (field.name, (index, field.ty, field.visibility)))
                .collect(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Seed {
    Fixed,
    Infer,
}
struct NominalOrigin {
    ty: TyId,
    alias: Option<(DefId, TyId)>,
    seed: Seed,
}

enum Origin {
    Nominal(NominalOrigin),
    Variant {
        definition: DefId,
        instance: Option<TyId>,
    },
}

impl Body<'_, '_> {
    pub(super) fn record(
        &mut self,
        syntax: &ast::RecordTarget,
        fields: &[(ast::Name, ast::ExprId)],
        expected: Option<TyId>,
        span: Span,
    ) -> ExprId {
        let target = match self.record_literal_origin(syntax) {
            Some(Origin::Variant {
                definition,
                instance,
            }) => self.named_target(definition, instance.or(expected), span),
            Some(Origin::Nominal(origin)) => {
                if let Ty::Named { definition, .. } = *self.type_kind(origin.ty)
                    && let Some(packed) = self.packed_literal(definition, fields, span)
                {
                    return packed;
                }
                self.record_target(origin, expected, span)
            }
            None => None,
        };
        let Some(mut construction) = target else {
            for &(_, value) in fields {
                self.expression(value, None);
            }
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let values = self.record_values(fields, &mut construction, span);
        let union =
            self.context.definition(construction.definition).kind == hir::DefinitionKind::Union;
        if union && values.len() != 1 {
            self.context.error(
                "E-UNION-INIT",
                "union construction must select exactly one active field",
                span,
            );
        } else if !union && construction.initialized.contains(&false) {
            self.context.error(
                "E-FIELD-MISSING",
                "record literal must initialize every field",
                span,
            );
        }
        if union && self.contract_depth == 0 {
            self.context.error(
                "E-CONTRACT-BOUNDARY",
                "union construction requires a contract boundary",
                span,
            );
        }
        self.finish_record(construction, values, span)
    }

    fn record_target(
        &mut self,
        origin: NominalOrigin,
        expected: Option<TyId>,
        span: Span,
    ) -> Option<Construction> {
        let NominalOrigin {
            ty: template,
            alias,
            seed,
        } = origin;
        let Ty::Named {
            definition,
            arguments: template_arguments,
        } = self.type_kind(template).clone()
        else {
            self.context.error(
                "E-TYPE-RECORD",
                "record literal requires a known struct type",
                span,
            );
            return None;
        };
        let Some(index) = self
            .context
            .record_indices
            .get(definition.0 as usize)
            .copied()
            .flatten()
        else {
            self.context.error(
                "E-TYPE-RECORD",
                "record literal requires a struct type",
                span,
            );
            return None;
        };
        if self.context.program.tasks.task == Some(definition) {
            self.context.error(
                "E-TASK-CONSTRUCT",
                "task handles can only be created by checked task admission",
                span,
            );
            return None;
        }
        if self.context.program.thread_executor == Some(definition)
            || self.context.program.local_spawner == Some(definition)
            || self.context.program.supervisor == Some(definition)
            || self.context.program.observation == Some(definition)
            || self.context.program.local_key == Some(definition)
            || self.context.program.sender == Some(definition)
            || self.context.program.receiver == Some(definition)
            || self.context.program.mutex == Some(definition)
            || self.context.program.mutex_guard == Some(definition)
            || self.context.program.condvar == Some(definition)
            || self.context.program.arc == Some(definition)
            || self.context.program.weak == Some(definition)
            || self.context.program.cell == Some(definition)
            || self.context.program.atomic == Some(definition)
            || self.context.program.owned == Some(definition)
            || self.context.program.vector == Some(definition)
        {
            self.context.error(
                "E-OWNED-CONSTRUCT",
                "owned storage can only be created by its checked constructors",
                span,
            );
            return None;
        }
        let mut inferred = self.record_parameters(definition);
        if seed == Seed::Fixed {
            inferred
                .iter_mut()
                .zip(template_arguments)
                .for_each(|(slot, value)| *slot = Some(value));
        } else if let Some(expected) = expected
            && let Ty::Named {
                definition: found,
                arguments,
            } = self.type_kind(expected)
            && *found == definition
        {
            inferred
                .iter_mut()
                .zip(arguments)
                .for_each(|(slot, &value)| *slot = Some(value));
        }
        let fields = &self.context.program.records[index].fields;
        Some(Construction::new(definition, inferred, alias, fields))
    }

    fn record_origin(&mut self, path: &[ast::Name]) -> Option<Origin> {
        if path.len() > 1
            && let Some(owner) = self.context.lookup(self.module, &path[..path.len() - 1])
            && let Ty::Named { definition, .. } = self.type_kind(self.context.definition(owner).ty)
            && let Some(&variant) = self
                .context
                .variants
                .get(&(*definition, path.last()?.symbol))
        {
            let prefix = self.context.definition(owner);
            if prefix.kind == hir::DefinitionKind::TypeAlias
                && !prefix.generic_parameter_kinds.is_empty()
            {
                self.context.error(
                    "E-TYPE-INFER",
                    "a generic enum alias requires explicit owner arguments here",
                    path[0].span,
                );
                return None;
            }
            let instance = (prefix.kind == hir::DefinitionKind::TypeAlias).then_some(prefix.ty);
            return Some(Origin::Variant {
                definition: variant,
                instance,
            });
        }
        if path.len() == 1
            && self.context.symbols.get(path[0].symbol) == "Self"
            && let Some(&ty) = self.generic_types.get(&path[0].symbol)
        {
            if self.type_is_error(ty) {
                return None;
            }
            return Some(Origin::Nominal(NominalOrigin {
                ty,
                alias: None,
                seed: Seed::Fixed,
            }));
        }
        let owner = self.context.resolve(self.module, path)?;
        let definition = self.context.definition(owner);
        if matches!(definition.kind, hir::DefinitionKind::Variant { .. }) {
            let instance = if path.len() > 1 {
                self.context
                    .resolve(self.module, &path[..path.len() - 1])
                    .and_then(|id| {
                        let prefix = self.context.definition(id);
                        (prefix.kind == hir::DefinitionKind::TypeAlias
                            && prefix.generic_parameter_kinds.is_empty())
                        .then_some(prefix.ty)
                    })
            } else {
                None
            };
            return Some(Origin::Variant {
                definition: owner,
                instance,
            });
        }
        let ty = definition.ty;
        if self.type_is_error(ty) {
            return None;
        }
        let alias = (definition.kind == hir::DefinitionKind::TypeAlias).then_some((owner, ty));
        let seed = if alias.is_some() && definition.generic_parameter_kinds.is_empty() {
            Seed::Fixed
        } else {
            Seed::Infer
        };
        Some(Origin::Nominal(NominalOrigin { ty, alias, seed }))
    }

    fn record_parameters(&mut self, definition: DefId) -> Vec<Option<GenericArg>> {
        let kinds = self
            .context
            .definition(definition)
            .generic_parameter_kinds
            .clone();
        kinds
            .into_iter()
            .map(|kind| {
                (kind == GenericParamKind::Lifetime)
                    .then(|| GenericArg::Lifetime(self.context.program.types.fresh_region()))
            })
            .collect()
    }

    fn record_field(
        &mut self,
        construction: &mut Construction,
        name: ast::Name,
    ) -> Option<(usize, TyId)> {
        let Some(&(index, ty, visibility)) = construction.fields.get(&name.symbol) else {
            self.context
                .error("E-TYPE-FIELD", "unknown field in record literal", name.span);
            return None;
        };
        if std::mem::replace(&mut construction.initialized[index], true) {
            self.context.error(
                "E-FIELD-DUPLICATE",
                "field initialized more than once",
                name.span,
            );
        }
        if !self.context.visible(
            visibility,
            self.context.definition(construction.definition).module,
            self.module,
        ) {
            self.context.error(
                "E-NAME-PRIVATE",
                "cannot initialize private field",
                name.span,
            );
        }
        Some((index, ty))
    }

    fn record_values(
        &mut self,
        fields: &[(ast::Name, ast::ExprId)],
        construction: &mut Construction,
        span: Span,
    ) -> Vec<(u32, ExprId, TyId)> {
        let mut values = Vec::with_capacity(fields.len());
        let mut effects = generics::EffectInference::default();
        // Keep source evaluation order; the declaration index selects storage.
        for &(name, value) in fields {
            let Some((index, ty)) = self.record_field(construction, name) else {
                self.expression(value, None);
                continue;
            };
            self.context.field_shorthand(
                name.span,
                self.context.ast.expr(value).span,
                FieldShorthand::Initializer,
            );
            let hint = self.record_hint(ty, construction, span);
            let value = self.expression(value, hint);
            let value_ty = self.ty(value);
            self.initializer_field_reference(
                construction,
                index,
                name.span,
                hint.unwrap_or(value_ty),
            );
            let mut slots = generics::GenericSlots::new(
                &mut construction.inferred,
                &construction.fixed,
                &mut effects,
            );
            self.infer_generic_with(ty, value_ty, construction.definition, &mut slots, 1, span);
            values.push((index as u32, value, ty));
        }
        values
    }

    fn initializer_field_reference(
        &mut self,
        construction: &Construction,
        index: usize,
        span: Span,
        ty: TyId,
    ) {
        let Some(navigation) = &mut self.context.navigation else {
            return;
        };
        match construction.kind {
            Constructor::Record => {
                if let Some(slot) = self.context.record_indices[construction.definition.0 as usize]
                {
                    let field = self.context.program.records[slot].fields[index].span;
                    navigation.reference_field(span, field, ty);
                }
            }
            Constructor::Variant(variant) => {
                navigation.reference_variant_field(variant, index, span, ty)
            }
        }
    }

    fn record_hint(&mut self, ty: TyId, construction: &Construction, span: Span) -> Option<TyId> {
        if self.mentions_unfixed_effect(ty, construction.definition, &construction.fixed) {
            return None;
        }
        let arguments = construction
            .inferred
            .iter()
            .copied()
            .collect::<Option<Vec<_>>>()?;
        Some(self.record_field_type(ty, construction.definition, &arguments, span))
    }

    fn record_field_type(
        &mut self,
        ty: TyId,
        owner: DefId,
        arguments: &[GenericArg],
        span: Span,
    ) -> TyId {
        let ty = self
            .context
            .program
            .types
            .substitute_generics(ty, owner, arguments)
            .unwrap_or_else(|error| {
                self.context.error("E-CONST-EVAL", error.to_string(), span);
                TyId::ERROR
            });
        match crate::ctfe::normalize_type_constants(
            &mut self.context.program,
            ty,
            crate::ctfe::Limits::default(),
        ) {
            Ok(ty) => ty,
            Err(error) => {
                self.context.report_constant(error);
                TyId::ERROR
            }
        }
    }

    fn finish_record(
        &mut self,
        construction: Construction,
        values: Vec<(u32, ExprId, TyId)>,
        span: Span,
    ) -> ExprId {
        let Some(arguments) = construction
            .inferred
            .into_iter()
            .collect::<Option<Vec<_>>>()
        else {
            self.context.error("E-TYPE-INFER", "record literal requires an expected type or enough field information to infer every generic argument", span);
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        self.context
            .check_generic_bounds(construction.definition, &arguments, span);
        let mut checked = Vec::with_capacity(values.len());
        for (index, value, ty) in values {
            let ty = self.record_field_type(ty, construction.definition, &arguments, span);
            checked.push((index, self.coerce(value, ty)));
        }
        let ty = self.context.program.types.intern(Ty::Named {
            definition: construction.definition,
            arguments,
        });
        if let Some((owner, template)) = construction.alias {
            self.check_record_alias(owner, template, ty, span);
        }
        if let Constructor::Variant(variant) = construction.kind {
            return self.named_constructor(variant, checked, ty, span);
        }
        self.add_expr(
            H::Record {
                definition: construction.definition,
                fields: checked,
            },
            ty,
            span,
        )
    }

    fn check_record_alias(&mut self, owner: DefId, template: TyId, actual: TyId, span: Span) {
        let mut inferred = self.record_parameters(owner);
        self.infer_generic(template, actual, owner, &mut inferred, span);
        let Some(arguments) = inferred.into_iter().collect::<Option<Vec<_>>>() else {
            self.context.error(
                "E-TYPE-INFER",
                "could not infer the record alias arguments",
                span,
            );
            return;
        };
        self.context.check_generic_bounds(owner, &arguments, span);
        let expected = self.record_field_type(template, owner, &arguments, span);
        if !self.context.program.types.compatible(actual, expected) {
            self.mismatch(actual, expected, span);
        }
    }

    pub(super) fn unit_variant_type(
        &mut self,
        definition: DefId,
        expected: Option<TyId>,
        span: Span,
    ) -> Option<TyId> {
        let hir::DefinitionKind::Variant { parent, .. } = self.context.definition(definition).kind
        else {
            return None;
        };
        let ty = self.context.definition(definition).ty;
        if matches!(self.type_kind(ty), Ty::Function { .. }) {
            return None;
        }
        if self
            .context
            .definition(parent)
            .generic_parameter_kinds
            .is_empty()
        {
            return Some(ty);
        }
        if let Some(expected) = expected
            && matches!(self.type_kind(expected), Ty::Named { definition, .. } if *definition == parent)
        {
            return Some(expected);
        }
        self.context.error(
            "E-TYPE-INFER",
            "generic unit variant requires an expected enum type",
            span,
        );
        Some(TyId::ERROR)
    }
}
