use super::*;
use crate::sema::FieldShorthand;

#[derive(Clone, Copy)]
struct FieldPattern<'a> {
    source: &'a ast::Pattern,
    label: Span,
}

impl Body<'_, '_> {
    pub(super) fn named_pattern(
        &mut self,
        source: &ast::Pattern,
        subject: Subject,
        depth: usize,
    ) -> PatternKind {
        let ast::PatternKind::Record {
            path,
            contextual,
            fields,
            rest,
        } = &source.kind
        else {
            unreachable!("named pattern syntax")
        };
        let span = source.span;
        let mut ty = subject.ty;
        while let Ty::Reference { inner, .. } = self.type_kind(ty) {
            ty = *inner;
        }
        if crate::locks::guard(&self.context.program, ty).is_some() {
            self.context.error(
                "E-LOCK-STORAGE",
                "guard storage cannot be destructured",
                span,
            );
            for (_, field) in fields {
                self.recover_pattern_bindings(field, depth + 1);
            }
            return PatternKind::Wildcard;
        }
        if crate::cell::element(&self.context.program, ty).is_some() {
            self.context.error(
                "E-CELL-STORAGE",
                "Cell payload cannot be destructured; use its checked operations",
                span,
            );
            for (_, field) in fields {
                self.recover_pattern_bindings(field, depth + 1);
            }
            return PatternKind::Wildcard;
        }
        if !contextual && let Some(fields) = self.record_pattern_fields(source, subject, depth) {
            return PatternKind::Record(fields);
        }
        let Some(variant) = self.pattern_variant(path, subject.ty, *contextual) else {
            if !self.reference_pattern_error(subject.ty, span) {
                self.context.error(
                    "E-MATCH-FIELDS",
                    "this named pattern requires a variant of the matched enum",
                    span,
                );
            }
            for (_, field) in fields {
                self.recover_pattern_bindings(field, depth + 1);
            }
            return PatternKind::Wildcard;
        };
        let Some(names) = self
            .context
            .program
            .named_variant_fields(variant)
            .map(<[_]>::to_vec)
        else {
            self.context
                .error("E-MATCH-FIELDS", "this variant has no named payload", span);
            return PatternKind::Wildcard;
        };
        let selected = self.named_pattern_fields(&names, fields, *rest, depth, span);
        let types = self.variant_fields(subject.ty, variant);
        self.variant_pattern_field_references(variant, &selected, &types);
        let fields = self.typed_pattern_fields(selected, types, depth, span);
        PatternKind::Variant {
            definition: variant,
            fields,
        }
    }

    fn variant_pattern_field_references(
        &mut self,
        variant: DefId,
        fields: &[Option<FieldPattern<'_>>],
        types: &[TyId],
    ) {
        let Some(navigation) = &mut self.context.navigation else {
            return;
        };
        for (index, (field, &ty)) in fields.iter().zip(types).enumerate() {
            if let Some(field) = field {
                navigation.reference_variant_field(variant, index, field.label, ty);
            }
        }
    }

    fn typed_pattern_fields(
        &mut self,
        selected: Vec<Option<FieldPattern<'_>>>,
        types: Vec<TyId>,
        depth: usize,
        span: Span,
    ) -> Vec<Pattern> {
        selected
            .into_iter()
            .zip(types)
            .map(|(source, ty)| match source {
                Some(FieldPattern { source, label }) => self.pattern(
                    source,
                    Subject {
                        ty,
                        shorthand: label == source.span,
                    },
                    depth + 1,
                ),
                None => Pattern {
                    kind: PatternKind::Wildcard,
                    ty,
                    span,
                },
            })
            .collect()
    }

    fn named_pattern_fields<'a>(
        &mut self,
        names: &[Symbol],
        fields: &'a [(ast::Name, ast::Pattern)],
        rest: bool,
        depth: usize,
        span: Span,
    ) -> Vec<Option<FieldPattern<'a>>> {
        let mut selected = vec![None; names.len()];
        for (name, pattern) in fields {
            let Some(index) = names.iter().position(|n| *n == name.symbol) else {
                self.context.error(
                    "E-MATCH-FIELDS",
                    "unknown field in named payload pattern",
                    name.span,
                );
                self.recover_pattern_bindings(pattern, depth + 1);
                continue;
            };
            if selected[index].is_some() {
                self.context.error(
                    "E-MATCH-FIELDS",
                    "duplicate field in named payload pattern",
                    name.span,
                );
                self.recover_pattern_bindings(pattern, depth + 1);
            } else {
                selected[index] = Some(FieldPattern {
                    source: pattern,
                    label: name.span,
                });
                self.context
                    .field_shorthand(name.span, pattern.span, FieldShorthand::Pattern);
            }
        }
        if !rest && selected.iter().any(Option::is_none) {
            self.context.error(
                "E-MATCH-FIELDS",
                "name every payload field or add `..`",
                span,
            );
        }
        selected
    }

    fn record_pattern_fields(
        &mut self,
        source: &ast::Pattern,
        subject: Subject,
        depth: usize,
    ) -> Option<Vec<Pattern>> {
        let ast::PatternKind::Record {
            path, fields, rest, ..
        } = &source.kind
        else {
            return None;
        };
        let span = source.span;
        let Ty::Named {
            definition,
            arguments,
        } = self.type_kind(subject.ty).clone()
        else {
            return None;
        };
        let slot = self.context.record_indices[definition.0 as usize]?;
        let found = self.context.resolve(self.module, path)?;
        let matches = found == definition
            || matches!(self.type_kind(self.context.definition(found).ty), Ty::Named { definition: target, .. } if *target == definition);
        if !matches {
            return None;
        }
        if self.context.program.records[slot].bitfield.is_some() {
            self.context.error(
                "E-BITFIELD-PATTERN",
                "bitfield members must be read as values before pattern matching",
                span,
            );
            return None;
        }
        if self.context.definition(definition).kind == hir::DefinitionKind::Union {
            self.context.error(
                "E-MATCH-FIELDS",
                "union patterns cannot establish an active field",
                span,
            );
        }
        let declared = self.context.program.records[slot].fields.clone();
        if self.context.navigation.is_some() {
            for (name, _) in fields {
                if let Some(field) = declared.iter().find(|field| field.name == name.symbol) {
                    self.context
                        .field_reference(name.span, field.span, field.ty);
                }
            }
        }
        let names: Vec<_> = declared.iter().map(|field| field.name).collect();
        let selected = self.named_pattern_fields(&names, fields, *rest, depth, span);
        let mut types = Vec::with_capacity(declared.len());
        for (field, source) in declared.iter().zip(&selected) {
            types.push(
                self.context
                    .program
                    .types
                    .substitute(field.ty, definition, &arguments),
            );
            if let Some(FieldPattern { source, .. }) = source
                && !self
                    .context
                    .field_visible(definition, field.visibility, self.module)
            {
                self.context
                    .error("E-NAME-PRIVATE", "pattern field is private", source.span);
            }
        }
        Some(self.typed_pattern_fields(selected, types, depth, span))
    }
}
