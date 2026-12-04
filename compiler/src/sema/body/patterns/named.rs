use super::*;

impl Body<'_, '_> {
    pub(super) fn named_pattern(
        &mut self,
        source: &ast::Pattern,
        subject: Subject,
        properties: &Properties,
        depth: usize,
    ) -> PatternKind {
        let ast::PatternKind::Record { path, fields, rest } = &source.kind else {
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
        if let Some(fields) = self.record_pattern_fields(source, subject, properties, depth) {
            return PatternKind::Record(fields);
        }
        let Some(variant) = self.pattern_variant(path, subject.ty) else {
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
        let fields = self.typed_pattern_fields(selected, types, properties, depth, span);
        PatternKind::Variant {
            definition: variant,
            fields,
        }
    }

    fn typed_pattern_fields(
        &mut self,
        selected: Vec<Option<&ast::Pattern>>,
        types: Vec<TyId>,
        properties: &Properties,
        depth: usize,
        span: Span,
    ) -> Vec<Pattern> {
        selected
            .into_iter()
            .zip(types)
            .map(|(source, ty)| match source {
                Some(source) => self.pattern(source, Subject { ty }, properties, depth + 1),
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
    ) -> Vec<Option<&'a ast::Pattern>> {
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
                selected[index] = Some(pattern);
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
        properties: &Properties,
        depth: usize,
    ) -> Option<Vec<Pattern>> {
        let ast::PatternKind::Record { path, fields, rest } = &source.kind else {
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
        if self.context.definition(definition).kind == hir::DefinitionKind::Union {
            self.context.error(
                "E-MATCH-FIELDS",
                "union patterns cannot establish an active field",
                span,
            );
        }
        let declared = self.context.program.records[slot].fields.clone();
        if self.context.navigation.is_some() {
            for (name, pattern) in fields {
                if let Some(field) = declared.iter().find(|field| field.name == name.symbol) {
                    self.context.field_reference(
                        name.span,
                        field.span,
                        field.ty,
                        name.span == pattern.span,
                    );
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
            if let Some(source) = source
                && !self
                    .context
                    .field_visible(definition, field.visibility, self.module)
            {
                self.context
                    .error("E-NAME-PRIVATE", "pattern field is private", source.span);
            }
        }
        Some(self.typed_pattern_fields(selected, types, properties, depth, span))
    }
}
