use super::*;

impl Body<'_, '_> {
    pub(super) fn reference_pattern(
        &mut self,
        name: ast::Name,
        mutable: bool,
        subject: Subject,
    ) -> PatternKind {
        let region = self.context.program.types.fresh_region();
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable,
            inner: subject.ty,
        });
        let local = self.bind(name, ty, false, Init::Initialized);
        PatternKind::Binding {
            local,
            mode: if mutable {
                BindingMode::Mutable
            } else {
                BindingMode::Shared
            },
        }
    }

    pub(super) fn negative_pattern(&mut self, span: Span, ty: TyId) -> hir::Constant {
        let text = self.context.sources.file(span.file).slice(span);
        literal::check(
            text,
            LiteralKind::Integer,
            Some(ty),
            true,
            span,
            &mut self.context.program.types,
            self.context.diagnostics,
        )
        .1
    }

    fn pattern_endpoint(&mut self, source: &ast::Pattern, ty: TyId) -> Option<hir::Constant> {
        let value = match &source.kind {
            ast::PatternKind::Literal(kind) => {
                let PatternKind::Literal(value) = self.pattern_literal(*kind, ty, source.span)
                else {
                    return None;
                };
                value
            }
            ast::PatternKind::Negative(span) => self.negative_pattern(*span, ty),
            ast::PatternKind::Path { path, fields: None } => {
                let Some(value) = self.qualified_pattern_constant(path, ty, source.span) else {
                    self.context.error(
                        "E-MATCH-RANGE",
                        "range endpoint does not name a qualified constant",
                        source.span,
                    );
                    return None;
                };
                value
            }
            _ => {
                self.context.error(
                    "E-MATCH-RANGE",
                    "range endpoints must be compile-time integer or character constants",
                    source.span,
                );
                return None;
            }
        };
        if matches!(
            value,
            hir::Constant::Integer { .. } | hir::Constant::Char(_)
        ) {
            Some(value)
        } else {
            self.context.error(
                "E-MATCH-RANGE",
                "range endpoints require integer or character values",
                source.span,
            );
            None
        }
    }

    pub(super) fn qualified_pattern_constant(
        &mut self,
        path: &[ast::Name],
        ty: TyId,
        span: Span,
    ) -> Option<hir::Constant> {
        if path.len() < 2 {
            return None;
        }
        let definition = self.context.resolve(self.module, path)?;
        if self.context.definition(definition).kind != hir::DefinitionKind::Global {
            return None;
        }
        match self.context.constant_value(definition) {
            Ok(value) => {
                if !self.context.program.types.compatible(value.ty, ty) {
                    self.mismatch(value.ty, ty, span);
                }
                let value = value.scalar();
                if !matches!(
                    value,
                    Some(
                        hir::Constant::Integer { .. }
                            | hir::Constant::Char(_)
                            | hir::Constant::Bool(_)
                    )
                ) {
                    self.context.error(
                        "E-MATCH-PATTERN",
                        "constant patterns require integer, character or boolean values",
                        span,
                    );
                }
                value
            }
            Err(error) => {
                self.context.report_constant(error);
                None
            }
        }
    }

    pub(super) fn range_pattern(
        &mut self,
        start: &ast::Pattern,
        end: &ast::Pattern,
        inclusive: bool,
        ty: TyId,
        span: Span,
    ) -> PatternKind {
        let Some(start) = self.pattern_endpoint(start, ty) else {
            return PatternKind::Wildcard;
        };
        let Some(end) = self.pattern_endpoint(end, ty) else {
            return PatternKind::Wildcard;
        };
        let order = constant_order(&start, &end);
        if order.is_none_or(|order| order.is_gt() || (!inclusive && order.is_eq())) {
            self.context.error(
                "E-MATCH-RANGE",
                "range must be ordered and contain at least one value",
                span,
            );
        }
        PatternKind::Range {
            start,
            end,
            inclusive,
        }
    }

    pub(super) fn or_pattern(
        &mut self,
        sources: &[ast::Pattern],
        subject: Subject,
        depth: usize,
        span: Span,
    ) -> PatternKind {
        let base = self.scopes.last().expect("match scope").clone();
        let mut canonical = None;
        let mut alternatives = Vec::new();
        for source in sources {
            *self.scopes.last_mut().expect("match scope") = base.clone();
            let mut pattern = self.pattern(source, subject, depth + 1);
            let bindings = pattern_bindings(&pattern, &self.function.locals);
            if let Some(expected) = &canonical {
                if !same_bindings(expected, &bindings, &self.context.program.types) {
                    self.context.error(
                        "E-MATCH-OR-BINDINGS",
                        "every OR alternative must bind the same names, types and modes",
                        span,
                    );
                }
                remap_bindings(
                    &mut pattern,
                    expected,
                    &self.function.locals,
                    self.context.navigation.as_deref_mut(),
                );
            } else {
                canonical = Some(bindings);
            }
            alternatives.push(pattern);
        }
        *self.scopes.last_mut().expect("match scope") = base;
        for (name, (local, _, _)) in canonical.unwrap_or_default() {
            self.scopes
                .last_mut()
                .expect("match scope")
                .insert(name, local);
        }
        PatternKind::Or(alternatives)
    }
}

type Bindings = HashMap<Symbol, (LocalId, TyId, BindingMode)>;

pub(super) fn binding_locals(
    pattern: &Pattern,
    locals: &[hir::Local],
    mode: BindingMode,
) -> HashSet<LocalId> {
    pattern_bindings(pattern, locals)
        .values()
        .filter_map(|(local, _, found)| (*found == mode).then_some(*local))
        .collect()
}

fn pattern_bindings(pattern: &Pattern, locals: &[hir::Local]) -> Bindings {
    let mut output = HashMap::new();
    let mut pending = vec![pattern];
    while let Some(pattern) = pending.pop() {
        match &pattern.kind {
            PatternKind::Binding { local, mode } => {
                let value = &locals[local.0 as usize];
                output.insert(value.name, (*local, value.ty, *mode));
            }
            PatternKind::Variant { fields, .. } | PatternKind::Record(fields) => {
                pending.extend(fields)
            }
            PatternKind::Or(alternatives) => pending.extend(alternatives.first()),
            _ => {}
        }
    }
    output
}

fn same_bindings(left: &Bindings, right: &Bindings, types: &crate::types::TypeContext) -> bool {
    left.len() == right.len()
        && left.iter().all(|(name, (_, ty, mode))| {
            right.get(name).is_some_and(|(_, other, other_mode)| {
                mode == other_mode && types.compatible(*ty, *other) && types.compatible(*other, *ty)
            })
        })
}

fn remap_bindings(
    pattern: &mut Pattern,
    canonical: &Bindings,
    locals: &[hir::Local],
    mut navigation: Option<&mut crate::sema::Navigation>,
) {
    let mut pending = vec![pattern];
    while let Some(pattern) = pending.pop() {
        match &mut pattern.kind {
            PatternKind::Binding { local, .. } => {
                let binding = &locals[local.0 as usize];
                if let Some((target, _, _)) = canonical.get(&binding.name) {
                    if let Some(navigation) = &mut navigation {
                        navigation.locals.insert(
                            binding.span,
                            crate::sema::LocalReference {
                                definition: locals[target.0 as usize].span,
                                ty: binding.ty,
                            },
                        );
                    }
                    *local = *target;
                }
            }
            PatternKind::Variant { fields, .. }
            | PatternKind::Record(fields)
            | PatternKind::Or(fields) => pending.extend(fields),
            _ => {}
        }
    }
}

fn constant_order(left: &hir::Constant, right: &hir::Constant) -> Option<std::cmp::Ordering> {
    use hir::Constant as C;
    match (left, right) {
        (C::Char(a), C::Char(b)) => Some(a.cmp(b)),
        (
            C::Integer {
                magnitude: a,
                negative: an,
            },
            C::Integer {
                magnitude: b,
                negative: bn,
            },
        ) => Some(match ((*an && *a != 0), (*bn && *b != 0)) {
            (true, true) => b.cmp(a),
            (false, false) => a.cmp(b),
            (true, false) => std::cmp::Ordering::Less,
            (false, true) => std::cmp::Ordering::Greater,
        }),
        _ => None,
    }
}
