use super::*;

impl Body<'_, '_> {
    pub(super) fn start_editor_body(&mut self, body: Span, first_clause: Option<Span>) {
        let Some(navigation) = &self.context.navigation else {
            return;
        };
        // Derived bodies use the origin of their declaration as a source span.
        if self
            .context
            .sources
            .file(body.file)
            .text()
            .as_bytes()
            .get(body.start as usize)
            != Some(&b'{')
        {
            return;
        }
        let extent = first_clause.map_or(body, |clause| body.join(clause));
        self.editor_body = navigation.begin_body(extent);
    }

    pub(super) fn finish_editor_body(&mut self) {
        if let Some(body) = self.editor_body.take()
            && let Some(navigation) = &mut self.context.navigation
        {
            navigation.finish_body(body);
        }
    }

    pub(super) fn unchecked_closure_scope(&mut self, span: Span) {
        if self.editor_body.is_some()
            && let Some(navigation) = &mut self.context.navigation
            && let Some(body) = navigation.begin_body(span)
        {
            navigation.finish_body(body);
        }
    }

    pub(super) fn enter_name_scope(&mut self, extent: Span) {
        self.scopes.push(HashMap::new());
        if let Some(body) = &mut self.editor_body {
            body.scopes.push(extent);
        }
    }

    pub(super) fn leave_name_scope(&mut self) {
        self.scopes.pop();
        if let Some(body) = &mut self.editor_body {
            body.scopes.pop();
        }
    }

    pub(super) fn record_editor_binding(&mut self, local: LocalId, available: u32) {
        if let Some(body) = &mut self.editor_body {
            body.bind(&self.function.locals[local], available);
        }
    }

    pub(super) fn record_pattern_bindings(&mut self, available: u32) {
        if let Some(body) = &mut self.editor_body {
            // An OR pattern publishes only the reconciled bindings of its alternatives.
            for local in self.scopes.last().expect("arm scope").values() {
                body.bind(&self.function.locals[local], available);
            }
        }
    }

    pub(super) fn record_contextual_pattern(&mut self, pattern: &ast::Pattern, ty: TyId) {
        let context = &mut *self.context;
        let Some(navigation) = &mut context.navigation else {
            return;
        };
        let span = pattern.span;
        if !navigation.tracks_source(span.file)
            || !matches!(
                pattern.kind,
                ast::PatternKind::Path { .. }
                    | ast::PatternKind::Record {
                        contextual: true,
                        ..
                    }
                    | ast::PatternKind::Wildcard
            )
        {
            return;
        }
        let text = context.sources.file(span.file).slice(span);
        if text.starts_with('.')
            && let Ty::Named { definition, .. } = context.program.types.get(ty)
            && context.program.definitions[*definition].kind == hir::DefinitionKind::Enum
        {
            let dot = Span::new(span.file, span.start, span.start + 1);
            navigation.contextual_patterns.insert(dot, *definition);
        }
    }
}
