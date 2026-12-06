use super::*;

impl Parser<'_> {
    pub(super) fn path_expression(&mut self, start: Span, mode: Mode) -> Parsed<ExprId> {
        if mode.record && self.starts_loop() && !self.starts_record_fields() {
            return self.reject_loop_value(start);
        }
        let path = self.path()?;
        if self.at(T::ColonColon) && self.peek(1) != T::Less {
            self.bump();
            return Ok(self.missing_path_member(start));
        }
        if mode.record && self.at(T::LeftBrace) {
            return self.record_initializer(RecordTarget::Path(path), start, mode);
        }
        Ok(self
            .ast
            .add_expr(ExprKind::Path(path), self.span_from(start)))
    }

    fn starts_record_fields(&self) -> bool {
        // `loop` is contextual. Empty records and shorthand fields can still
        // occur in initializers of a type named `loop`.
        self.peek(2) == T::RightBrace
            || (matches!(self.peek(2), T::Ident(_))
                && matches!(self.peek(3), T::Colon | T::Comma | T::RightBrace))
    }

    fn reject_loop_value(&mut self, start: Span) -> Parsed<ExprId> {
        report(
            self.diagnostics,
            Diagnostic::error(
                "E-LOOP-VALUE",
                "`loop` is a statement and cannot produce a value",
                start,
            )
            .help("assign the result inside the loop, then leave it with `break;`"),
        );
        // Skip the whole body, including a possible `break value;`. The
        // enclosing expression owns the delimiter after the closing brace.
        let end = self
            .skip_delimited(1, T::LeftBrace, T::RightBrace)
            .ok_or(())?;
        for _ in 0..end {
            self.bump();
        }
        Ok(self.ast.add_expr(ExprKind::Error, self.span_from(start)))
    }

    pub(super) fn type_member(
        &mut self,
        owner: ExprId,
        arguments: Vec<GenericArg>,
        start: Span,
    ) -> Parsed<ExprId> {
        let owner = self.instantiated_owner(owner, arguments, start)?;
        if !matches!(self.current().kind, T::Ident(_)) {
            return Ok(self.missing_path_member(start));
        }
        let name = self.name()?;
        Ok(self
            .ast
            .add_expr(ExprKind::TypeMember { owner, name }, self.span_from(start)))
    }

    fn missing_path_member(&mut self, start: Span) -> ExprId {
        let span = self.span_from(start);
        // Leave the delimiter for the enclosing statement or expression.
        report(
            self.diagnostics,
            Diagnostic::error(
                "E-PARSE-001",
                "expected an identifier after `::`",
                Span::new(span.file, span.end, span.end),
            ),
        );
        self.ast.add_expr(ExprKind::Error, span)
    }

    pub(super) fn instantiated_owner(
        &mut self,
        owner: ExprId,
        arguments: Vec<GenericArg>,
        start: Span,
    ) -> Parsed<TypeId> {
        let ExprKind::Path(path) = &self.ast.expr(owner).kind else {
            self.error(
                "E-PARSE-TYPE-PATH",
                "generic owner arguments require a nominal type path",
            );
            return Err(());
        };
        let path = path.clone();
        Ok(self
            .ast
            .add_type(TypeKind::Path { path, arguments }, self.span_from(start)))
    }

    pub(super) fn group_or_unit(&mut self) -> Parsed<ExprId> {
        let start = self.expect(T::LeftParen)?.span;
        if self.eat(T::RightParen) {
            let span = self.span_from(start);
            // The empty block is the existing unit value representation. This
            // introduces no tuple, extra owner or lifetime extension.
            return Ok(self.ast.add_expr(
                ExprKind::Block {
                    body: Block {
                        statements: Vec::new(),
                        span,
                    },
                    value: None,
                },
                span,
            ));
        }
        let inner = self.expression()?;
        self.expect(T::RightParen)?;
        Ok(self
            .ast
            .add_expr(ExprKind::Group(inner), self.span_from(start)))
    }

    pub(super) fn record_initializer(
        &mut self,
        target: RecordTarget,
        start: Span,
        mode: Mode,
    ) -> Parsed<ExprId> {
        self.expect(T::LeftBrace)?;
        let mut fields = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            let name = self.name()?;
            let value = if self.eat(T::Colon) {
                self.expression_mode(mode)?
            } else {
                self.ast.add_expr(ExprKind::Path(vec![name]), name.span)
            };
            fields.push((name, value));
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBrace)?;
        Ok(self
            .ast
            .add_expr(ExprKind::Record { target, fields }, self.span_from(start)))
    }
}
