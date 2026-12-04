use super::*;

impl Parser<'_> {
    pub(super) fn closure_expression(&mut self, start: Span) -> Parsed<ExprId> {
        let captures = self.closure_captures()?;
        let (parameters, variadic) = self.parameters(ParameterScope::Function)?;
        if variadic {
            self.error("E-PARSE-001", "closures cannot be variadic");
            return Err(());
        }
        let result = self.closure_result()?;
        let attributes = self.attributes()?;
        let (mut body, tail) = self.value_block_parts()?;
        if let Some(value) = tail {
            let span = self.ast.expr(value).span;
            body.statements
                .push(self.ast.add_stmt(StmtKind::Return(Some(value)), span));
        }
        Ok(self.ast.add_expr(
            ExprKind::Closure {
                captures,
                parameters,
                result,
                attributes,
                body,
            },
            self.span_from(start),
        ))
    }

    fn closure_captures(&mut self) -> Parsed<Vec<Capture>> {
        let mut captures = Vec::new();
        while !self.at(T::RightBracket) && !self.at(T::Eof) {
            let mode = if self.eat_kw(K::Move) {
                CaptureMode::Move
            } else {
                self.expect(T::Amp)?;
                if self.eat_kw(K::Mut) {
                    CaptureMode::Mutable
                } else {
                    CaptureMode::Shared
                }
            };
            captures.push(Capture {
                name: self.name()?,
                mode,
            });
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBracket)?;
        Ok(captures)
    }

    fn closure_result(&mut self) -> Parsed<TypeId> {
        if self.eat(T::Arrow) {
            return self.ty();
        }
        let span = Span::new(self.file, self.previous.end, self.previous.end);
        report(
            self.diagnostics,
            Diagnostic::error(
                "E-PARSE-CLOSURE-RETURN",
                "closure declarations require an explicit return type",
                span,
            )
            .primary_label("specify the return type before the closure body")
            .help("write `-> Type`, or `-> void` for a closure that returns no value"),
        );
        // Keep the body in its closure scope for recovery, but never infer a
        // missing source annotation or approve this incomplete declaration.
        Ok(self.ast.add_type(TypeKind::Error, span))
    }
}
