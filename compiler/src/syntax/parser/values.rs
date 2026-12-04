use super::*;

impl Parser<'_> {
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
