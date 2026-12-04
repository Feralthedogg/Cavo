use super::*;
use crate::syntax::format::{Kind, Spec};

impl Parser<'_> {
    pub(super) fn format_expression(&mut self, mode: Mode) -> Parsed<ExprId> {
        let start = self.expect(T::FormatStart)?.span;
        let mut values = Vec::new();
        while !self.at(T::FormatEnd) && !self.at(T::Eof) {
            values.push(self.format_part(mode)?);
        }
        let end = self.expect(T::FormatEnd)?.span;
        if values.is_empty() {
            let empty = Span::new(self.file, end.start, end.start);
            let value = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::FormatText), empty);
            values.push((value, Spec::default(), empty));
        }
        let span = start.join(end);
        let value = if values.iter().any(|(_, spec, _)| spec.kind == Kind::Debug) {
            self.debug_format(values, span)?
        } else {
            self.primitive_format(values, span)?
        };
        Ok(self.ast.add_expr(ExprKind::Format(value), span))
    }

    fn primitive_format(
        &mut self,
        values: Vec<(ExprId, Spec, Span)>,
        span: Span,
    ) -> Parsed<ExprId> {
        let mut parts = Vec::with_capacity(values.len());
        let mut styles = Vec::with_capacity(values.len());
        for (value, spec, spec_span) in values {
            let value_span = self.ast.expr(value).span;
            parts.push(
                self.ast
                    .add_expr(ExprKind::FormatPiece { value, spec }, value_span),
            );
            styles.push(self.ast.add_expr(ExprKind::FormatSpec(spec), spec_span));
        }
        let array = self.ast.add_expr(ExprKind::Array(parts), span);
        let styles = self.ast.add_expr(ExprKind::Array(styles), span);
        self.format_call("styled_arguments", vec![array, styles], span)
    }

    fn debug_format(&mut self, values: Vec<(ExprId, Spec, Span)>, span: Span) -> Parsed<ExprId> {
        if values.len() > 32 {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-FORMAT-LIMIT",
                    "Debug format plans support at most 32 text and interpolation segments",
                    span,
                ),
            );
            return Err(());
        }
        let mut tail = self.format_record("FormatEnd", Vec::new(), span)?;
        for (value, spec, spec_span) in values.into_iter().rev() {
            let value_span = self.ast.expr(value).span;
            let head = if spec.kind == Kind::Debug {
                // Borrow even non-Copy places; normal temporary/lifetime rules
                // decide whether the resulting deferred plan can escape.
                let reference = self.ast.add_expr(
                    ExprKind::Unary {
                        op: UnaryOp::Borrow,
                        operand: value,
                    },
                    value_span,
                );
                self.format_record("DebugPart", vec![("value", reference)], value_span)?
            } else {
                let piece = self
                    .ast
                    .add_expr(ExprKind::FormatPiece { value, spec }, value_span);
                let style = self.ast.add_expr(ExprKind::FormatSpec(spec), spec_span);
                self.format_record(
                    "DisplayPart",
                    vec![("piece", piece), ("style", style)],
                    value_span,
                )?
            };
            tail = self.format_record("FormatCons", vec![("head", head), ("tail", tail)], span)?;
        }
        self.format_record("DebugArguments", vec![("plan", tail)], span)
    }

    fn format_part(&mut self, mode: Mode) -> Parsed<(ExprId, Spec, Span)> {
        if self.at(T::FormatText) {
            let token = self.bump();
            let value = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::FormatText), token.span);
            return Ok((value, Spec::default(), token.span));
        }
        self.expect(T::FormatOpen)?;
        if self.at(T::FormatClose) {
            self.error("E-FORMAT-EXPR", "an interpolation requires an expression");
            return Err(());
        }
        let value = self.expression_mode(mode)?;
        let (spec, span) = if let T::FormatSpec(spec) = self.current().kind {
            let token = self.bump();
            (spec, token.span)
        } else {
            (Spec::default(), self.ast.expr(value).span)
        };
        self.expect(T::FormatClose)?;
        Ok((value, spec, span))
    }

    fn format_call(
        &mut self,
        function: &str,
        arguments: Vec<ExprId>,
        span: Span,
    ) -> Parsed<ExprId> {
        let path = self.format_path(function, span)?;
        let callee = self.ast.add_expr(ExprKind::Path(path), span);
        Ok(self.ast.add_expr(
            ExprKind::Call {
                callee,
                type_arguments: Vec::new(),
                arguments,
            },
            span,
        ))
    }

    fn format_record(
        &mut self,
        record: &str,
        fields: Vec<(&str, ExprId)>,
        span: Span,
    ) -> Parsed<ExprId> {
        let path = self.format_path(record, span)?;
        let mut values = Vec::with_capacity(fields.len());
        for (name, value) in fields {
            let Some(symbol) = self.symbols.lookup(name) else {
                self.error("E-FORMAT-SYMBOL", "format plan field symbols are missing");
                return Err(());
            };
            values.push((Name { symbol, span }, value));
        }
        Ok(self.ast.add_expr(
            ExprKind::Record {
                target: RecordTarget::Path(path),
                fields: values,
            },
            span,
        ))
    }

    fn format_path(&mut self, function: &str, span: Span) -> Parsed<Vec<Name>> {
        let mut path = Vec::new();
        for name in ["std", "fmt", function] {
            let Some(symbol) = self.symbols.lookup(name) else {
                self.error(
                    "E-FORMAT-SYMBOL",
                    "format string symbols are missing from the token stream",
                );
                return Err(());
            };
            path.push(Name { symbol, span });
        }
        Ok(path)
    }
}
