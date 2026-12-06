use super::*;

impl Parser<'_> {
    pub(super) fn pipeline(&mut self, mut input: ExprId, mode: Mode) -> Parsed<ExprId> {
        if matches!(self.ast.expr(input).kind, ExprKind::Binary { .. }) {
            self.error(
                "E-PARSE-PIPE",
                "parenthesize a binary expression used as pipeline input",
            );
            return Err(());
        }
        while self.eat(T::PipeGreater) {
            let start = self.ast.expr(input).span;
            let (callee, type_arguments) = self.pipeline_callee()?;
            let mut arguments = self.arguments(callee, start, true)?;
            arguments.insert(0, input);
            input = self.ast.add_expr(
                ExprKind::Call {
                    callee,
                    type_arguments,
                    arguments,
                },
                self.span_from(start),
            );
            if !mode.stop_try && self.eat(T::Question) {
                input = self.ast.add_expr(
                    ExprKind::Try {
                        value: input,
                        question: Some(self.previous),
                    },
                    self.span_from(start),
                );
            }
        }
        Ok(input)
    }

    fn pipeline_callee(&mut self) -> Parsed<(ExprId, Vec<GenericArg>)> {
        let start = self.current().span;
        if !matches!(self.current().kind, T::Ident(_)) {
            self.error("E-PARSE-PIPE", "a pipeline stage requires a function path");
            return Err(());
        }
        let path = self.path()?;
        let mut callee = self
            .ast
            .add_expr(ExprKind::Path(path), self.span_from(start));
        let mut arguments = Vec::new();
        if self.at(T::ColonColon) && self.peek(1) == T::Less {
            self.bump();
            arguments = self.type_arguments()?;
            if self.eat(T::ColonColon) {
                callee = self.type_member(callee, arguments, start)?;
                arguments = Vec::new();
                if self.at(T::ColonColon) && self.peek(1) == T::Less {
                    self.bump();
                    arguments = self.type_arguments()?;
                }
            }
        }
        if !self.at(T::LeftParen) {
            self.error("E-PARSE-PIPE", "a pipeline stage requires a function call");
            return Err(());
        }
        Ok((callee, arguments))
    }
}
