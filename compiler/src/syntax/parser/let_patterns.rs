use super::*;

impl Parser<'_> {
    pub(super) fn if_let_value(&mut self, start: Span, position: IfPosition) -> Parsed<ExprId> {
        let (pattern, subject) = self.let_subject()?;
        let yes = self.value_block()?;
        let no = if self.eat_kw(K::Else) {
            if self.kw(K::If) {
                self.if_expression(position)?
            } else {
                self.value_block()?
            }
        } else {
            if position == IfPosition::Value {
                self.error(
                    "E-IF-ELSE",
                    "a value-producing if let expression requires an else branch",
                );
                return Err(());
            }
            let span = self.span_from(start);
            self.ast.add_expr(
                ExprKind::Block {
                    body: Block {
                        statements: Vec::new(),
                        span,
                    },
                    value: None,
                },
                span,
            )
        };
        let span = self.span_from(start);
        let matched = self.ast.add_expr(
            ExprKind::Match {
                value: subject,
                arms: vec![
                    MatchArm {
                        pattern,
                        guard: None,
                        value: yes,
                    },
                    MatchArm {
                        pattern: Pattern {
                            kind: PatternKind::Wildcard,
                            span,
                        },
                        guard: None,
                        value: no,
                    },
                ],
            },
            span,
        );
        // A block remains a structured conditional at statement/tail parsing
        // boundaries; the match owns the sole subject evaluation and cleanup.
        Ok(self.ast.add_expr(
            ExprKind::Block {
                body: Block {
                    statements: Vec::new(),
                    span,
                },
                value: Some(matched),
            },
            span,
        ))
    }

    fn let_subject(&mut self) -> Parsed<(Pattern, ExprId)> {
        self.expect(T::Keyword(K::Let))?;
        self.expect(T::LeftParen)?;
        let pattern = self.pattern()?;
        self.expect(T::Equal)?;
        let subject = self.expression()?;
        self.expect(T::RightParen)?;
        Ok((pattern, subject))
    }

    pub(super) fn if_let(&mut self, start: Span) -> Parsed<StmtId> {
        let (pattern, subject) = self.let_subject()?;
        let body = self.block()?;
        let otherwise = if self.eat_kw(K::Else) {
            let statement = if self.eat_kw(K::If) {
                self.if_chain(self.previous)?
            } else {
                self.statement()?
            };
            Block {
                statements: vec![statement],
                span: self.span_from(start),
            }
        } else {
            Block {
                statements: Vec::new(),
                span: self.span_from(start),
            }
        };
        Ok(self.let_match(subject, pattern, body, otherwise, start))
    }

    pub(super) fn while_let(&mut self, start: Span) -> Parsed<StmtId> {
        let (pattern, subject) = self.let_subject()?;
        let body = self.block()?;
        let span = self.span_from(start);
        let stop = self.ast.add_stmt(StmtKind::Break, span);
        let matched = self.let_match(
            subject,
            pattern,
            body,
            Block {
                statements: vec![stop],
                span,
            },
            start,
        );
        let condition = self
            .ast
            .add_expr(ExprKind::Literal(LiteralKind::Bool(true)), start);
        Ok(self.ast.add_stmt(
            StmtKind::While {
                condition,
                body: Block {
                    statements: vec![matched],
                    span,
                },
            },
            span,
        ))
    }

    fn let_match(
        &mut self,
        subject: ExprId,
        pattern: Pattern,
        yes: Block,
        no: Block,
        start: Span,
    ) -> StmtId {
        let span = self.span_from(start);
        let yes = self.ast.add_expr(
            ExprKind::Block {
                body: yes,
                value: None,
            },
            span,
        );
        let no = self.ast.add_expr(
            ExprKind::Block {
                body: no,
                value: None,
            },
            span,
        );
        let arms = vec![
            MatchArm {
                pattern,
                guard: None,
                value: yes,
            },
            MatchArm {
                pattern: Pattern {
                    kind: PatternKind::Wildcard,
                    span,
                },
                guard: None,
                value: no,
            },
        ];
        let value = self.ast.add_expr(
            ExprKind::Match {
                value: subject,
                arms,
            },
            span,
        );
        self.ast.add_stmt(StmtKind::Expression(value), span)
    }
}
