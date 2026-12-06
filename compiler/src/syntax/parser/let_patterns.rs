use super::*;

enum Test {
    Boolean(ExprId),
    Pattern { pattern: Pattern, subject: ExprId },
}

#[derive(Clone, Copy)]
pub(super) enum ConditionalBlock {
    Statement,
    Value,
}

struct Branch {
    body: Block,
    tail: Option<ExprId>,
}

struct Arm {
    start: Span,
    test: Test,
    branch: Branch,
}

pub(super) struct Conditional {
    arms: Vec<Arm>,
    otherwise: Option<Branch>,
}

impl Conditional {
    pub(super) fn has_else(&self) -> bool {
        self.otherwise.is_some()
    }
}

impl Parser<'_> {
    pub(super) fn conditional_chain(&mut self, form: ConditionalBlock) -> Parsed<Conditional> {
        let mut arms = Vec::new();
        let otherwise = loop {
            let start = self.expect(T::Keyword(K::If))?.span;
            let test = if self.kw(K::Let) {
                let (pattern, subject) = self.let_subject()?;
                Test::Pattern { pattern, subject }
            } else {
                Test::Boolean(self.condition()?)
            };
            let branch = self.conditional_block(form)?;
            arms.push(Arm {
                start,
                test,
                branch,
            });
            if !self.eat_kw(K::Else) {
                break None;
            }
            if self.kw(K::If) {
                continue;
            }
            break Some(self.conditional_block(form)?);
        };
        Ok(Conditional { arms, otherwise })
    }

    fn conditional_block(&mut self, form: ConditionalBlock) -> Parsed<Branch> {
        let (body, tail) = match form {
            ConditionalBlock::Statement => (self.block()?, None),
            ConditionalBlock::Value => self.value_block_parts()?,
        };
        Ok(Branch { body, tail })
    }

    pub(super) fn if_expression(&mut self) -> Parsed<ExprId> {
        let chain = self.conditional_chain(ConditionalBlock::Value)?;
        if !chain.has_else() {
            self.error(
                "E-IF-ELSE",
                "a value-producing if expression requires an else branch",
            );
            return Err(());
        }
        Ok(self.conditional_value(chain))
    }

    pub(super) fn keeps_conditional_value(&self) -> bool {
        if self.declaration_after_braced_expression() {
            return false;
        }
        match self.current().kind {
            T::RightBrace
            | T::Semicolon
            | T::LeftParen
            | T::LeftBracket
            | T::Dot
            | T::Question
            | T::PipeGreater
            | T::Keyword(K::As) => true,
            T::ColonColon => self.peek(1) == T::Less,
            token => binary(token).is_some(),
        }
    }

    pub(super) fn conditional_value(&mut self, chain: Conditional) -> ExprId {
        let end = self.previous;
        let mut no = chain.otherwise.map(|branch| self.branch_value(branch));
        for Arm {
            start,
            test,
            branch,
        } in chain.arms.into_iter().rev()
        {
            let span = start.join(end);
            let yes = self.branch_value(branch);
            no = Some(match test {
                Test::Boolean(condition) => {
                    self.ast.add_expr(ExprKind::If { condition, yes, no }, span)
                }
                Test::Pattern { pattern, subject } => {
                    self.pattern_condition(subject, pattern, yes, no, span)
                }
            });
        }
        no.expect("an if expression has at least one arm")
    }

    pub(super) fn conditional_statement(&mut self, chain: Conditional) -> StmtId {
        let end = self.previous;
        let mut otherwise = chain.otherwise.map(|branch| {
            let body = self.discard_branch_value(branch);
            let span = body.span;
            self.ast.add_stmt(StmtKind::Block(body), span)
        });
        for Arm {
            start,
            test,
            branch,
        } in chain.arms.into_iter().rev()
        {
            let span = start.join(end);
            let body = self.discard_branch_value(branch);
            otherwise = Some(match test {
                Test::Boolean(condition) => self.ast.add_stmt(
                    StmtKind::If {
                        condition,
                        then_block: body,
                        otherwise,
                    },
                    span,
                ),
                Test::Pattern { pattern, subject } => {
                    let no = Block {
                        statements: otherwise.into_iter().collect(),
                        span,
                    };
                    self.let_match(subject, pattern, body, no, start)
                }
            });
        }
        otherwise.expect("an if statement has at least one arm")
    }

    fn branch_value(&mut self, Branch { body, tail }: Branch) -> ExprId {
        let span = body.span;
        self.ast
            .add_expr(ExprKind::Block { body, value: tail }, span)
    }

    fn discard_branch_value(&mut self, branch: Branch) -> Block {
        if branch.tail.is_none() {
            return branch.body;
        }
        let span = branch.body.span;
        let value = self.branch_value(branch);
        // Finish the arm's scope before dropping the value it produced.
        Block {
            statements: vec![self.ast.add_stmt(StmtKind::Expression(value), span)],
            span,
        }
    }

    fn let_subject(&mut self) -> Parsed<(Pattern, ExprId)> {
        self.expect(T::Keyword(K::Let))?;
        let pattern = if self.eat(T::LeftParen) {
            let first = self.pattern()?;
            if self.eat(T::Equal) {
                let subject = self.expression()?;
                self.expect(T::RightParen)?;
                return Ok((first, subject));
            }
            self.expect(T::RightParen)?;
            let first = self.pattern_range_end(first)?;
            self.pattern_alternatives(first)?
        } else {
            self.pattern()?
        };
        self.expect(T::Equal)?;
        let subject = self.expression_mode(Mode::BEFORE_BLOCK)?;
        Ok((pattern, subject))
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
        let value = self.pattern_condition(subject, pattern, yes, Some(no), span);
        self.ast.add_stmt(StmtKind::Expression(value), span)
    }

    fn pattern_condition(
        &mut self,
        subject: ExprId,
        pattern: Pattern,
        yes: ExprId,
        no: Option<ExprId>,
        span: Span,
    ) -> ExprId {
        let success = self.ast.expr(yes);
        let binding_span = match &success.kind {
            ExprKind::Block { body, .. } => body.span,
            _ => success.span,
        };
        let no = no.unwrap_or_else(|| {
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
        });
        let arms = vec![
            MatchArm {
                pattern,
                guard: None,
                value: yes,
                binding_span,
            },
            MatchArm {
                pattern: Pattern {
                    kind: PatternKind::Wildcard,
                    span,
                },
                guard: None,
                value: no,
                binding_span: span,
            },
        ];
        self.ast.add_expr(
            ExprKind::Match {
                value: subject,
                arms,
            },
            span,
        )
    }
}
