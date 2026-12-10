use super::*;

impl Body<'_, '_> {
    pub(super) fn integer_cast(
        &mut self,
        value: ast::ExprId,
        target: ast::TypeId,
        span: Span,
    ) -> ExprId {
        let value = self.expression(value, None);
        let target = self.resolve_type(target);
        let types = &self.context.program.types;
        if self.type_is_error(self.ty(value)) || self.type_is_error(target) {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        if !types.integer(self.ty(value)) || !types.integer(target) {
            let diagnostic = Diagnostic::error("E-CAST-TYPE", "as requires integer source and destination types", span)
                .primary_label("this conversion is not between integer types")
                .help("use as between integer types; references, pointers, bool and char require their own typed APIs");
            report(self.context.diagnostics, diagnostic);
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        self.add_expr(H::IntegerCast(value), target, span)
    }
    pub(super) fn if_expression(
        &mut self,
        condition: ast::ExprId,
        yes: ast::ExprId,
        no: Option<ast::ExprId>,
        expected: Option<TyId>,
        span: Span,
    ) -> ExprId {
        let subject = self.expression(condition, Some(TyId::BOOL));
        let temporary = self.pattern_temporary(TyId::BOOL, span);
        let before = self.states.clone();
        let yes = self.expression(yes, expected);
        let yes_diverges = self.expression_diverges(yes);
        let mut exits = Vec::new();
        if !yes_diverges {
            exits.push(self.states[..before.len()].to_vec());
        }
        self.restore(&before);
        let hint = if yes_diverges {
            expected
        } else {
            Some(self.ty(yes))
        };
        let (yes, no) = if let Some(no) = no {
            (yes, self.expression(no, hint))
        } else {
            (self.discard_value(yes, span), self.unit_value(span))
        };
        let no_diverges = self.expression_diverges(no);
        if !no_diverges {
            exits.push(self.states[..before.len()].to_vec());
        }
        self.merge_match_exits(&before, &exits);
        self.conditional_value(
            subject,
            temporary,
            [(yes, yes_diverges), (no, no_diverges)],
            span,
        )
    }

    pub(super) fn conditional_value(
        &mut self,
        subject: ExprId,
        temporary: LocalId,
        branches: [(ExprId, bool); 2],
        span: Span,
    ) -> ExprId {
        let [(yes, yes_diverges), (no, no_diverges)] = branches;
        let ty = if yes_diverges {
            self.ty(no)
        } else {
            self.ty(yes)
        };
        if yes_diverges {
            self.retag_diverging(yes, ty);
        }
        if no_diverges {
            self.retag_diverging(no, ty);
        }
        let arms = [(true, yes), (false, no)]
            .into_iter()
            .map(|(test, value)| hir::MatchArm {
                pattern: hir::Pattern {
                    kind: hir::PatternKind::Literal(hir::Constant::Bool(test)),
                    ty: TyId::BOOL,
                    span,
                },
                guard: None,
                value,
            })
            .collect();
        self.add_expr(
            H::Match {
                subject,
                temporary,
                arms,
            },
            ty,
            span,
        )
    }

    pub(super) fn unit_value(&mut self, span: Span) -> ExprId {
        self.add_expr(
            H::BlockValue {
                body: hir::Block {
                    statements: Vec::new(),
                    span,
                },
                value: None,
            },
            TyId::VOID,
            span,
        )
    }

    fn discard_value(&mut self, value: ExprId, span: Span) -> ExprId {
        let statement = StmtId(self.function.statements.len() as u32);
        self.function.statements.push(hir::Stmt {
            kind: S::Expression(value),
            span,
        });
        self.add_expr(
            H::BlockValue {
                body: hir::Block {
                    statements: vec![statement],
                    span,
                },
                value: None,
            },
            TyId::VOID,
            span,
        )
    }
}
