use super::*;

#[derive(Clone, Copy)]
pub(super) enum ParenthesisSite {
    MatchSubject,
    MatchGuard,
    Requires,
    Ensures,
    Assume,
}

impl ParenthesisSite {
    fn description(self) -> (&'static str, &'static str) {
        match self {
            Self::MatchSubject => ("match subject", "write `match (value) { ... }`"),
            Self::MatchGuard => ("match guard", "write `PATTERN if (condition) => value`"),
            Self::Requires => ("requires clause", "write `requires (predicate)`"),
            Self::Ensures => ("ensures clause", "write `ensures (predicate)`"),
            Self::Assume => (
                "assume predicate",
                "write `assume (predicate) because \"reason\";`",
            ),
        }
    }
}

impl Parser<'_> {
    pub(super) fn required_parentheses(&mut self, site: ParenthesisSite) -> Parsed<ExprId> {
        if self.at(T::LeftParen) {
            return self.condition();
        }
        let diagnostic = self.diagnostics.len();
        let (name, help) = site.description();
        report(
            self.diagnostics,
            Diagnostic::error(
                "E-PARSE-PARENS",
                format!("{name} requires parentheses"),
                self.current().span,
            )
            .primary_label("wrap this expression in `(` and `)`")
            .note("S1 syntax requires parentheses in this position")
            .help(help),
        );

        // Recover the expression inside its own construct. In particular, a
        // guard must leave `=>` for the arm parser, and a subject/clause must
        // leave the following body brace rather than consume it as a record.
        let recovered = self.expression_mode(Mode {
            record: false,
            ..Mode::NORMAL
        })?;
        let span = self.ast.expr(recovered).span;
        if let Some(diagnostic) = self.diagnostics.get_mut(diagnostic) {
            diagnostic.primary = span;
        }
        // Recovery is not acceptance: retain an invalid node as well as the
        // diagnostic, even if a caller later inspects this incomplete AST.
        Ok(self.ast.add_expr(ExprKind::Error, span))
    }
}
