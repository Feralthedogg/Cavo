use super::SpanMap;
use crate::{hir, mir, source::Span};

impl SpanMap {
    pub(super) fn same_hir(&self, mut old: hir::Function, new: &hir::Function) -> bool {
        if self.project(old.body.span) != Some(new.body.span) {
            return false;
        }
        old.body.span = new.body.span;
        self.hir_contents(&mut old).is_some() && &old == new
    }

    pub(super) fn same_signature(&self, mut old: hir::Function, new: &hir::Function) -> bool {
        // The signature snapshot carries an empty block at the enclosing
        // body's range. Lowering reads only its parameters and clauses.
        old.body.span = new.body.span;
        self.hir_contents(&mut old).is_some() && &old == new
    }

    pub(super) fn mir_body(&self, mut body: mir::Body) -> Option<mir::Body> {
        for local in &mut body.locals {
            self.translate(&mut local.span)?;
        }
        for scope in &mut body.scopes {
            self.translate(&mut scope.span)?;
        }
        for block in &mut body.blocks {
            self.translate(&mut block.span)?;
            for statement in &mut block.statements {
                self.translate(&mut statement.span)?;
                if let mir::StatementKind::Contract(contract) = &mut statement.kind {
                    self.translate(&mut contract.atom.declaration)?;
                }
            }
        }
        Some(body)
    }

    fn hir_contents(&self, function: &mut hir::Function) -> Option<()> {
        for local in &mut function.locals {
            self.translate(&mut local.span)?;
        }
        for expr in &mut function.expressions {
            self.translate(&mut expr.span)?;
            match &mut expr.kind {
                hir::ExprKind::Match { arms, .. } => {
                    for arm in arms {
                        self.pattern(&mut arm.pattern)?;
                    }
                }
                hir::ExprKind::BlockValue { body, .. } => self.translate(&mut body.span)?,
                _ => {}
            }
        }
        for stmt in &mut function.statements {
            self.translate(&mut stmt.span)?;
            use hir::StmtKind as S;
            match &mut stmt.kind {
                S::TaskScope { body, .. }
                | S::Block(body)
                | S::Defer { body, .. }
                | S::If {
                    then_block: body, ..
                }
                | S::While { body, .. }
                | S::For { body, .. }
                | S::ForIn { body, .. } => self.translate(&mut body.span)?,
                _ => {}
            }
        }
        Some(())
    }

    fn pattern(&self, pattern: &mut hir::Pattern) -> Option<()> {
        self.translate(&mut pattern.span)?;
        use hir::PatternKind as P;
        if let P::Or(fields) | P::Record(fields) | P::Variant { fields, .. } = &mut pattern.kind {
            for field in fields {
                self.pattern(field)?;
            }
        }
        Some(())
    }

    fn translate(&self, span: &mut Span) -> Option<()> {
        *span = self.project(*span)?;
        Some(())
    }
}
