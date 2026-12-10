use super::SpanMap;
use crate::{
    hir, mir,
    source::{FileId, Span},
};

pub(super) fn hir_span_file(function: &mut hir::Function) -> Option<FileId> {
    let file = function.body.span.file;
    visit_hir_contents(function, |span| (span.file == file).then_some(()))?;
    Some(file)
}

/// Record a file only when every MIR location belongs to it. Projection
/// changes offsets without changing file IDs, so the proof survives reuse.
pub(super) fn mir_span_file(body: &mut mir::Body) -> Option<FileId> {
    let file = body.blocks.get(body.entry.0 as usize)?.span.file;
    visit_mir_spans(body, |span| (span.file == file).then_some(()))?;
    Some(file)
}

fn visit_mir_spans(
    body: &mut mir::Body,
    mut visit: impl FnMut(&mut Span) -> Option<()>,
) -> Option<()> {
    for local in &mut body.locals {
        visit(&mut local.span)?;
    }
    for scope in &mut body.scopes {
        visit(&mut scope.span)?;
    }
    for block in &mut body.blocks {
        visit(&mut block.span)?;
        for statement in &mut block.statements {
            visit(&mut statement.span)?;
            if let mir::StatementKind::Contract(contract) = &mut statement.kind {
                visit(&mut contract.atom.declaration)?;
            }
        }
    }
    Some(())
}

impl SpanMap {
    pub(super) fn same_hir(
        &self,
        mut old: hir::Function,
        new: &hir::Function,
        span_file: Option<FileId>,
    ) -> bool {
        if self.keeps_locations(span_file) {
            return &old == new;
        }
        if self.project(old.body.span) != Some(new.body.span) {
            return false;
        }
        old.body.span = new.body.span;
        visit_hir_contents(&mut old, |span| self.translate(span)).is_some() && &old == new
    }

    pub(super) fn same_signature(&self, mut old: hir::Function, new: &hir::Function) -> bool {
        // The signature snapshot carries an empty block at the enclosing
        // body's range. Lowering reads only its parameters and clauses.
        old.body.span = new.body.span;
        visit_hir_contents(&mut old, |span| self.translate(span)).is_some() && &old == new
    }

    pub(super) fn project_mir(
        &self,
        body: &mut mir::Body,
        span_file: Option<FileId>,
    ) -> Option<()> {
        if self.keeps_locations(span_file) {
            return Some(());
        }
        visit_mir_spans(body, |span| self.translate(span))
    }

    fn translate(&self, span: &mut Span) -> Option<()> {
        *span = self.project(*span)?;
        Some(())
    }
}

fn visit_hir_contents(
    function: &mut hir::Function,
    mut visit: impl FnMut(&mut Span) -> Option<()>,
) -> Option<()> {
    for local in &mut function.locals {
        visit(&mut local.span)?;
    }
    for expr in &mut function.expressions {
        visit(&mut expr.span)?;
        match &mut expr.kind {
            hir::ExprKind::Match { arms, .. } => {
                for arm in arms {
                    visit_pattern(&mut arm.pattern, &mut visit)?;
                }
            }
            hir::ExprKind::BlockValue { body, .. } => visit(&mut body.span)?,
            _ => {}
        }
    }
    for stmt in &mut function.statements {
        visit(&mut stmt.span)?;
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
            | S::ForIn { body, .. } => visit(&mut body.span)?,
            _ => {}
        }
    }
    Some(())
}

fn visit_pattern(
    pattern: &mut hir::Pattern,
    visit: &mut impl FnMut(&mut Span) -> Option<()>,
) -> Option<()> {
    visit(&mut pattern.span)?;
    use hir::PatternKind as P;
    if let P::Or(fields) | P::Record(fields) | P::Variant { fields, .. } = &mut pattern.kind {
        for field in fields {
            visit_pattern(field, visit)?;
        }
    }
    Some(())
}
