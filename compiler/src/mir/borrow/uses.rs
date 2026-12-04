//! Optional diagnostic witnesses from the same provenance used by the checker.
//! Limits omit an explanation, never an obligation or a rejection.

use super::*;
use std::collections::HashMap;

const USE_LIMIT: usize = 65_536;

enum Witness {
    Use(Span),
    Drop(DropUse),
}

pub(super) struct UseSites {
    points: HashMap<Point, Loans>,
    drops: HashMap<Point, DropKind>,
    remaining: usize,
}

impl Default for UseSites {
    fn default() -> Self {
        Self {
            points: HashMap::new(),
            drops: HashMap::new(),
            remaining: USE_LIMIT,
        }
    }
}

impl UseSites {
    pub fn record(&mut self, point: Point, loans: impl Iterator<Item = LoanId>) {
        for loan in loans {
            if self.remaining == 0 {
                break;
            }
            if self.points.entry(point).or_default().insert(loan) {
                self.remaining -= 1;
            }
        }
    }

    pub fn dropped(&mut self, point: Point, kind: DropKind, loans: impl Iterator<Item = LoanId>) {
        if self.remaining == 0 {
            return;
        }
        if let std::collections::hash_map::Entry::Vacant(entry) = self.drops.entry(point) {
            entry.insert(kind);
            self.remaining -= 1;
        }
        self.record(point, loans);
    }

    pub fn annotate(&self, context: &Context<'_>, findings: &mut [Finding]) {
        if !findings.iter().any(|finding| {
            matches!(
                finding.kind,
                FindingKind::Conflict | FindingKind::DanglingReference
            )
        }) {
            return;
        }
        let source_loans: Loans = context
            .sites
            .inputs
            .iter()
            .chain(context.sites.borrows.iter().flatten().flatten())
            .copied()
            .collect();
        let mut budget = WORK_LIMIT;
        for finding in findings {
            if matches!(
                finding.kind,
                FindingKind::Conflict | FindingKind::DanglingReference
            ) && let Some(loan) = finding.loan
                && source_loans.contains(&loan)
            {
                match self.witness(context, finding, loan, &mut budget) {
                    Some(Witness::Use(span)) => finding.later_use = Some(span),
                    Some(Witness::Drop(drop)) => finding.drop_use = Some(drop),
                    None => {}
                }
            }
        }
    }

    fn witness(
        &self,
        context: &Context<'_>,
        finding: &Finding,
        loan: LoanId,
        budget: &mut usize,
    ) -> Option<Witness> {
        let mut queue = VecDeque::new();
        let mut seen = HashSet::new();
        let mut cleanup = None;
        enqueue_after(
            context.body,
            Point {
                block: finding.block,
                statement: finding.statement,
                span: finding.span,
            },
            &mut queue,
        );
        while let Some(point) = queue.pop_front() {
            let Some(remaining) = budget.checked_sub(1) else {
                break;
            };
            *budget = remaining;
            if !seen.insert(point) || context.sites.borrow_at(point) == Some(loan) {
                // A loop can execute one source borrow again. Its new loan
                // generation cannot explain retention of the earlier one.
                continue;
            }
            match self.witness_at(context, point, finding, loan, budget) {
                Some(Witness::Use(span)) => return Some(Witness::Use(span)),
                Some(Witness::Drop(drop)) => {
                    cleanup.get_or_insert(drop);
                }
                None => {}
            }
            enqueue_after(context.body, point, &mut queue);
        }
        cleanup.map(Witness::Drop)
    }

    fn witness_at(
        &self,
        context: &Context<'_>,
        point: Point,
        finding: &Finding,
        loan: LoanId,
        budget: &mut usize,
    ) -> Option<Witness> {
        if !self
            .points
            .get(&point)
            .is_some_and(|loans| loans.contains(&loan))
        {
            return None;
        }
        if point.statement.is_none()
            && matches!(
                context.body.block(point.block).terminator,
                Terminator::Drop { .. }
            )
        {
            let kind = *self.drops.get(&point)?;
            let scope = cleanup_scope(context.body, point, finding.span, budget)?;
            return Some(Witness::Drop(DropUse { scope, kind }));
        }
        separate_source(point.span, finding.span).then_some(Witness::Use(point.span))
    }
}

fn cleanup_scope(body: &Body, point: Point, conflict: Span, budget: &mut usize) -> Option<Span> {
    let block = body.block(point.block);
    if block.cleanup != Some(ExitKind::Normal) {
        return None;
    }
    let Terminator::Drop { place, .. } = &block.terminator else {
        return None;
    };
    if !place.projection.is_empty() {
        return None;
    }
    let mut owner = body.local(place.local).scope;
    loop {
        *budget = budget.checked_sub(1)?;
        let scope = &body.scopes[owner.0 as usize];
        if scope.span.file == conflict.file
            && scope.span.start <= conflict.start
            && scope.span.end > conflict.end
        {
            return Some(scope.span);
        }
        owner = scope.parent?;
    }
}

fn separate_source(use_span: Span, conflict: Span) -> bool {
    // Cleanup can execute later while carrying an earlier declaration's span.
    // Do not describe that anchor as a later source use.
    use_span.file == conflict.file
        && use_span.start < use_span.end
        && use_span.start >= conflict.end
}

fn enqueue_after(body: &Body, point: Point, queue: &mut VecDeque<Point>) {
    let block = body.block(point.block);
    if let Some(index) = point.statement {
        let next = index as usize + 1;
        queue.push_back(match block.statements.get(next) {
            Some(statement) => Point::statement(point.block, next, statement),
            None => Point {
                block: point.block,
                statement: None,
                span: block.span,
            },
        });
    } else {
        for successor in successors(&block.terminator) {
            let block = body.block(successor);
            queue.push_back(match block.statements.first() {
                Some(statement) => Point::statement(successor, 0, statement),
                None => Point {
                    block: successor,
                    statement: None,
                    span: block.span,
                },
            });
        }
    }
}
