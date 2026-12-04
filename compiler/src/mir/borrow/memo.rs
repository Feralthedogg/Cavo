//! Dependencies are the summaries actually read by the solver, including
//! reads reached through a function value or destructor.

use super::{
    FunctionReport, Program,
    hir::DefId,
    summary::{FunctionSummary, Summaries},
};
use crate::mir::editor::{Reuse, SpanMap};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Default)]
pub(in crate::mir) struct Cache {
    static_origin: bool,
    components: BTreeMap<DefId, Component>,
    bodies: BTreeMap<DefId, BodyReport>,
}

pub(super) type Reads = Vec<(DefId, Option<Arc<FunctionSummary>>)>;

#[derive(Clone)]
struct Component {
    members: Vec<DefId>,
    reads: Reads,
    summaries: Vec<Arc<FunctionSummary>>,
}

struct BodyReport {
    reads: Reads,
    result: FunctionReport,
}

pub(in crate::mir) struct Memo<'a> {
    previous: Option<(&'a Cache, &'a Reuse)>,
    pub next: Cache,
    pub inferred: usize,
    pub checked: usize,
    pub inference: std::time::Duration,
}

impl<'a> Memo<'a> {
    pub fn new(previous: Option<(&'a Cache, &'a Reuse)>) -> Self {
        Self {
            previous,
            next: Cache::default(),
            inferred: 0,
            checked: 0,
            inference: Default::default(),
        }
    }

    pub(super) fn set_static_origin(&mut self, static_origin: bool) {
        self.next.static_origin = static_origin;
        self.previous = self
            .previous
            .filter(|(previous, _)| previous.static_origin == static_origin);
    }

    pub(super) fn reuse_component(
        &mut self,
        indices: &[usize],
        members: &[DefId],
        summaries: &mut Summaries,
    ) -> bool {
        let Some((previous, reuse)) = self.previous else {
            return false;
        };
        let Some(component) = previous.components.get(&members[0]) else {
            return false;
        };
        if component.members != members
            || !indices.iter().all(|&i| reuse.same[i])
            || !same_reads(&component.reads, summaries)
        {
            return false;
        }
        for (&definition, value) in members.iter().zip(&component.summaries) {
            summaries.functions[definition.0 as usize] = Some(Arc::clone(value));
        }
        self.next.components.insert(members[0], component.clone());
        true
    }

    pub(super) fn save_component(&mut self, members: Vec<DefId>, summaries: &Summaries) {
        // All members start at bottom. Only facts read from outside the SCC
        // can affect its fixed point when the bodies and membership match.
        let reads = summaries
            .take_reads()
            .into_iter()
            .filter(|(definition, _)| !members.contains(definition))
            .collect();
        let values = members
            .iter()
            .map(|id| {
                Arc::clone(
                    summaries.functions[id.0 as usize]
                        .as_ref()
                        .expect("checked SCC body"),
                )
            })
            .collect();
        self.inferred += members.len();
        self.next.components.insert(
            members[0],
            Component {
                members,
                reads,
                summaries: values,
            },
        );
    }

    pub(super) fn body_report(
        &mut self,
        index: usize,
        mir: &Program,
        summaries: &Summaries,
    ) -> Option<FunctionReport> {
        let (previous, reuse) = self.previous?;
        let old = previous.bodies.get(&mir.functions[index].definition)?;
        if !reuse.same[index] || !same_reads(&old.reads, summaries) {
            return None;
        }
        let result = project_report(old.result.clone(), &reuse.spans)?;
        self.next.bodies.insert(
            result.definition,
            BodyReport {
                reads: old.reads.clone(),
                result: result.clone(),
            },
        );
        Some(result)
    }

    pub(super) fn save_body(&mut self, result: &FunctionReport, summaries: &Summaries) {
        self.checked += 1;
        self.next.bodies.insert(
            result.definition,
            BodyReport {
                result: result.clone(),
                reads: summaries.take_reads(),
            },
        );
    }
}

fn same_reads(reads: &Reads, current: &Summaries) -> bool {
    reads
        .iter()
        .all(|(id, old)| old == &current.functions[id.0 as usize])
}

fn project_report(mut report: FunctionReport, spans: &SpanMap) -> Option<FunctionReport> {
    for loan in &mut report.loans {
        loan.span = spans.project(loan.span)?;
    }
    for gap in &mut report.gaps {
        gap.span = spans.project(gap.span)?;
    }
    for finding in &mut report.findings {
        finding.span = spans.project(finding.span)?;
        if let Some(span) = &mut finding.later_use {
            *span = spans.project(*span)?;
        }
        if let Some(drop) = &mut finding.drop_use {
            drop.scope = spans.project(drop.scope)?;
        }
    }
    Some(report)
}
