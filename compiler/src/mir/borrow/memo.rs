//! Dependencies are the summaries actually read by the solver, including
//! reads reached through a function value or destructor.

use super::{
    FunctionReport, Program,
    hir::DefId,
    live::LivenessHandoff,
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

#[derive(Default)]
pub(in crate::mir) struct Memo<'a> {
    previous: Option<(&'a Cache, &'a Reuse)>,
    provisional: BTreeMap<DefId, BodyReport>,
    pub next: Option<Cache>,
    pub(super) liveness: Option<LivenessHandoff<'a>>,
    pub inferred: usize,
    pub checked: usize,
    pub shared: usize,
    pub inference: std::time::Duration,
}

impl<'a> Memo<'a> {
    pub fn new(previous: Option<(&'a Cache, &'a Reuse)>) -> Self {
        Self {
            previous,
            next: Some(Cache::default()),
            ..Self::default()
        }
    }

    pub(super) fn set_static_origin(&mut self, static_origin: bool) {
        let Some(next) = &mut self.next else { return };
        next.static_origin = static_origin;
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
        let Some(next) = &mut self.next else {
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
        next.components.insert(members[0], component.clone());
        true
    }

    pub(super) fn save_component(
        &mut self,
        members: Vec<DefId>,
        summaries: &Summaries,
        mut reads: Reads,
        provisional: Option<FunctionReport>,
    ) {
        if let Some(result) = provisional {
            let snapshot = if self.next.is_some() {
                reads.clone()
            } else {
                std::mem::take(&mut reads)
            };
            self.save_provisional(result, snapshot);
        }
        let Some(next) = &mut self.next else { return };
        // All members start at bottom. Only facts read from outside the SCC
        // can affect its fixed point when the bodies and membership match.
        reads.retain(|(definition, _)| !members.contains(definition));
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
        next.components.insert(
            members[0],
            Component {
                members,
                reads,
                summaries: values,
            },
        );
    }

    pub(super) fn save_provisional(&mut self, result: FunctionReport, reads: Reads) {
        self.provisional
            .insert(result.definition, BodyReport { result, reads });
    }

    fn promote(&mut self, definition: DefId, summaries: &Summaries) -> Option<FunctionReport> {
        let mut saved = self.provisional.remove(&definition)?;
        // The fixed point may have hit its own budget after drafting a report.
        if summaries.functions[definition.0 as usize]
            .as_deref()
            .is_some_and(|summary| summary.coverage_gap().is_some())
            || !same_reads(&saved.reads, summaries)
        {
            return None;
        }
        self.checked += 1;
        self.shared += 1;
        let Some(next) = &mut self.next else {
            return Some(saved.result);
        };
        // A report also depends on whether its own inference hit a limit.
        // Only add the final self-summary after checking the initial reads.
        if !saved.reads.iter().any(|(id, _)| *id == definition) {
            saved.reads.push((
                definition,
                summaries.functions[definition.0 as usize].clone(),
            ));
        }
        let result = saved.result.clone();
        next.bodies.insert(definition, saved);
        Some(result)
    }

    pub(super) fn body_report(
        &mut self,
        index: usize,
        mir: &Program,
        summaries: &Summaries,
    ) -> Option<FunctionReport> {
        let definition = mir.functions[index].definition;
        if let Some(current) = self.promote(definition, summaries) {
            return Some(current);
        }
        let (previous, reuse) = self.previous?;
        let next = self.next.as_mut()?;
        let old = previous.bodies.get(&definition)?;
        if !reuse.same[index] || !same_reads(&old.reads, summaries) {
            return None;
        }
        let result = project_report(old.result.clone(), &reuse.spans)?;
        next.bodies.insert(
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
        let Some(next) = &mut self.next else {
            summaries.clear_reads();
            return;
        };
        next.bodies.insert(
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Compilation, hir::properties::Structural, mir};

    fn typed(source: &str) -> (crate::hir::Program, Program) {
        let mut compilation = Compilation::default();
        let file = compilation
            .sources
            .add("borrow-report.cavo", source.into())
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation.check_types().unwrap();
        let program = mir::lower(&mut hir).unwrap();
        program.validate(&mut hir).unwrap();
        (hir, program)
    }

    #[test]
    fn shared_borrow_report_requires_the_final_callee_summary() {
        let (mut hir, program) = typed("i32 leaf() { return 7; } i32 caller() { return leaf(); }");
        let properties = Structural::compute(&mut hir);
        let mut memo = Memo::new(None);
        let mut summaries =
            super::super::summary::infer(&program, &hir, &properties, &[], Some(&mut memo), None);
        let leaf = program.functions[0].definition;
        let caller = program.functions[1].definition;
        assert!(
            memo.provisional[&caller]
                .reads
                .iter()
                .any(|(id, _)| *id == leaf)
        );
        let late = summaries.functions[leaf.0 as usize].as_mut().unwrap();
        Arc::make_mut(late).complete = false;

        assert!(memo.promote(caller, &summaries).is_none());
        assert!(memo.promote(leaf, &summaries).is_some());
    }

    #[test]
    fn recursive_reports_require_unchanged_reads_and_complete_coverage() {
        let (mut hir, program) = typed(
            "
            i32 first(bool stop) {
                if (stop) { return 1; }
                return second(true);
            }
            i32 second(bool stop) {
                if (stop) { return 2; }
                return first(true);
            }
        ",
        );
        let properties = Structural::compute(&mut hir);
        let mut memo = Memo::default();
        let mut summaries =
            super::super::summary::infer(&program, &hir, &properties, &[], Some(&mut memo), None);
        let first = program.functions[0].definition;
        let second = program.functions[1].definition;
        assert!(same_reads(&memo.provisional[&first].reads, &summaries));
        assert!(same_reads(&memo.provisional[&second].reads, &summaries));

        let value = summaries.functions[second.0 as usize].as_mut().unwrap();
        let value = Arc::make_mut(value);
        value.complete = false;
        value.limited = true;

        assert!(!same_reads(&memo.provisional[&first].reads, &summaries));
        assert!(same_reads(&memo.provisional[&second].reads, &summaries));
        assert!(memo.promote(first, &summaries).is_none());
        assert!(memo.promote(second, &summaries).is_none());
    }

    #[test]
    fn transient_borrow_reports_match_separate_analysis() {
        use super::super::{Verdict, analyze_memoized};

        let (hir, program) = typed(
            "
            &'a mut i32 reborrow<'a>(&'a mut i32 value) { return &mut *value; }
            &'a i32 walk<'a>(&'a i32 value, bool done) {
                if (done) { return value; }
                return walk(value, true);
            }
            i32 valid() {
                i32 value = 1;
                auto view = reborrow(&mut value);
                *view = 2;
                return *walk(&value, false);
            }
            i32 conflict() {
                i32 value = 1;
                auto view = reborrow(&mut value);
                value = 3;
                return *view;
            }
        ",
        );
        let separate = analyze_memoized(&program, &mut hir.clone(), &[], None);
        let mut memo = Memo::default();
        let shared = analyze_memoized(&program, &mut hir.clone(), &[], Some(&mut memo));
        assert_eq!(memo.shared, memo.checked);
        assert!(memo.next.is_none() && memo.provisional.is_empty());
        assert!(
            shared
                .functions
                .iter()
                .any(|body| body.verdict == Verdict::Rejected),
            "{shared:?}"
        );
        assert_eq!(format!("{shared:?}"), format!("{separate:?}"));
    }
}
