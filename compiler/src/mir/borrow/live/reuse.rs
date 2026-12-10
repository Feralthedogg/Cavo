//! Reuse a backward solve when specialization preserves its transfer inputs.
//! Callee identity, argument types, and source spans are not liveness inputs.

use super::*;
use std::{collections::BTreeMap, rc::Rc};

pub(crate) enum LivenessHandoff<'a> {
    Record(&'a mut LivenessRecorder),
    Reuse(&'a LivenessSeed),
}

pub(crate) struct LivenessRecorder {
    solved: BTreeMap<hir::DefId, Recorded>,
    remaining: usize,
}

struct Recorded {
    live: Rc<Liveness>,
    drop_reads: Vec<bool>,
}

impl Default for LivenessRecorder {
    fn default() -> Self {
        Self {
            solved: BTreeMap::new(),
            remaining: STATE_LIMIT,
        }
    }
}

pub(crate) struct LivenessSeed(BTreeMap<hir::DefId, (Body, Recorded)>);

impl LivenessRecorder {
    pub(crate) fn finish(mut self, mir: Program) -> Option<LivenessSeed> {
        (!self.solved.is_empty()).then(|| {
            LivenessSeed(
                mir.functions
                    .into_iter()
                    .filter_map(|body| {
                        let definition = body.definition;
                        self.solved
                            .remove(&definition)
                            .map(|live| (definition, (body, live)))
                    })
                    .collect(),
            )
        })
    }

    pub(in crate::mir::borrow) fn record(
        &mut self,
        body: &Body,
        properties: &Structural,
        live: &Rc<Liveness>,
    ) {
        let cost = live.weight.saturating_add(body.locals.len());
        let Some(remaining) = self.remaining.checked_sub(cost) else {
            return;
        };
        self.remaining = remaining;
        self.solved.insert(
            body.definition,
            Recorded {
                live: Rc::clone(live),
                drop_reads: body
                    .blocks
                    .iter()
                    .map(|block| drop_reads(&block.terminator, body, properties))
                    .collect(),
            },
        );
    }
}

impl LivenessSeed {
    pub(in crate::mir::borrow) fn get(
        &self,
        body: &Body,
        properties: &Structural,
    ) -> Option<Rc<Liveness>> {
        let (old, saved) = self.0.get(&body.definition)?;
        same_liveness(old, &saved.drop_reads, body, properties).then(|| Rc::clone(&saved.live))
    }
}

fn same_liveness(old: &Body, old_drops: &[bool], body: &Body, properties: &Structural) -> bool {
    old.entry == body.entry
        && old.return_local == body.return_local
        && old.locals.len() == body.locals.len()
        && old.blocks.len() == body.blocks.len()
        && old_drops.len() == body.blocks.len()
        && old
            .blocks
            .iter()
            .zip(old_drops)
            .zip(&body.blocks)
            .all(|((old, &old_drop), new)| {
                same_terminator(
                    &old.terminator,
                    old_drop,
                    &new.terminator,
                    drop_reads(&new.terminator, body, properties),
                    body.return_local,
                ) && old.statements.len() == new.statements.len()
                    && old
                        .statements
                        .iter()
                        .zip(&new.statements)
                        .all(|(old, new)| same_statement(&old.kind, &new.kind))
            })
}

fn same_terminator(
    old: &Terminator,
    old_drop: bool,
    new: &Terminator,
    new_drop: bool,
    return_local: LocalId,
) -> bool {
    if old == new && old_drop == new_drop {
        return true;
    }
    let old_edges = old
        .successors()
        .map(|edge| (edge, killed_on_edge(old, edge)));
    let new_edges = new
        .successors()
        .map(|edge| (edge, killed_on_edge(new, edge)));
    if !old_edges.eq(new_edges) {
        return false;
    }
    let uses = |exit, drop| {
        let mut live = Live::default();
        terminator_uses(exit, return_local, drop, &mut live);
        live
    };
    uses(old, old_drop) == uses(new, new_drop)
}

fn same_statement(old: &StatementKind, new: &StatementKind) -> bool {
    old == new
        || (killed_by_statement(old) == killed_by_statement(new) && {
            let mut old_uses = Live::default();
            let mut new_uses = Live::default();
            statement_uses(old, &mut old_uses);
            statement_uses(new, &mut new_uses);
            old_uses == new_uses
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retargeted_call_reuses_liveness_until_a_local_use_changes() {
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add(
                "liveness.cavo",
                "i32 leaf(i32 n) { return n; } i32 caller(i32 n) { return leaf(n); }".into(),
            )
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation.check_types().unwrap();
        let mir = crate::mir::lower(&mut hir).unwrap();
        mir.validate(&mut hir).unwrap();
        let properties = Structural::compute(&mut hir);
        let mut candidate = mir.functions[1].clone();
        let solved = Rc::new(Liveness::compute(&candidate, &properties).unwrap());
        let mut recorder = LivenessRecorder::default();
        recorder.record(&candidate, &properties, &solved);
        let seed = recorder.finish(mir).unwrap();
        let call = candidate
            .blocks
            .iter()
            .position(|block| matches!(block.terminator, Terminator::Call { .. }))
            .unwrap();
        let Terminator::Call {
            callee: Operand::Function { definition, .. },
            ..
        } = &mut candidate.blocks[call].terminator
        else {
            panic!("expected a direct call")
        };
        *definition = candidate.definition;
        let retained = seed.get(&candidate, &properties).unwrap();
        assert!(Rc::ptr_eq(&solved, &retained));
        assert_eq!(
            retained.before,
            Liveness::compute(&candidate, &properties).unwrap().before
        );

        let Terminator::Call { arguments, .. } = &mut candidate.blocks[call].terminator else {
            unreachable!()
        };
        arguments[0] = Operand::Copy(Place::local(candidate.return_local));
        assert!(seed.get(&candidate, &properties).is_none());
    }

    #[test]
    fn changed_cleanup_read_or_successor_invalidates_liveness() {
        let old = Terminator::Drop {
            place: Place::local(LocalId(1)),
            next: BlockId(2),
            unwind: BlockId(3),
        };
        let new = Terminator::Drop {
            place: Place::local(LocalId(1)),
            next: BlockId(4),
            unwind: BlockId(3),
        };
        assert!(!same_terminator(&old, false, &old, true, LocalId(0)));
        assert!(!same_terminator(&old, false, &new, false, LocalId(0)));
    }
}
