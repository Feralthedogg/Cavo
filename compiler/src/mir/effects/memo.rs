use super::{Boundedness, EffectCall, FunctionEffects, effect_graph};
use crate::{
    mir::{
        drop::editor::{EffectInputs, GlueMatch},
        editor::Reuse,
    },
    types::TyId,
};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Direct {
    pub effects: FunctionEffects,
    pub calls: Vec<EffectCall>,
    pub recursion: Vec<usize>,
}

#[derive(Default)]
pub(in crate::mir) struct Cache {
    direct: Vec<Direct>,
    value_reads: Vec<Box<[TyId]>>,
    bounded: Vec<Boundedness>,
    propagated: Vec<FunctionEffects>,
}

pub(in crate::mir) struct Memo<'a> {
    previous: Option<(&'a Cache, &'a Reuse, &'a EffectInputs)>,
    pub next: Cache,
    pub scanned: usize,
    pub propagated: usize,
}

impl<'a> Memo<'a> {
    pub fn new(previous: Option<(&'a Cache, &'a Reuse, &'a EffectInputs)>) -> Self {
        Self {
            previous,
            next: Cache::default(),
            scanned: 0,
            propagated: 0,
        }
    }

    pub(super) fn matching_drops<'b>(&self, current: &'b EffectInputs) -> Option<GlueMatch<'b>>
    where
        'a: 'b,
    {
        let (_, _, previous) = self.previous?;
        GlueMatch::new(previous, current)
    }

    pub(super) fn direct(&mut self, index: usize, drops: &GlueMatch<'_>) -> Option<Direct> {
        let (old, reuse, _) = self.previous?;
        let reads = &old.value_reads[index];
        if !reuse.same[index] || !drops.function(index, reads) {
            return None;
        }
        self.next.value_reads.push(reads.clone());
        Some(old.direct[index].clone())
    }

    pub(super) fn record_scan(&mut self, mut reads: Vec<TyId>) {
        reads.sort_unstable();
        reads.dedup();
        self.next.value_reads.push(reads.into_boxed_slice());
        self.scanned += 1;
    }

    pub(super) fn finish(
        &mut self,
        direct: Vec<Direct>,
    ) -> Result<Vec<FunctionEffects>, super::InvariantError> {
        self.next.direct = direct;
        // Only changes to direct effects influence propagation. A rescan may
        // discover different cleanup reads while leaving the summary intact.
        if let Some((previous, _, _)) = self.previous
            && previous.direct == self.next.direct
        {
            self.next.bounded = previous.bounded.clone();
            self.next.propagated = previous.propagated.clone();
            return Ok(previous.propagated.clone());
        }
        let (calls, mut summaries) = effect_graph(&self.next.direct);
        self.next.bounded = summaries.iter().map(|fx| fx.bounded).collect();
        let reusable = self.previous.map(|(previous, _, _)| {
            let affected = affected(previous, &self.next.direct, &self.next.bounded);
            (&previous.propagated[..], affected)
        });
        self.propagated = reusable.as_ref().map_or(summaries.len(), |(_, affected)| {
            affected.iter().filter(|&&dirty| dirty).count()
        });
        super::propagate_cached(
            &calls,
            &mut summaries,
            reusable.as_ref().map(|(old, dirty)| (*old, &dirty[..])),
        )?;
        self.next.propagated = summaries.to_vec();
        Ok(summaries)
    }
}

fn affected(old: &Cache, new: &[Direct], bounded: &[Boundedness]) -> Vec<bool> {
    let mut reverse = vec![Vec::new(); new.len()];
    let mut dirty = vec![false; new.len()];
    let mut pending = Vec::new();
    for (i, local) in new.iter().enumerate() {
        if *local != old.direct[i] || bounded[i] != old.bounded[i] {
            pending.push(i);
        }
        for call in local.calls.iter().chain(&old.direct[i].calls) {
            reverse[call.target].push(i);
        }
    }
    while let Some(body) = pending.pop() {
        if !std::mem::replace(&mut dirty[body], true) {
            pending.extend(&reverse[body]);
        }
    }
    dirty
}
