use super::{Boundedness, FunctionEffects};
use crate::mir::{drop, editor::Reuse};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Direct {
    pub effects: FunctionEffects,
    pub calls: Vec<usize>,
    pub recursion: Vec<usize>,
}

#[derive(Default)]
pub(in crate::mir) struct Cache {
    direct: Vec<Direct>,
    bounded: Vec<Boundedness>,
    propagated: Vec<FunctionEffects>,
}

pub(in crate::mir) struct Memo<'a> {
    previous: Option<(&'a Cache, &'a Reuse, &'a drop::Program)>,
    pub next: Cache,
    pub scanned: usize,
    pub propagated: usize,
}

impl<'a> Memo<'a> {
    pub fn new(previous: Option<(&'a Cache, &'a Reuse, &'a drop::Program)>) -> Self {
        Self {
            previous,
            next: Cache::default(),
            scanned: 0,
            propagated: 0,
        }
    }

    pub(super) fn matching_drops(&mut self, current: &drop::Program) {
        self.previous = self.previous.filter(|(_, _, old)| old.same_glue(current));
    }

    pub(super) fn direct(&self, index: usize, drops: &drop::Program) -> Option<Direct> {
        let (old, reuse, old_drops) = self.previous?;
        (reuse.same[index] && old_drops.functions[index] == drops.functions[index])
            .then(|| old.direct[index].clone())
    }

    pub(super) fn finish(
        &mut self,
        direct: Vec<Direct>,
        calls: &[Vec<usize>],
        summaries: &mut [FunctionEffects],
    ) -> Result<(), super::InvariantError> {
        let bounded: Vec<_> = summaries.iter().map(|fx| fx.bounded).collect();
        let reusable = self.previous.map(|(previous, _, _)| {
            let affected = affected(previous, &direct, &bounded);
            (&previous.propagated[..], affected)
        });
        self.propagated = reusable.as_ref().map_or(summaries.len(), |(_, affected)| {
            affected.iter().filter(|&&dirty| dirty).count()
        });
        super::propagate_cached(
            calls,
            summaries,
            reusable.as_ref().map(|(old, dirty)| (*old, &dirty[..])),
        )?;
        self.next = Cache {
            direct,
            bounded,
            propagated: summaries.to_vec(),
        };
        Ok(())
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
        for &callee in local.calls.iter().chain(&old.direct[i].calls) {
            reverse[callee].push(i);
        }
    }
    while let Some(body) = pending.pop() {
        if !std::mem::replace(&mut dirty[body], true) {
            pending.extend(&reverse[body]);
        }
    }
    dirty
}
