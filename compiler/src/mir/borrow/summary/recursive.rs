//! Revisit a recursive member when a summary it read changes. Ready and
//! deferred members preserve the original order within each sweep.

use super::{
    Body, STATE_LIMIT, Structural,
    live::{Liveness, LivenessHandoff},
};
use crate::hir::DefId;
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

/// Liveness depends on the body's MIR and types. Different estimates of the
/// callee summaries change the forward solve, but never the liveness facts.
pub(super) struct LivenessCache<'a> {
    members: Vec<CachedLiveness>,
    remaining: usize,
    pub hits: usize,
    pub reused: usize,
    pub handoff: Option<LivenessHandoff<'a>>,
}

#[derive(Clone, Default)]
enum CachedLiveness {
    #[default]
    Pending,
    Limited,
    Ready(Rc<Liveness>),
}

impl<'a> LivenessCache<'a> {
    pub fn new(count: usize, handoff: Option<LivenessHandoff<'a>>) -> Self {
        Self {
            members: vec![CachedLiveness::Pending; count],
            remaining: STATE_LIMIT,
            hits: 0,
            reused: 0,
            handoff,
        }
    }

    pub fn compute(
        &mut self,
        member: usize,
        body: &Body,
        properties: &Structural,
    ) -> Option<Rc<Liveness>> {
        let slot = &mut self.members[member];
        match slot {
            CachedLiveness::Ready(live) => {
                self.hits += 1;
                return Some(Rc::clone(live));
            }
            CachedLiveness::Limited => return None,
            CachedLiveness::Pending => {}
        }
        let saved = match &self.handoff {
            Some(LivenessHandoff::Reuse(seed)) => seed.get(body, properties),
            _ => None,
        };
        self.reused += usize::from(saved.is_some());
        let Some(computed) = saved.or_else(|| Liveness::compute(body, properties).map(Rc::new))
        else {
            *slot = CachedLiveness::Limited;
            return None;
        };
        // Bound the retained liveness of the entire component. A large
        // component can still check a body even after the cache fills.
        if let Some(remaining) = self.remaining.checked_sub(computed.weight) {
            self.remaining = remaining;
            *slot = CachedLiveness::Ready(Rc::clone(&computed));
            if let Some(LivenessHandoff::Record(recorder)) = &mut self.handoff {
                recorder.record(body, properties, &computed);
            }
        }
        Some(computed)
    }
}

pub(super) struct Work {
    positions: BTreeMap<DefId, usize>,
    readers: Vec<BTreeSet<usize>>,
    ready: BTreeSet<usize>,
    deferred: BTreeSet<usize>,
}

impl Work {
    pub fn new(members: impl ExactSizeIterator<Item = DefId>) -> Self {
        let count = members.len();
        Self {
            positions: members
                .enumerate()
                .map(|(position, definition)| (definition, position))
                .collect(),
            readers: vec![BTreeSet::new(); count],
            ready: (0..count).collect(),
            deferred: BTreeSet::new(),
        }
    }

    pub fn next(&mut self) -> Option<usize> {
        if self.ready.is_empty() {
            std::mem::swap(&mut self.ready, &mut self.deferred);
        }
        self.ready.pop_first()
    }

    pub fn record_read(&mut self, reader: usize, definition: DefId) -> bool {
        let Some(&target) = self.positions.get(&definition) else {
            return false;
        };
        // A later replay can reach a different callee. Keeping earlier reads
        // only adds work and keeps the reverse edges cheap to maintain.
        self.readers[target].insert(reader);
        true
    }

    pub fn changed(&mut self, target: usize) {
        for &reader in &self.readers[target] {
            if reader > target {
                self.ready.insert(reader);
            } else {
                self.deferred.insert(reader);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_liveness_cache_keeps_checking_the_remaining_members() {
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add("case.cavo", "i32 main() { return 0; }".into())
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation.check_types().unwrap();
        let mir = crate::mir::lower(&mut hir).unwrap();
        let body = &mir.functions[0];
        let props = Structural::compute(&mut hir);
        let mut cache = LivenessCache::new(2, None);
        let saved = cache.compute(0, body, &props).unwrap();

        cache.remaining = 0;
        let reused = cache.compute(0, body, &props).unwrap();
        let fresh = cache.compute(1, body, &props).unwrap();
        assert!(Rc::ptr_eq(&saved, &reused));
        assert_eq!(fresh.before, saved.before);
        assert!(matches!(cache.members[1], CachedLiveness::Pending));
    }

    #[test]
    fn rechecks_only_readers_in_sweep_order() {
        let mut work = Work::new([DefId(10), DefId(20), DefId(30)].into_iter());
        assert_eq!(work.next(), Some(0));
        assert!(work.record_read(0, DefId(20)));
        assert!(!work.record_read(0, DefId(2)));
        assert_eq!(work.next(), Some(1));
        assert!(work.record_read(1, DefId(10)));
        work.changed(1);
        assert_eq!(work.next(), Some(2));
        assert_eq!(work.next(), Some(0));
        work.changed(0);
        assert_eq!(work.next(), Some(1));
        assert_eq!(work.next(), None);
    }
}
