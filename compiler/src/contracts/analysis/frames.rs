//! Intersect heap ownership facts over all live, possibly initialized points.
//! A later free, unknown call or allocation-generation merge revokes eligibility.
use super::*;
use crate::tasks::{
    availability::Replay,
    transfer::{self, Property},
};

pub(super) struct Candidates {
    permissions: BTreeSet<(LocalId, Property)>,
    raw: BTreeSet<usize>,
    seen: BTreeSet<LocalId>,
}

impl Candidates {
    pub fn needs_availability(&self) -> bool {
        !self.raw.is_empty()
    }

    pub fn locals(&self) -> impl Iterator<Item = usize> + '_ {
        self.raw.iter().copied()
    }

    pub fn new(context: &Context<'_>) -> Self {
        let mut permissions = BTreeSet::new();
        let mut raw = BTreeSet::new();
        for (index, local) in context.body.locals.iter().enumerate() {
            let Ty::Pointer { inner, .. } = context.hir.types.get(local.ty) else {
                continue;
            };
            // Borrowed/opaque contents need a separate region/transfer proof.
            // An address owned by this frame alone is insufficient for them.
            if context.properties.carries_origins(*inner) {
                continue;
            }
            for property in [Property::Send, Property::SuspendSafe] {
                if transfer::establish(context.hir, context.properties, *inner, property)
                    .is_ok_and(|trust| trust.is_empty())
                {
                    permissions.insert((LocalId(index as u32), property));
                    raw.insert(index);
                }
            }
        }
        Self {
            permissions,
            raw,
            seen: BTreeSet::new(),
        }
    }

    pub fn observe(
        &mut self,
        live: &crate::mir::borrow::live::Live,
        available: &Replay<'_>,
        state: &State,
    ) {
        for &index in &self.raw {
            if !live.contains_key(&index) || !available.contains(index) {
                continue;
            }
            let local = LocalId(index as u32);
            self.seen.insert(local);
            if !owned_heap(&state.values[index], state) {
                self.permissions
                    .retain(|(candidate, _)| *candidate != local);
            }
        }
    }

    pub fn finish(self, definition: hir::DefId, report: &mut Report) {
        report.frame_permissions.extend(
            self.permissions
                .into_iter()
                .filter(|(local, _)| self.seen.contains(local))
                .map(|(local, property)| (definition, local, property)),
        );
    }
}

fn owned_heap(value: &Value, state: &State) -> bool {
    let Some(pointer) = &value.pointer else {
        return false;
    };
    let Some(allocation) = state.allocations.get(&pointer.allocation) else {
        return false;
    };
    matches!(pointer.allocation, AllocationId::Heap(_))
        && !pointer.expired
        && pointer.owned == Truth::Yes
        && allocation.live == Truth::Yes
        && allocation.owned == Truth::Yes
        && pointer
            .offset
            .zip(allocation.extent)
            .is_some_and(|(offset, extent)| offset <= extent)
        && value.trust.is_empty()
        && pointer.basis.trust.is_empty()
        && allocation.basis.trust.is_empty()
}
