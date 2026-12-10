use super::*;
use crate::types::Region;

#[derive(Clone, Copy)]
enum Lifetime {
    Static,
    External(Region),
    Local(ScopeId),
}

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn check_shared_payload_lifetimes(
        &mut self,
        frame: &summary::Frame,
        snapshot: &Snapshot<'_>,
        state: &State,
    ) {
        if !frame.shared_reference_storage {
            return;
        }
        for (anchor, input) in frame.inputs.iter().enumerate() {
            if !input.shared_payload || snapshot.inputs[anchor].inactive {
                continue;
            }
            let required = self.argument_lifetimes(&snapshot.inputs[anchor].capability, state);
            if required.is_empty() {
                continue;
            }
            // Shared writable storage fixes its payload lifetime for the call.
            // Inputs using the same binder must respect that lifetime even when
            // the heap's reference writes do not have a complete alias summary.
            for (index, other) in frame.inputs.iter().enumerate() {
                let actual = &snapshot.inputs[index];
                if index != anchor
                    && input.region == other.region
                    && !actual.inactive
                    && !actual.capability.unknown
                {
                    self.check_argument_outlives(&actual.capability, &required, state);
                }
            }
        }
    }

    pub(super) fn check_lifetime_preconditions(
        &mut self,
        frame: &summary::Frame,
        snapshot: &Snapshot<'_>,
        state: &State,
    ) {
        let mut remaining = 4096usize;
        for &(longer, shorter) in &frame.preconditions {
            let Some(required) = self.required_lifetimes(frame, shorter, snapshot, state) else {
                return;
            };
            if required.is_empty() {
                continue;
            }
            for (index, _) in frame
                .inputs
                .iter()
                .enumerate()
                .filter(|(_, input)| input.region == longer)
            {
                if remaining == 0 {
                    self.gap(GapKind::ResourceLimit);
                    return;
                }
                remaining -= 1;
                self.check_argument_outlives(&snapshot.inputs[index].capability, &required, state);
            }
        }
    }

    fn required_lifetimes(
        &mut self,
        frame: &summary::Frame,
        shorter: Region,
        snapshot: &Snapshot<'_>,
        state: &State,
    ) -> Option<Vec<Lifetime>> {
        if frame.region_outlives(shorter, Region::Static) {
            return Some(vec![Lifetime::Static]);
        }
        let mut required = Vec::new();
        for (index, input) in frame.inputs.iter().enumerate() {
            // Writable storage fixes its contents' lifetime across calls.
            let invariant = input.shared_payload
                || matches!(&input.storage, summary::Storage::Pointee { input: parent, .. } if frame.inputs[*parent as usize].mutable);
            if input.region == shorter && invariant {
                let capability = &snapshot.inputs[index].capability;
                if capability.unknown {
                    self.finding(FindingKind::CallRegionBound, None);
                    return None;
                }
                required.extend(self.argument_lifetimes(capability, state));
            }
        }
        Some(required)
    }

    fn argument_lifetimes(&self, value: &Value, state: &State) -> Vec<Lifetime> {
        let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
            .as_ref()
            .unwrap();
        value
            .loans()
            .iter()
            .flat_map(|loan| &state.loans[loan.0 as usize].targets)
            .map(|target| match target.root {
                Root::Static => Lifetime::Static,
                Root::External(index) => Lifetime::External(frame.inputs[index as usize].region),
                Root::Local(index) => {
                    Lifetime::Local(self.context.body.locals[index as usize].scope)
                }
            })
            .collect()
    }

    fn check_argument_outlives(&mut self, value: &Value, required: &[Lifetime], state: &State) {
        if value.unknown {
            self.finding(FindingKind::CallRegionBound, value.loans().first().copied());
            return;
        }
        for loan in value.loans() {
            let single = Value::loan(loan);
            let valid = self
                .argument_lifetimes(&single, state)
                .iter()
                .all(|&actual| {
                    required
                        .iter()
                        .all(|&expected| self.origin_outlives(actual, expected))
                });
            if !valid {
                self.finding(FindingKind::CallRegionBound, Some(loan));
            }
        }
    }

    fn origin_outlives(&self, actual: Lifetime, expected: Lifetime) -> bool {
        match (actual, expected) {
            (Lifetime::Static, _) | (Lifetime::External(_), Lifetime::Local(_)) => true,
            (Lifetime::External(a), Lifetime::External(b)) => self.context.summaries.frames
                [self.context.body.definition.0 as usize]
                .as_ref()
                .unwrap()
                .region_outlives(a, b),
            (Lifetime::External(a), Lifetime::Static) => self.context.summaries.frames
                [self.context.body.definition.0 as usize]
                .as_ref()
                .unwrap()
                .region_outlives(a, Region::Static),
            (Lifetime::Local(owner), Lifetime::Local(mut nested)) => {
                for _ in 0..128 {
                    if owner == nested {
                        return true;
                    }
                    let Some(parent) = self.context.body.scopes[nested.0 as usize].parent else {
                        return false;
                    };
                    nested = parent;
                }
                false
            }
            _ => false,
        }
    }
}
