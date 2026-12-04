use super::*;
use crate::types::Region;

#[derive(Clone, Copy)]
enum Lifetime {
    Static,
    External(Region),
    Local(ScopeId),
}

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn check_lifetime_preconditions(
        &mut self,
        frame: &summary::Frame,
        snapshot: &Snapshot,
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
                self.check_argument_outlives(&snapshot.values[index], &required, state);
            }
        }
    }

    fn required_lifetimes(
        &mut self,
        frame: &summary::Frame,
        shorter: Region,
        snapshot: &Snapshot,
        state: &State,
    ) -> Option<Vec<Lifetime>> {
        if frame.region_outlives(shorter, Region::Static) {
            return Some(vec![Lifetime::Static]);
        }
        let mut required = Vec::new();
        for (index, input) in frame.inputs.iter().enumerate() {
            // A shared input may be shortened for this call. A region stored
            // behind &mut is invariant and must retain its existing lifetime.
            let invariant = matches!(&input.storage, summary::Storage::Pointee { input: parent, .. } if frame.inputs[*parent as usize].mutable);
            if input.region == shorter && invariant {
                if snapshot.values[index].unknown {
                    self.finding(FindingKind::CallRegionBound, None);
                    return None;
                }
                required.extend(self.argument_lifetimes(&snapshot.values[index], state));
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
