use super::*;
use std::borrow::Cow;

pub(super) fn siblings(left: Key, right: Key) -> bool {
    matches!(
        (left, right),
        (Key::Split { body: a, block: b, right: x }, Key::Split { body: c, block: d, right: y })
            if a == c && b == d && x != y
    )
}

impl Location {
    // A partition is an aliasing fact, not a new cell. Reference-bearing
    // elements still read and weakly update the original sequence's may-set.
    pub(super) fn storage_path(&self) -> Cow<'_, [Key]> {
        if !self
            .path
            .iter()
            .any(|step| matches!(step, Key::Split { .. } | Key::Window))
        {
            return Cow::Borrowed(&self.path);
        }
        let mut relative_index = false;
        Cow::Owned(
            self.path
                .iter()
                .filter_map(|&step| match step {
                    Key::Split { .. } | Key::Window => {
                        relative_index = true;
                        None
                    }
                    Key::Index(_) | Key::Element if relative_index => {
                        relative_index = false;
                        Some(Key::Element)
                    }
                    step => Some(step),
                })
                .collect(),
        )
    }

    pub(super) fn stored(&self, state: &State) -> Option<Value> {
        let stored = match self.root {
            Root::Local(local) => &state.values[local as usize],
            Root::External(input) => &state.memory[input as usize],
            Root::Static => return None,
        };
        Some(stored.project(&self.storage_path()))
    }
}

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn range_operation(
        &mut self,
        source: &Value,
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let mut target = self.pointer_target(source, &state);
        target.project(Key::Window);
        let view = self.reference_intrinsic(target, false, &mut state);
        let [some, _] = crate::vector::option_variants(self.context.hir).expect("validated Option");
        let mut result = Value::default();
        result.insert(&[Key::Variant(some), Key::Field(0)], view);
        let output = self.resolve(destination, &state);
        self.store(&output, result, &mut state);
        vec![(normal, state)]
    }

    pub(super) fn split_operation(
        &mut self,
        source: &Value,
        destination: &Place,
        normal: BlockId,
        elements: bool,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let mut result = Value::default();
        let parent = self.pointer_target(source, &state);
        if self.check(&parent, Access::Borrow(true), &state) {
            result = self.split_value(parent, elements, &mut state);
        }
        let target = self.resolve(destination, &state);
        self.store(&target, result, &mut state);
        vec![(normal, state)]
    }

    fn split_value(&mut self, parent: Resolved, elements: bool, state: &mut State) -> Value {
        let Some(loans) = self.context.sites.split_borrows[self.point.block.0 as usize] else {
            self.gap(GapKind::CallReferenceEffects);
            return Value::unknown();
        };
        let [some, _] = crate::vector::option_variants(self.context.hir).expect("validated Option");
        let mut result = Value::default();
        // Every execution first borrows the whole parent. It cannot recut the
        // same storage while a half from a previous execution remains live.
        for (index, loan) in loans.into_iter().enumerate() {
            let mut target = parent.clone();
            target.project(Key::Split {
                body: self.context.body.definition,
                block: self.point.block,
                right: index == 1,
            });
            if elements {
                target.project(Key::Element);
            }
            let view = self.reference_with_loan(target, loan, state);
            result.insert(
                &[Key::Variant(some), Key::Field(0), Key::Field(index as u32)],
                view,
            );
        }
        result
    }
}
