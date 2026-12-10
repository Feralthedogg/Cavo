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
        Some(self.root_value(state)?.project(&self.storage_path()))
    }

    pub(super) fn stored_loans<'a>(
        &'a self,
        state: &'a State,
    ) -> impl Iterator<Item = (LoanId, LoanAvailability)> + 'a {
        self.root_value(state)
            .map(|value| value.projected_loans(self.storage_path()))
            .into_iter()
            .flatten()
    }

    fn root_value<'a>(&self, state: &'a State) -> Option<&'a Value> {
        match self.root {
            Root::Local(local) => Some(&state.values[local as usize]),
            Root::External(input) => Some(&state.memory[input as usize]),
            Root::Static => None,
        }
    }
}

impl Value {
    fn projected_loans<'a>(
        &'a self,
        path: Cow<'a, [Key]>,
    ) -> impl Iterator<Item = (LoanId, LoanAvailability)> + 'a {
        // As with project(), an unknown aggregate may hold any of its loans
        // in the selected field. The caller only needs these IDs.
        self.fields
            .iter()
            .filter(move |(field, _)| self.unknown || strip_matching_prefix(field, &path).is_some())
            .flat_map(move |(field, loans)| self.field_loans(field, loans))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrowed_loan_iteration_matches_projection_for_aliases_and_unknown_values() {
        let mut value = Value::default();
        value.insert(&[Key::Element, Key::Field(0)], Value::loan(LoanId(1)));
        value.insert(&[Key::Index(1), Key::Field(1)], Value::loan(LoanId(2)));
        value.insert(&[Key::Index(0), Key::Field(1)], Value::loan(LoanId(3)));
        let window = Location {
            root: Root::Local(0),
            path: vec![Key::Window, Key::Index(1), Key::Field(1)],
            index: None,
        };
        let paths = [
            Cow::Borrowed(&[][..]),
            Cow::Borrowed(&[Key::Index(1)][..]),
            Cow::Borrowed(&[Key::Index(8), Key::Field(1)][..]),
            window.storage_path(),
        ];
        for unknown in [false, true] {
            value.unknown = unknown;
            for path in &paths {
                let expected = value.project(path).loans();
                let found = value
                    .projected_loans(path.clone())
                    .map(|(loan, _)| loan)
                    .collect::<Loans>();
                assert_eq!(found, expected, "{path:?}, unknown={unknown}");
            }
        }
    }

    #[test]
    fn storage_projection_keeps_task_results_pending() {
        let handle = [Key::Field(0)];
        let result = [Key::Field(0), Key::TaskResult];
        let mut value = Value::default();
        value.insert(&result, Value::loan(LoanId(1)));
        assert!(
            value
                .projected_loans(Cow::Borrowed(&handle))
                .eq([(LoanId(1), LoanAvailability::PendingJoin)])
        );
        let joined = value.project(&result);
        assert!(
            joined
                .projected_loans(Cow::Borrowed(&[]))
                .eq([(LoanId(1), LoanAvailability::Accessible)])
        );
    }
}
