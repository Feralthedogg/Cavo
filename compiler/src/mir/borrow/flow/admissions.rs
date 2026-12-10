use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Admission {
    site: TaskSlot,
    accepted: hir::DefId,
    rejected: hir::DefId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Test {
    admission: Admission,
    variant: hir::DefId,
}

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn result_variants(&self) -> Option<(hir::DefId, hir::DefId)> {
        let owner = self.context.hir.tasks.result?;
        let enumeration = self
            .context
            .hir
            .enums
            .iter()
            .find(|item| item.definition == owner)?;
        let (mut accepted, mut rejected) = (None, None);
        for &variant in &enumeration.variants {
            let Ty::Function { parameters, .. } = self
                .context
                .hir
                .types
                .get(self.context.hir.definitions[variant].ty)
            else {
                return None;
            };
            let [parameter] = parameters.as_slice() else {
                return None;
            };
            match self.context.hir.types.get(*parameter) {
                Ty::Parameter {
                    owner: found,
                    index: 0,
                } if *found == owner => accepted = Some(variant),
                Ty::Parameter {
                    owner: found,
                    index: 1,
                } if *found == owner => rejected = Some(variant),
                _ => return None,
            }
        }
        Some((accepted?, rejected?))
    }

    pub(super) fn admission_value(
        &mut self,
        mut handle: Value,
        mut captures: Value,
        site: TaskSlot,
    ) -> Value {
        let Some((accepted, rejected)) = self.result_variants() else {
            self.gap(GapKind::UnknownOrigin);
            handle.merge(captures);
            handle.unknown = true;
            return handle;
        };
        handle.tasks.insert(site);
        handle
            .task_fields
            .insert(site, BTreeSet::from([Vec::new()]));
        handle.task_paths.insert(site, BTreeSet::from([Vec::new()]));
        captures
            .task_fields
            .insert(site, BTreeSet::from([Vec::new()]));
        let mut value = Value::default();
        value.insert(&[Key::Variant(accepted), Key::Field(0)], handle);
        value.insert(
            &[Key::Variant(rejected), Key::Field(0), Key::Field(0)],
            captures,
        );
        value.admission = Some(Admission {
            site,
            accepted,
            rejected,
        });
        value
    }

    pub(super) fn admission_test(
        &mut self,
        place: &Place,
        variant: hir::DefId,
        state: &State,
    ) -> Value {
        let target = self.resolve(place, state);
        let allowed = self.check(&target, Access::Read, state);
        let value = self.read_value(&target, self.place_type(place), state);
        let admission_test = value
            .admission
            .filter(|_| allowed)
            .filter(|origin| variant == origin.accepted || variant == origin.rejected)
            .map(|admission| Test { admission, variant });
        Value {
            admission_test,
            ..Value::default()
        }
    }

    pub(super) fn admission_switch(
        &mut self,
        exit: &Terminator,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let Terminator::Switch { condition, yes, no } = exit else {
            unreachable!("switch transfer")
        };
        let value = self.consume(condition, &mut state);
        if !R::FOLLOW_EDGES {
            return Vec::new();
        }
        if let Some(test) = value.index_test {
            let other = state.clone();
            if state.distinct_indices.len() < ORIGIN_LIMIT {
                state.distinct_indices.insert(test.pair);
            }
            return if test.distinct_on_true {
                vec![(*yes, state), (*no, other)]
            } else {
                vec![(*yes, other), (*no, state)]
            };
        }
        let Some(test) = value.admission_test else {
            return edges::<R>(exit, state);
        };
        let mut yes_state = state.clone();
        self.refine_admission(test.admission, test.variant, &mut yes_state);
        let other = if test.variant == test.admission.accepted {
            test.admission.rejected
        } else {
            test.admission.accepted
        };
        self.refine_admission(test.admission, other, &mut state);
        vec![(*yes, yes_state), (*no, state)]
    }

    fn refine_admission(&self, admission: Admission, variant: hir::DefId, state: &mut State) {
        let rejected = variant == admission.rejected;
        let discard = if rejected {
            admission.accepted
        } else {
            admission.rejected
        };
        let matches = |value: &Value| value.admission == Some(admission);
        for value in state
            .values
            .matching_mut(matches)
            .chain(state.memory.matching_mut(matches))
        {
            value.clear(&[Key::Variant(discard)]);
            value.admission = Some(admission);
        }
        let site = admission.site;
        if rejected && state.task_slots.get(&site) == Some(&TaskCount::AtMostOne) {
            // No child was published. Captures remain in the Err value and are
            // subject to ordinary last-use/Drop checks; do not observe/erase them.
            // A possibly older child from the same site must retain its registry.
            state.values[site.registry.0 as usize].clear(&[Key::Field(site.spawn.0)]);
            state.task_slots.remove(&site);
        }
    }
}

impl State {
    pub(super) fn forget_admission(&mut self, site: TaskSlot) {
        // A static spawn site can execute again. Its old result/test must never
        // reject a newly admitted child from another dynamic execution.
        let origin = |value: &Value| value.admission.is_some_and(|origin| origin.site == site);
        let test = |value: &Value| {
            value
                .admission_test
                .is_some_and(|test| test.admission.site == site)
        };
        let matches = |value: &Value| origin(value) || test(value);
        for value in self
            .values
            .matching_mut(matches)
            .chain(self.memory.matching_mut(matches))
        {
            if origin(value) {
                value.admission = None;
            }
            if test(value) {
                value.admission_test = None;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn origin(spawn: u32) -> Admission {
        Admission {
            site: TaskSlot {
                registry: LocalId(0),
                spawn: BlockId(spawn),
            },
            accepted: hir::DefId(1),
            rejected: hir::DefId(2),
        }
    }

    fn value(admission: Option<Admission>, loan: u32) -> Value {
        let mut value = Value::loan(LoanId(loan));
        value.admission = admission;
        value.admission_test = admission.map(|admission| Test {
            admission,
            variant: admission.rejected,
        });
        value
    }

    #[test]
    fn admission_alias_join_is_commutative_and_keeps_all_possible_loans() {
        for left in [None, Some(origin(1)), Some(origin(2))] {
            for right in [None, Some(origin(1)), Some(origin(2))] {
                let mut forward = value(left, 1);
                forward.merge(value(right, 2));
                let mut backward = value(right, 2);
                backward.merge(value(left, 1));
                assert_eq!(forward, backward);
                assert_eq!(forward.loans(), Loans::from([LoanId(1), LoanId(2)]));
                if left != right || left.is_none() {
                    assert!(forward.admission.is_none());
                    assert!(forward.admission_test.is_none());
                }
            }
        }
    }

    #[test]
    fn imprecise_updates_cannot_create_an_admission_proof() {
        let mut unknown = value(None, 1);
        unknown.write(&[], value(Some(origin(1)), 2), Update::Weak);
        assert!(unknown.admission.is_none());
        assert!(unknown.admission_test.is_none());
        assert_eq!(unknown.loans(), Loans::from([LoanId(1), LoanId(2)]));
        unknown.write(&[], value(Some(origin(2)), 3), Update::Strong);
        assert_eq!(unknown.admission, Some(origin(2)));
        unknown.write(&[], value(None, 4), Update::Strong);
        assert!(unknown.admission.is_none());
        assert!(unknown.admission_test.is_none());
    }

    #[test]
    fn reexecuting_a_site_invalidates_old_tests_without_observing_its_child() {
        let admission = origin(1);
        let mut state = State {
            observed_tasks: BTreeSet::new(),
            task_slots: BTreeMap::from([(admission.site, TaskCount::AtMostOne)]),
            values: vec![value(Some(admission), 1)].into(),
            memory: vec![value(Some(admission), 2)].into(),
            captures: super::super::slots::Slots::new(0),
            loans: super::super::slots::Slots::new(0),
            live: Default::default(),
            writes: Default::default(),
            distinct_indices: BTreeSet::new(),
        };
        state.forget_admission(admission.site);
        assert_eq!(
            state.task_slots.get(&admission.site),
            Some(&TaskCount::AtMostOne)
        );
        for value in state.values.iter().chain(state.memory.iter()) {
            assert!(value.admission.is_none());
            assert!(value.admission_test.is_none());
            assert!(!value.loans().is_empty());
        }
    }
}
