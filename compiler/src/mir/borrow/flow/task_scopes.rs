use super::*;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn spawn(
        &mut self,
        terminator: &Terminator,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let Terminator::Spawn {
            registry,
            callee,
            arguments,
            parameter_types,
            destination,
            normal,
            panic,
            cancel,
            ..
        } = terminator
        else {
            unreachable!("spawn transfer");
        };
        let site = TaskSlot {
            registry: *registry,
            spawn: self.point.block,
        };
        state.forget_admission(site);
        let mut captures = self.consume(callee, &mut state);
        let values = self.consume_arguments(arguments, parameter_types, &mut state);
        for (index, value) in values.iter().cloned().enumerate() {
            captures.insert(&[Key::Field(index as u32 + 1)], value);
        }
        let result = self.spawned_result(terminator, &values, &mut state);
        let scope_loan = self.context.sites.spawn_regions[self.point.block.0 as usize]
            .expect("spawn region site");
        self.install_loan(
            scope_loan,
            LoanState {
                targets: Locations::from([Location::root(Root::Local(registry.0))]),
                parents: Loans::new(),
                unknown: false,
            },
            &mut state,
        );
        // The scope registry outlives observation handles, including every
        // admission failure/cancellation path. Never release it at last handle use.
        let many = if state.task_slots.contains_key(&site) {
            TaskCount::MayBeMany
        } else {
            TaskCount::AtMostOne
        };
        state.task_slots.insert(site, many);
        state.values[registry.0 as usize].insert(&[Key::Field(site.spawn.0)], captures.clone());
        let failed = state.clone();
        let mut handle = Value::loan(scope_loan);
        handle.insert(&[Key::TaskResult], result);
        let admission = self.admission_value(handle, captures, site);
        let destination = self.resolve(destination, &state);
        self.store(&destination, admission, &mut state);
        vec![
            (*normal, state),
            (*panic, failed.clone()),
            (*cancel, failed),
        ]
    }

    pub(super) fn drain(&mut self, registry: LocalId, state: &mut State) {
        self.check_task_scope_escape(registry, state);
        let value = state.values[registry.0 as usize].clone();
        for loan in value.loans() {
            let target = Resolved {
                locations: state.loans[loan.0 as usize].targets.clone(),
                via: ancestors(loan, state),
                permissions: Loans::from([loan]),
                unknown: state.loans[loan.0 as usize].unknown,
            };
            let access = if self.context.loans[loan.0 as usize].mutable {
                Access::Write
            } else {
                Access::Read
            };
            self.check(&target, access, state);
        }
        let sites: Vec<_> = state
            .task_slots
            .keys()
            .copied()
            .filter(|site| site.registry == registry)
            .collect();
        for site in sites {
            let captures = value.project(&[Key::Field(site.spawn.0)]);
            self.complete_task_writes(site, &captures, state);
        }
        state.values.set(registry.0 as usize, Value::default());
        state.task_slots.retain(|site, _| site.registry != registry);
    }

    pub(super) fn task_operation(
        &mut self,
        role: crate::contracts::Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let cancelled = state.clone();
        let value = arguments.first().cloned().unwrap_or_default();
        let mut payload = value.project(&[Key::TaskResult]);
        // The joined value retains its loans, but is no longer owned by the
        // observation handle. Observing another alias must not erase its loans.
        for site in root_tasks(&value) {
            payload.task_fields.remove(&site);
            payload.task_paths.remove(&site);
            payload.tasks.remove(&site);
        }
        if value
            .tasks
            .iter()
            .any(|site| !state.task_slots.contains_key(site))
        {
            self.finding(FindingKind::TaskEscape, None);
        }
        if role == crate::contracts::Intrinsic::TaskJoin {
            self.observe_task(&value, &mut state);
        }
        let mut returned = Value::default();
        if role == crate::contracts::Intrinsic::TaskJoin
            && self
                .context
                .properties
                .carries_origins(self.place_type(destination))
        {
            if let Some((accepted, _)) = self.result_variants() {
                returned.insert(&[Key::Variant(accepted), Key::Field(0)], payload);
            } else {
                self.gap(GapKind::UnknownOrigin);
                returned = Value::unknown();
            }
        }
        let target = self.resolve(destination, &state);
        self.store(&target, returned, &mut state);
        if role == crate::contracts::Intrinsic::TaskJoin {
            vec![(exits[0], state), (exits[2], cancelled)]
        } else {
            vec![(exits[0], state)]
        }
    }

    pub(super) fn observe_task(&mut self, value: &Value, state: &mut State) {
        if !value.unknown
            && let Some(origins) = value.parameters.get(&Vec::new())
            && origins.len() == 1
        {
            state.observed_tasks.extend(origins.iter().cloned());
        }
        let sites = root_tasks(value);
        if sites.len() == 1 && !value.unknown {
            let &site = sites.first().expect("one task observation");
            if state.task_slots.get(&site) == Some(&TaskCount::AtMostOne) {
                let captures =
                    state.values[site.registry.0 as usize].project(&[Key::Field(site.spawn.0)]);
                self.complete_task_writes(site, &captures, state);
                state.values[site.registry.0 as usize].clear(&[Key::Field(site.spawn.0)]);
                let carries_task = |value: &Value| value.task_fields.contains_key(&site);
                for value in state
                    .values
                    .matching_mut(carries_task)
                    .chain(state.memory.matching_mut(carries_task))
                {
                    value.observe(site);
                }
                state.task_slots.remove(&site);
            }
        }
    }

    fn check_task_scope_escape(&mut self, registry: LocalId, state: &State) {
        let scope = self.context.body.local(registry).scope;
        for (index, value) in state.values.entries() {
            if !value.tasks.iter().any(|site| site.registry == registry) {
                continue;
            }
            let mut owner = Some(self.context.body.locals[index].scope);
            let mut contained = false;
            while let Some(candidate) = owner {
                if candidate == scope {
                    contained = true;
                    break;
                }
                owner = self.context.body.scopes[candidate.0 as usize].parent;
            }
            if !contained {
                self.finding(FindingKind::TaskEscape, None);
            }
        }
        if state
            .memory
            .iter()
            .any(|value| value.tasks.iter().any(|site| site.registry == registry))
        {
            self.finding(FindingKind::TaskEscape, None);
        }
    }
}

fn root_tasks(value: &Value) -> BTreeSet<TaskSlot> {
    value
        .task_paths
        .iter()
        .filter_map(|(site, paths)| paths.contains(&Vec::new()).then_some(*site))
        .collect()
}
