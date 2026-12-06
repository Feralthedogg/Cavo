use super::*;
#[path = "callable.rs"]
mod callable;
#[path = "call_outlives.rs"]
mod outlives;

fn inactive_input(input: &summary::Input, snapshot: &Snapshot) -> bool {
    if !snapshot.conditional_inputs {
        return false;
    }
    match &input.storage {
        summary::Storage::Parameter { parameter, path } => {
            let value = &snapshot.parameters[*parameter as usize];
            value.excludes_variant(path) || value.excludes_empty_element(path)
        }
        summary::Storage::Pointee {
            input: parent,
            path,
        } => {
            snapshot.inactive[*parent as usize]
                || snapshot.pointees[*parent as usize].excludes_variant(path)
                || snapshot.pointees[*parent as usize].excludes_empty_element(path)
        }
    }
}

struct Snapshot {
    conditional_inputs: bool,
    erased_receiver: bool,
    inactive: Vec<bool>,
    parameters: Vec<Value>,
    pointees: Vec<Value>,
    paths: Vec<(u32, Vec<Key>)>,
    values: Vec<Value>,
    targets: Vec<Resolved>,
    fallback: Loans,
    short_callback_parameters: BTreeSet<usize>,
}

struct Invocation<'a> {
    destination: &'a Place,
    exits: [BlockId; 3],
    targets: BTreeSet<hir::DefId>,
    arguments: Vec<Value>,
    unknown: bool,
    erased_receiver: bool,
}

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn call(
        &mut self,
        terminator: &Terminator,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let call = self.invocation(terminator, &mut state);
        if call.targets.len() == 1
            && !call.unknown
            && let Some(&role) = call
                .targets
                .first()
                .and_then(|definition| self.context.hir.contracts.intrinsics.get(definition))
        {
            return match role {
                role if crate::supervised::intrinsic(role) => self.supervised_operation(
                    role,
                    &call.arguments,
                    call.destination,
                    call.exits,
                    state,
                ),
                role if crate::task_local::intrinsic(role) => {
                    self.local_operation(role, &call.arguments, call.destination, call.exits, state)
                }
                crate::contracts::Intrinsic::TimeNow
                | crate::contracts::Intrinsic::TimeSleep
                | crate::contracts::Intrinsic::RwPause => {
                    let target = self.resolve(call.destination, &state);
                    self.store(&target, Value::default(), &mut state);
                    let mut next = vec![(call.exits[0], state.clone())];
                    if role != crate::contracts::Intrinsic::TimeNow {
                        next.push((call.exits[2], state));
                    }
                    next
                }
                crate::contracts::Intrinsic::SelectWait => {
                    self.select_operation(&call.arguments, call.destination, call.exits, state)
                }
                role if crate::channel::intrinsic(role) => self.channel_operation(
                    role,
                    &call.arguments,
                    call.destination,
                    call.exits,
                    state,
                ),
                role if crate::locks::intrinsic(role) => {
                    self.lock_operation(role, &call.arguments, call.destination, call.exits, state)
                }
                role if crate::shared::intrinsic(role) => self.shared_operation(
                    role,
                    &call.arguments,
                    call.destination,
                    call.exits,
                    state,
                ),
                crate::contracts::Intrinsic::StrFromUtf8 => {
                    self.utf8_operation(&call.arguments, call.destination, call.exits, state)
                }
                crate::contracts::Intrinsic::SliceSplitMut
                | crate::contracts::Intrinsic::SliceDisjointMut => self.split_operation(
                    &call.arguments[0],
                    call.destination,
                    call.exits[0],
                    role == crate::contracts::Intrinsic::SliceDisjointMut,
                    state,
                ),
                crate::contracts::Intrinsic::SliceRange => {
                    self.range_operation(&call.arguments[0], call.destination, call.exits[0], state)
                }
                crate::contracts::Intrinsic::Panic => vec![(call.exits[1], state)],
                crate::contracts::Intrinsic::Assert => {
                    vec![(call.exits[0], state.clone()), (call.exits[1], state)]
                }
                crate::contracts::Intrinsic::IoWrite
                | crate::contracts::Intrinsic::IoWriteInteger
                | crate::contracts::Intrinsic::IoWriteBytes
                | crate::contracts::Intrinsic::IoWriteFormat
                | crate::contracts::Intrinsic::IoWriteStyled => {
                    self.io_operation(role, &call.arguments, call.destination, call.exits, state)
                }
                role if crate::sys_io::intrinsic(role) => self.sys_io_operation(
                    role,
                    &call.arguments,
                    call.destination,
                    call.exits,
                    state,
                ),
                crate::contracts::Intrinsic::TaskJoin
                | crate::contracts::Intrinsic::TaskIgnore
                | crate::contracts::Intrinsic::TaskCancel => {
                    self.task_operation(role, &call.arguments, call.destination, call.exits, state)
                }
                _ => self.memory_intrinsic(
                    role,
                    &call.arguments,
                    call.destination,
                    call.exits[0],
                    state,
                ),
            };
        }
        if call.targets.is_empty() || call.unknown {
            if self.context.sites.signatures[self.point.block.0 as usize].is_some() {
                return self.signature_call(&call, state);
            }
            return self.unknown_call(&call, state);
        }
        self.known_call(&call, state)
    }

    fn known_call(&mut self, call: &Invocation<'_>, state: State) -> Vec<(BlockId, State)> {
        let mut edges = Vec::new();
        for &definition in &call.targets {
            let summaries = self.context.summaries;
            let summary = if call.erased_receiver {
                summaries.inferred(definition)
            } else {
                summaries.for_call(definition, self.context.hir)
            };
            let Some(summary) = summary else {
                edges.extend(self.unknown_call(call, state.clone()));
                continue;
            };
            for &assumption in &summary.assumptions {
                self.reporter.assumption(assumption);
            }
            if summary.coverage_gap().is_some() {
                edges.extend(self.unknown_call(call, state.clone()));
                continue;
            }
            if !summary.complete {
                self.gap(GapKind::CallReferenceEffects);
                if summary.normal.is_none() && summary.panic.is_none() && summary.cancel.is_none() {
                    edges.extend(self.unknown_call(call, state.clone()));
                    continue;
                }
            }
            let frame = self.context.summaries.frames[definition.0 as usize]
                .as_ref()
                .unwrap();
            let mut snapshot = self.snapshot(definition, frame, &call.arguments, &state);
            if call.erased_receiver {
                if !frame
                    .inputs
                    .first()
                    .is_some_and(|first| first.parameter == 0 && first.path.is_empty())
                {
                    edges.extend(self.unknown_call(call, state.clone()));
                    continue;
                }
                snapshot.erased_receiver = true;
                // The concrete fields of an erased owner carry no storage origins.
                // Replay the method against its whole receiver, using no field values.
                snapshot.pointees[0] = Value::default();
            }
            self.static_inputs(frame, &snapshot, &state);
            self.call_accesses(summary, &snapshot, &state);
            for (index, outcome) in [&summary.normal, &summary.panic, &summary.cancel]
                .into_iter()
                .enumerate()
            {
                if let Some(outcome) = outcome {
                    let next = self.apply_outcome(
                        definition,
                        index,
                        outcome,
                        &snapshot,
                        call.destination,
                        state.clone(),
                    );
                    edges.push((call.exits[index], next));
                }
            }
        }
        edges
    }

    fn invocation<'t>(&mut self, terminator: &'t Terminator, state: &mut State) -> Invocation<'t> {
        match terminator {
            Terminator::Call {
                callee,
                arguments,
                parameter_types,
                destination,
                normal,
                panic,
                cancel,
                ..
            } => {
                let function = self.consume(callee, state);
                let arguments = self.consume_arguments(arguments, parameter_types, state);
                Invocation {
                    destination,
                    exits: [*normal, *panic, *cancel],
                    targets: function.functions,
                    arguments,
                    unknown: function.unknown,
                    erased_receiver: false,
                }
            }
            Terminator::DynCall {
                receiver,
                trait_method,
                arguments,
                parameter_types,
                destination,
                normal,
                panic,
                cancel,
                ..
            } => {
                let (receiver, targets, erased_receiver) =
                    self.dynamic_receiver(receiver, *trait_method, state);
                let unknown = receiver.unknown || !erased_receiver && receiver.vtables.is_empty();
                let mut values = vec![receiver];
                values.extend(self.consume_arguments(arguments, parameter_types, state));
                Invocation {
                    destination,
                    exits: [*normal, *panic, *cancel],
                    targets,
                    arguments: values,
                    unknown,
                    erased_receiver,
                }
            }
            _ => unreachable!("call terminator"),
        }
    }

    fn dynamic_receiver(
        &mut self,
        receiver: &Operand,
        method: hir::DefId,
        state: &mut State,
    ) -> (Value, BTreeSet<hir::DefId>, bool) {
        let receiver = self.consume(receiver, state);
        if let Some(principal) = self.owned_receiver(&receiver, state) {
            let targets = self
                .context
                .hir
                .vtables
                .iter()
                .filter(|table| table.owned && table.trait_ref.definition == principal)
                .flat_map(|table| &table.slots)
                .filter(|slot| {
                    slot.declaration == method
                        && self
                            .context
                            .summaries
                            .inferred(slot.implementation)
                            .is_some()
                })
                .map(|slot| slot.implementation)
                .collect();
            return (receiver, targets, true);
        }
        let targets = if self.context.hir.modular.functions.contains_key(&method) {
            BTreeSet::from([method])
        } else {
            receiver
                .vtables
                .iter()
                .flat_map(|&vtable| &self.context.hir.vtables[vtable as usize].slots)
                .filter(|slot| slot.declaration == method)
                .map(|slot| slot.implementation)
                .collect()
        };
        if let Ty::Function { parameters, .. } = self
            .context
            .hir
            .types
            .get(self.context.hir.definitions[method].ty)
            && let Some(&ty) = parameters.first()
        {
            self.static_constraints(&receiver, ty, state, 0);
        }
        (receiver, targets, false)
    }

    fn owned_receiver(&self, receiver: &Value, state: &State) -> Option<hir::DefId> {
        let target = self.value_target(receiver, state);
        if target.unknown {
            return None;
        }
        let mut principal = None;
        for mut location in target.locations {
            if location.path.pop() != Some(Key::Owned) {
                return None;
            }
            let program = self.context.hir;
            let inner = crate::owned::dynamic_element(program, self.location_type(&location))?;
            let Ty::Dynamic {
                trait_definition, ..
            } = program.types.get(inner)
            else {
                return None;
            };
            if principal.is_some_and(|previous| previous != *trait_definition) {
                return None;
            }
            principal = Some(*trait_definition);
        }
        principal
    }

    fn consume_arguments(
        &mut self,
        arguments: &[Operand],
        types: &[TyId],
        state: &mut State,
    ) -> Vec<Value> {
        arguments
            .iter()
            .zip(types)
            .map(|(argument, &ty)| {
                let value = self.consume(argument, state);
                self.static_constraints(&value, ty, state, 0);
                value
            })
            .collect()
    }

    fn static_constraints(&mut self, value: &Value, ty: TyId, state: &State, depth: usize) {
        if depth >= 64 {
            self.gap(GapKind::ResourceLimit);
            return;
        }
        match self.context.hir.types.get(ty) {
            Ty::Reference { region, inner, .. } => {
                if *region == crate::types::Region::Static
                    || matches!(region, crate::types::Region::Named { owner, .. } if *owner == self.context.body.definition)
                {
                    self.check_region(value, *region, state);
                }
                if self.context.properties.get(*inner).references
                    && !matches!(
                        self.context.hir.types.get(*inner),
                        Ty::Parameter { .. } | Ty::Dynamic { .. } | Ty::Str
                    )
                {
                    let target = self.value_target(value, state);
                    let value = self.read_value(&target, *inner, state);
                    self.static_constraints(&value, *inner, state, depth + 1);
                }
            }
            _ => {
                if let Some(children) =
                    summary::children(ty, self.context.hir, self.context.properties)
                {
                    for (path, ty) in children {
                        self.static_constraints(&value.project(&path), ty, state, depth + 1);
                    }
                }
            }
        }
    }

    fn static_inputs(&mut self, frame: &summary::Frame, snapshot: &Snapshot, state: &State) {
        self.check_lifetime_preconditions(frame, snapshot, state);
        for (index, input) in frame.inputs.iter().enumerate() {
            if input.region == crate::types::Region::Static {
                self.check_region(&snapshot.values[index], crate::types::Region::Static, state);
            }
        }
    }

    fn snapshot(
        &mut self,
        definition: hir::DefId,
        frame: &summary::Frame,
        arguments: &[Value],
        state: &State,
    ) -> Snapshot {
        // Certified modular imports were verified by the same Cavo MIR checker
        // before their bodies were stripped, unlike foreign/external summaries.
        let conditional = self.context.hir.definitions[definition]
            .foreign_abi
            .is_none()
            && (self
                .context
                .hir
                .functions
                .iter()
                .any(|body| body.definition == definition)
                || self.context.hir.modular.imported.contains_key(&definition));
        let fallback = self.return_fallback(definition, arguments, state);
        let mut snapshot = self.snapshot_frame(frame, arguments, state, fallback, conditional);
        snapshot.short_callback_parameters =
            self.short_callback_parameters(definition, conditional);
        snapshot
    }

    fn short_callback_parameters(
        &self,
        definition: hir::DefId,
        checked_body: bool,
    ) -> BTreeSet<usize> {
        let hir = self.context.hir;
        if let Some(bound) = hir.modular.callables.get(&definition) {
            let Ty::Function { parameters, .. } = hir.types.get(bound.open_signature) else {
                return BTreeSet::new();
            };
            return if bound.kind == hir::ClosureKind::FnMut {
                self.short_inputs(parameters, &BTreeSet::new(), &[])
            } else {
                BTreeSet::new()
            };
        }
        self.short_signature_inputs(definition, checked_body)
    }

    fn short_signature_inputs(
        &self,
        definition: hir::DefId,
        checked_body: bool,
    ) -> BTreeSet<usize> {
        let hir = self.context.hir;
        let ty = hir.definitions[definition].ty;
        let Ty::Function {
            parameters,
            effects,
            ..
        } = hir.types.get(ty)
        else {
            return BTreeSet::new();
        };
        let Some((&first, rest)) = parameters.split_first() else {
            return BTreeSet::new();
        };
        let Ty::Reference {
            inner,
            mutable: true,
            ..
        } = hir.types.get(first)
        else {
            return BTreeSet::new();
        };
        let trait_signature = matches!(hir.types.get(*inner), Ty::Parameter { owner, index: 0 } if *owner == definition)
            && hir.traits.iter().any(|item| {
                item.methods
                    .iter()
                    .any(|method| method.definition == definition)
            });
        let Some(regions) = (checked_body || trait_signature)
            .then(|| hir.types.regions_in(first))
            .flatten()
        else {
            return BTreeSet::new();
        };
        // Each independently elided input is universally callable with a
        // lifetime shorter than the fixed Self type. No part of an origin-free
        // referent can provide a longer-lived reference to store in Self.
        self.short_inputs(rest, &regions, &effects.requires_outlives)
    }

    fn short_inputs(
        &self,
        parameters: &[TyId],
        receiver_regions: &BTreeSet<crate::types::Region>,
        relations: &[(crate::types::Region, crate::types::Region)],
    ) -> BTreeSet<usize> {
        let hir = self.context.hir;
        parameters
            .iter()
            .enumerate()
            .filter_map(|(index, &ty)| match hir.types.get(ty) {
                Ty::Reference {
                    region: region @ crate::types::Region::Infer(_),
                    inner,
                    ..
                } if !self.context.properties.carries_origins(*inner)
                    && !receiver_regions.contains(region)
                    && relations
                        .iter()
                        .all(|(longer, shorter)| longer != region && shorter != region) =>
                {
                    Some(index + 1)
                }
                _ => None,
            })
            .collect()
    }

    fn snapshot_frame(
        &mut self,
        frame: &summary::Frame,
        arguments: &[Value],
        state: &State,
        fallback: Loans,
        conditional_inputs: bool,
    ) -> Snapshot {
        let mut snapshot = Snapshot {
            conditional_inputs,
            erased_receiver: false,
            inactive: Vec::with_capacity(frame.inputs.len()),
            parameters: arguments.to_vec(),
            pointees: Vec::with_capacity(frame.inputs.len()),
            paths: Vec::with_capacity(frame.inputs.len()),
            values: Vec::with_capacity(frame.inputs.len()),
            targets: Vec::with_capacity(frame.inputs.len()),
            fallback,
            short_callback_parameters: BTreeSet::new(),
        };
        for input in &frame.inputs {
            self.snapshot_input(input, &mut snapshot, state);
        }
        snapshot
    }

    fn snapshot_input(&mut self, input: &summary::Input, snapshot: &mut Snapshot, state: &State) {
        let task_scope = crate::tasks::task_arguments(self.context.hir, input.ty).is_some();
        let mut path = input.path.clone();
        if !task_scope {
            path.push(Key::Deref);
        }
        snapshot.paths.push((input.parameter, path));
        let inactive = inactive_input(input, snapshot);
        snapshot.inactive.push(inactive);
        if inactive {
            // A verified callee can reach this payload only after its variant
            // check. An absent payload has no reference capability to demand.
            snapshot.pointees.push(Value::default());
            snapshot.values.push(Value::default());
            snapshot.targets.push(Resolved::default());
            return;
        }
        let (value, inherited) = self.input_value(input, snapshot, state);
        let component = if task_scope {
            Value {
                fields: value
                    .fields
                    .get(&Vec::new())
                    .map(|loans| BTreeMap::from([(Vec::new(), loans.clone())]))
                    .unwrap_or_default(),
                unknown: value.unknown,
                ..Value::default()
            }
        } else {
            value.clone()
        };
        let mut target = self.value_target(&component, state);
        // Access to a nested capability is delegated through its outer
        // reference as well. A shared outer reference stays read-only.
        target.via.extend(inherited.via);
        target.permissions.extend(inherited.permissions);
        let inner = match self.context.hir.types.get(input.ty) {
            Ty::Reference { inner, .. } => *inner,
            _ => TyId::ERROR,
        };
        snapshot.pointees.push(if task_scope {
            value
        } else {
            self.read_value(&target, inner, state)
        });
        snapshot.values.push(component);
        snapshot.targets.push(target);
    }

    fn input_value(
        &mut self,
        input: &summary::Input,
        snapshot: &Snapshot,
        state: &State,
    ) -> (Value, Resolved) {
        match &input.storage {
            summary::Storage::Parameter { parameter, path } => (
                snapshot.parameters[*parameter as usize].project(path),
                Resolved::default(),
            ),
            summary::Storage::Pointee {
                input: parent,
                path,
            } => {
                let mut target = snapshot.targets[*parent as usize].clone();
                for &step in path {
                    target.project(step);
                }
                (self.read_value(&target, input.ty, state), target)
            }
        }
    }

    fn return_fallback(
        &mut self,
        definition: hir::DefId,
        arguments: &[Value],
        state: &State,
    ) -> Loans {
        let Ty::Function {
            parameters, result, ..
        } = self
            .context
            .hir
            .types
            .get(self.context.hir.definitions[definition].ty)
        else {
            return arguments.iter().flat_map(Value::loans).collect();
        };
        let Some(opaque) = self.opaque_result_parameters(*result) else {
            return arguments.iter().flat_map(Value::loans).collect();
        };
        let mut loans = Loans::new();
        for (&ty, value) in parameters.iter().zip(arguments) {
            loans.extend(self.opaque_argument_loans(ty, value, &opaque, state, 0));
        }
        loans
    }

    pub(super) fn spawned_result(
        &mut self,
        terminator: &Terminator,
        arguments: &[Value],
        state: &mut State,
    ) -> Value {
        let Terminator::Spawn {
            child_result,
            callee,
            ..
        } = terminator
        else {
            unreachable!("spawn result transfer");
        };
        if !self.context.properties.carries_origins(*child_result) {
            return Value::default();
        }
        let Operand::Function { definition, .. } = callee else {
            return Value::unknown();
        };
        let Some(summary) = self
            .context
            .summaries
            .for_call(*definition, self.context.hir)
        else {
            return Value::unknown();
        };
        let Some(outcome) = &summary.normal else {
            return Value::default();
        };
        let Some(frame) = &self.context.summaries.frames[definition.0 as usize] else {
            return Value::unknown();
        };
        let snapshot = self.snapshot(*definition, frame, arguments, state);
        let slots = self.context.sites.calls[self.point.block.0 as usize]
            .get(definition)
            .map(|exits| exits[0].as_slice())
            .unwrap_or(&[]);
        if slots.len() < outcome.loans.len() {
            self.gap(GapKind::CallReferenceEffects);
            return Value::unknown();
        }
        self.fresh_loans(&outcome.loans, slots, &snapshot, state);
        let mut returned = instantiate(
            &outcome.returned,
            &snapshot,
            slots,
            self.context.sites.static_loan,
        );
        returned.unknown |= !summary.complete || outcome.unmodeled;
        returned
    }

    pub(super) fn invalidate_captures(&self, captures: &Value, state: &mut State) {
        let values: Vec<_> = captures.loans().into_iter().map(Value::loan).collect();
        self.clobber_inputs(&values, state);
    }

    fn opaque_result_parameters(&mut self, result: TyId) -> Option<HashSet<TyId>> {
        let mut parameters = HashSet::new();
        let mut pending = vec![result];
        let mut visited = HashSet::new();
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) || !self.context.properties.get(ty).references {
                continue;
            }
            if visited.len() > 128 {
                self.gap(GapKind::ResourceLimit);
                return None;
            }
            if matches!(self.context.hir.types.get(ty), Ty::Parameter { .. }) {
                parameters.insert(ty);
            } else {
                // A concrete reference can point at an entire argument. For
                // opaque values, trace the contained value rather than the
                // borrow used to reach an enclosing closure environment.
                pending.extend(
                    summary::children(ty, self.context.hir, self.context.properties)?
                        .into_iter()
                        .map(|(_, ty)| ty),
                );
            }
        }
        Some(parameters)
    }

    fn opaque_argument_loans(
        &mut self,
        ty: TyId,
        value: &Value,
        parameters: &HashSet<TyId>,
        state: &State,
        depth: usize,
    ) -> Loans {
        if parameters.contains(&ty) {
            return value.loans();
        }
        if depth >= 64 {
            self.gap(GapKind::ResourceLimit);
            return value.loans();
        }
        if !self.context.properties.get(ty).references {
            return Loans::new();
        }
        if let Ty::Reference { inner, .. } = self.context.hir.types.get(ty) {
            let target = self.value_target(value, state);
            let value = self.read_value(&target, *inner, state);
            return self.opaque_argument_loans(*inner, &value, parameters, state, depth + 1);
        }
        let mut loans = Loans::new();
        let Some(children) = summary::children(ty, self.context.hir, self.context.properties)
        else {
            // An opaque U can supply T through a trait method. Without a
            // structural shape, retain its known origins conservatively.
            return value.loans();
        };
        for (path, child) in children {
            loans.extend(self.opaque_argument_loans(
                child,
                &value.project(&path),
                parameters,
                state,
                depth + 1,
            ));
        }
        loans
    }

    pub(super) fn value_target(&self, value: &Value, state: &State) -> Resolved {
        let mut resolved = Resolved {
            unknown: value.unknown,
            ..Resolved::default()
        };
        for loan in value.loans() {
            let state = &state.loans[loan.0 as usize];
            resolved.via.insert(loan);
            resolved.via.extend(&state.parents);
            resolved.permissions.insert(loan);
            resolved.locations.extend(state.targets.iter().cloned());
            resolved.unknown |= state.unknown;
        }
        resolved.unknown |= resolved.locations.is_empty();
        resolved
    }

    fn call_accesses(
        &mut self,
        summary: &summary::FunctionSummary,
        snapshot: &Snapshot,
        state: &State,
    ) {
        for access in &summary.accesses {
            let target = footprint(&access.target, snapshot);
            self.check(
                &target,
                if access.write {
                    Access::Write
                } else {
                    Access::Read
                },
                state,
            );
        }
    }

    fn apply_outcome(
        &mut self,
        definition: hir::DefId,
        index: usize,
        outcome: &summary::Outcome,
        snapshot: &Snapshot,
        destination: &Place,
        state: State,
    ) -> State {
        let slots = self.context.sites.calls[self.point.block.0 as usize]
            .get(&definition)
            .map(|sites| sites[index].as_slice())
            .unwrap_or(&[]);
        self.apply_exit(
            outcome,
            snapshot,
            slots,
            (index == 0).then_some(destination),
            state,
        )
    }

    fn apply_exit(
        &mut self,
        outcome: &summary::Outcome,
        snapshot: &Snapshot,
        slots: &[LoanId],
        destination: Option<&Place>,
        mut state: State,
    ) -> State {
        if outcome.unmodeled {
            self.gap(GapKind::CallReferenceEffects);
        }
        if slots.len() < outcome.loans.len() {
            self.gap(GapKind::CallReferenceEffects);
            return if let Some(destination) = destination {
                self.clobber_return(destination, state)
            } else {
                state
            };
        }
        self.fresh_loans(&outcome.loans, slots, snapshot, &mut state);
        self.apply_writes(&outcome.writes, snapshot, slots, &mut state);
        for origin in &outcome.observed_tasks {
            self.observe_task(&parameter_value(origin, snapshot), &mut state);
        }
        if let Some(destination) = destination {
            let mut value = instantiate(
                &outcome.returned,
                snapshot,
                slots,
                self.context.sites.static_loan,
            );
            if value.unknown
                && self
                    .context
                    .properties
                    .get(self.place_type(destination))
                    .references
            {
                value
                    .fields
                    .entry(Vec::new())
                    .or_default()
                    .extend(&snapshot.fallback);
            }
            let target = self.resolve(destination, &state);
            self.check(&target, Access::Write, &state);
            self.store(&target, value, &mut state);
        }
        state
    }

    fn apply_writes(
        &mut self,
        writes: &[summary::Write],
        snapshot: &Snapshot,
        slots: &[LoanId],
        state: &mut State,
    ) {
        // Read every source from the entry snapshot before any store is applied.
        // This is required for swaps and aliases among reference-valued cells.
        let writes: Vec<_> = writes
            .iter()
            .filter(|write| !(snapshot.erased_receiver && write.target.input == 0))
            .map(|write| {
                let target = footprint(&write.target, snapshot);
                let mut value = instantiate(
                    &write.value,
                    snapshot,
                    slots,
                    self.context.sites.static_loan,
                );
                if value.unknown
                    && target.locations.iter().any(|location| {
                        self.context
                            .properties
                            .get(self.location_type(location))
                            .references
                    })
                {
                    let receiver = write.target.input == 0 && write.target.path.is_empty();
                    let arguments =
                        snapshot
                            .parameters
                            .iter()
                            .enumerate()
                            .filter_map(|(index, value)| {
                                (!receiver || !snapshot.short_callback_parameters.contains(&index))
                                    .then_some(value)
                            });
                    let fallback = self.storable_loans(arguments, &target, state);
                    if !fallback.is_empty() {
                        value.fields.entry(Vec::new()).or_default().extend(fallback);
                    }
                }
                (target, write.definite, value)
            })
            .collect();
        for (target, definite, value) in writes {
            let update = if definite {
                Update::Strong
            } else {
                Update::Weak
            };
            self.store_with_update(&target, value, state, update);
        }
    }

    fn fresh_loans(
        &mut self,
        loans: &[summary::FreshLoan],
        slots: &[LoanId],
        snapshot: &Snapshot,
        state: &mut State,
    ) {
        for (index, loan) in loans.iter().enumerate() {
            let mut origin = LoanState {
                unknown: loan.unknown,
                ..LoanState::default()
            };
            for target in &loan.targets {
                let target = footprint(target, snapshot);
                for location in &target.locations {
                    if let Some(value) = location.stored(state) {
                        origin.parents.extend(value.loans());
                    }
                }
                origin.unknown |= target.unknown;
                origin.targets.extend(target.locations);
                origin.parents.extend(target.via);
            }
            for parent in &loan.parents {
                origin.parents.extend(origin_loans(
                    *parent,
                    snapshot,
                    slots,
                    self.context.sites.static_loan,
                ));
            }
            self.install_loan(slots[index], origin, state);
        }
    }

    fn unknown_call(&mut self, call: &Invocation<'_>, mut state: State) -> Vec<(BlockId, State)> {
        self.gap(GapKind::CallReferenceEffects);
        self.clobber_inputs(&call.arguments, &mut state);
        let failure = state.clone();
        let mut normal_state = self.clobber_return(call.destination, state);
        if self
            .context
            .properties
            .get(self.place_type(call.destination))
            .references
        {
            let target = self.resolve(call.destination, &normal_state);
            let mut value = Value::unknown();
            value.fields.insert(
                Vec::new(),
                call.arguments.iter().flat_map(Value::loans).collect(),
            );
            self.store(&target, value, &mut normal_state);
        }
        vec![
            (call.exits[0], normal_state),
            (call.exits[1], failure.clone()),
            (call.exits[2], failure),
        ]
    }

    fn clobber_inputs(&self, arguments: &[Value], state: &mut State) {
        for value in arguments {
            let target = self.value_target(value, state);
            let interior = target.locations.iter().any(|location| {
                summary::signature::contains_origin_cell(
                    self.location_type(location),
                    self.context.hir,
                    self.context.properties,
                )
            });
            if !target.unknown
                && !interior
                && target
                    .permissions
                    .iter()
                    .any(|loan| !self.context.loans[loan.0 as usize].mutable)
            {
                continue;
            }
            for location in target.locations {
                let references = self
                    .context
                    .properties
                    .get(self.location_type(&location))
                    .references;
                let stored = self.storable_loans(
                    arguments.iter(),
                    &Resolved {
                        locations: Locations::from([location.clone()]),
                        ..Resolved::default()
                    },
                    state,
                );
                let value = match location.root {
                    Root::Local(local) => &mut state.values[local as usize],
                    Root::External(input) => &mut state.memory[input as usize],
                    Root::Static => continue,
                };
                value.unknown = true;
                value.parameters.clear();
                value.functions.clear();
                value.vtables.clear();
                if references {
                    value.fields.entry(Vec::new()).or_default().extend(stored);
                }
            }
        }
    }

    pub(super) fn location_type(&self, location: &Location) -> TyId {
        let mut ty = match location.root {
            Root::Local(local) => self.context.body.locals[local as usize].ty,
            Root::External(input) => {
                let frame = self.context.summaries.frames[self.context.body.definition.0 as usize]
                    .as_ref()
                    .expect("body frame");
                match self.context.hir.types.get(frame.inputs[input as usize].ty) {
                    Ty::Reference { inner, .. } => *inner,
                    _ if crate::tasks::task_arguments(
                        self.context.hir,
                        frame.inputs[input as usize].ty,
                    )
                    .is_some() =>
                    {
                        frame.inputs[input as usize].ty
                    }
                    _ => TyId::ERROR,
                }
            }
            Root::Static => return TyId::ERROR,
        };
        let mut variant = None;
        for step in &location.path {
            ty = match step {
                Key::Split { .. } | Key::Window => continue,
                Key::Owned => {
                    crate::shared::logical_element(self.context.hir, ty).unwrap_or(TyId::ERROR)
                }
                Key::TaskResult => crate::tasks::task_arguments(self.context.hir, ty)
                    .map_or(TyId::ERROR, |(_, result)| result),
                Key::Variant(id) => {
                    variant = Some(*id);
                    ty
                }
                Key::Deref => match self.context.hir.types.get(ty) {
                    Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                    _ => TyId::ERROR,
                },
                Key::Element | Key::Index(_) => {
                    crate::vector::sequence_element(self.context.hir, ty).unwrap_or(TyId::ERROR)
                }
                Key::Field(field) => {
                    let fields = if let Some(id) = variant.take() {
                        self.context.properties.variant_fields(ty, id)
                    } else {
                        self.context.properties.fields(ty)
                    };
                    fields
                        .and_then(|f| f.get(*field as usize))
                        .copied()
                        .unwrap_or(TyId::ERROR)
                }
            };
        }
        ty
    }

    fn storable_loans<'a>(
        &self,
        arguments: impl Iterator<Item = &'a Value>,
        target: &Resolved,
        state: &State,
    ) -> Loans {
        arguments
            .flat_map(Value::loans)
            .filter(|loan| {
                // Safe code cannot store the exclusive receiver loan into its own
                // referent. Keep other origins, including references inside it.
                !state.loans[loan.0 as usize].targets.iter().any(|source| {
                    target
                        .locations
                        .iter()
                        .any(|destination| self.overlap(source, destination, state))
                })
            })
            .collect()
    }

    fn clobber_return(&mut self, destination: &Place, mut state: State) -> State {
        let target = self.resolve(destination, &state);
        self.check(&target, Access::Write, &state);
        let value = if self
            .context
            .properties
            .get(self.place_type(destination))
            .references
        {
            Value::unknown()
        } else {
            Value::default()
        };
        self.store(&target, value, &mut state);
        state
    }
}

fn footprint(footprint: &summary::Footprint, snapshot: &Snapshot) -> Resolved {
    let mut target = snapshot.targets[footprint.input as usize].clone();
    if !(snapshot.erased_receiver && footprint.input == 0) {
        for &step in &footprint.path {
            target.project(step);
        }
    }
    target
}

fn origin_loans(
    origin: summary::Origin,
    snapshot: &Snapshot,
    slots: &[LoanId],
    static_loan: Option<LoanId>,
) -> Loans {
    match origin {
        summary::Origin::Input(input) => snapshot.values[input as usize].loans(),
        summary::Origin::Fresh(index) => Loans::from([slots[index as usize]]),
        summary::Origin::Static => Loans::from([static_loan.expect("summary static site")]),
    }
}

fn instantiate(
    template: &summary::Value,
    snapshot: &Snapshot,
    slots: &[LoanId],
    static_loan: Option<LoanId>,
) -> Value {
    let mut value = Value {
        empty_sequences: template.empty_sequences.clone(),
        unknown: template.unknown,
        functions: template.functions.clone(),
        vtables: template.vtables.clone(),
        ..Value::default()
    };
    for (path, parameters) in &template.parameters {
        for parameter in parameters {
            value.insert(path, parameter_value(parameter, snapshot));
        }
    }
    for (path, origins) in &template.fields {
        for &origin in origins {
            value
                .fields
                .entry(path.clone())
                .or_default()
                .extend(origin_loans(origin, snapshot, slots, static_loan));
            if let summary::Origin::Input(input) = origin {
                value.unknown |= snapshot.values[input as usize].unknown;
                value
                    .vtables
                    .extend(&snapshot.values[input as usize].vtables);
            }
        }
    }
    value
}

fn parameter_value(source: &summary::ParameterOrigin, snapshot: &Snapshot) -> Value {
    let input = snapshot
        .paths
        .iter()
        .enumerate()
        .filter(|(_, (parameter, prefix))| {
            *parameter == source.parameter && source.path.starts_with(prefix)
        })
        .max_by_key(|(_, (_, prefix))| prefix.len());
    if let Some((index, (_, prefix))) = input {
        return snapshot.pointees[index].project(&source.path[prefix.len()..]);
    }
    if source.path.contains(&Key::Deref) {
        return Value::unknown();
    }
    snapshot
        .parameters
        .get(source.parameter as usize)
        .map(|value| value.project(&source.path))
        .unwrap_or_else(Value::unknown)
}

#[cfg(test)]
mod variant_tests {
    use super::*;

    #[test]
    fn an_external_summary_does_not_inherit_source_variant_control_proofs() {
        let input = summary::Input {
            parameter: 0,
            path: vec![Key::Variant(hir::DefId(2))],
            storage: summary::Storage::Parameter {
                parameter: 0,
                path: vec![Key::Variant(hir::DefId(2))],
            },
            ty: TyId::BOOL,
            region: crate::types::Region::Static,
            mutable: false,
        };
        let mut snapshot = Snapshot {
            conditional_inputs: false,
            erased_receiver: false,
            inactive: Vec::new(),
            parameters: vec![Value {
                variants: BTreeMap::from([(Vec::new(), hir::DefId(1))]),
                ..Value::default()
            }],
            pointees: Vec::new(),
            paths: Vec::new(),
            values: Vec::new(),
            targets: Vec::new(),
            fallback: Loans::new(),
            short_callback_parameters: BTreeSet::new(),
        };
        assert!(!inactive_input(&input, &snapshot));
        snapshot.conditional_inputs = true;
        assert!(inactive_input(&input, &snapshot));
    }
}
