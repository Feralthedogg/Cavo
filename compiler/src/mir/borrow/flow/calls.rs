use super::*;
use std::borrow::Cow;
#[path = "callable.rs"]
mod callable;
#[path = "call_outlives.rs"]
mod outlives;

fn inactive_input(input: &summary::Input, snapshot: &Snapshot<'_>) -> bool {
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
            let parent = &snapshot.inputs[*parent as usize];
            parent.inactive
                || parent.pointee.as_ref().is_some_and(|value| {
                    value.excludes_variant(path) || value.excludes_empty_element(path)
                })
        }
    }
}

struct Snapshot<'a> {
    conditional_inputs: bool,
    erased_receiver: bool,
    parameters: &'a [Value],
    inputs: Vec<InputSnapshot<'a>>,
    fallback: Loans,
    short_callback_parameters: BTreeSet<usize>,
}

struct InputSnapshot<'a> {
    input: &'a summary::Input,
    dereferenced: bool,
    inactive: bool,
    capability: Value,
    pointee: Option<Value>,
    target: Resolved,
}

impl InputSnapshot<'_> {
    fn remaining_path<'p>(&self, source: &'p summary::ParameterOrigin) -> Option<&'p [Key]> {
        if self.input.parameter != source.parameter {
            return None;
        }
        let path = source.path.strip_prefix(self.input.path.as_slice())?;
        if self.dereferenced {
            path.strip_prefix(&[Key::Deref])
        } else {
            Some(path)
        }
    }
}

fn snapshot_needs_pointees(summary: &summary::FunctionSummary, frame: &summary::Frame) -> bool {
    if !summary.complete
        || frame
            .inputs
            .iter()
            .any(|input| matches!(input.storage, summary::Storage::Pointee { .. }))
    {
        return true;
    }
    // Footprints and lifetime checks use the referent address and capability.
    // Only forwarded parameter values can consume the saved pointee contents.
    let dereferences = |origin: &summary::ParameterOrigin| origin.path.contains(&Key::Deref);
    let reads_value =
        |value: &summary::Value| value.parameters.values().flatten().any(dereferences);
    [&summary.normal, &summary.panic, &summary.cancel]
        .into_iter()
        .flatten()
        .any(|outcome| {
            reads_value(&outcome.returned)
                || outcome.writes.iter().any(|write| reads_value(&write.value))
                || outcome.observed_tasks.iter().any(dereferences)
        })
}

fn scoped_write_outcomes(
    summary: &summary::FunctionSummary,
) -> Option<impl Iterator<Item = &summary::Write> + Clone> {
    let outcomes = [&summary.normal, &summary.panic, &summary.cancel]
        .into_iter()
        .flatten();
    // Fresh loans describe one particular exit. Keep the capture-based
    // fallback when writes would need to replay different loan sets.
    if !summary.complete
        || outcomes.clone().any(|outcome| {
            outcome.unmodeled || (!outcome.writes.is_empty() && !outcome.loans.is_empty())
        })
    {
        return None;
    }
    Some(outcomes.flat_map(|outcome| &outcome.writes))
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
        let unknown = call.targets.is_empty() || call.unknown;
        if let Some(site) = &self.context.sites.signatures[self.point.block.0 as usize]
            && (site.direct || unknown)
        {
            return self.signature_call(site, &call, state);
        }
        if unknown {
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
                self.gap_with_deferral(
                    GapKind::CallReferenceEffects,
                    summary.deferred_to_specialization,
                );
                if summary.normal.is_none() && summary.panic.is_none() && summary.cancel.is_none() {
                    edges.extend(self.unknown_call(call, state.clone()));
                    continue;
                }
            }
            let frame = self.context.summaries.frames[definition.0 as usize]
                .as_ref()
                .unwrap();
            let mut snapshot = self.snapshot(Some(summary), frame, &call.arguments, &state);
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
                snapshot.inputs[0].pointee = Some(Value::default());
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

    pub(super) fn consume_arguments(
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

    fn static_inputs(&mut self, frame: &summary::Frame, snapshot: &Snapshot<'_>, state: &State) {
        self.check_lifetime_preconditions(frame, snapshot, state);
        self.check_shared_payload_lifetimes(frame, snapshot, state);
        for (index, input) in frame.inputs.iter().enumerate() {
            if input.region == crate::types::Region::Static {
                self.check_region(
                    &snapshot.inputs[index].capability,
                    crate::types::Region::Static,
                    state,
                );
            }
        }
    }

    fn snapshot<'a>(
        &mut self,
        summary: Option<&summary::FunctionSummary>,
        frame: &'a summary::Frame,
        arguments: &'a [Value],
        state: &State,
    ) -> Snapshot<'a> {
        let conditional = summary.is_some_and(|summary| {
            self.context
                .summaries
                .supports_conditional_inputs(summary.definition)
        });
        // Reading opaque argument storage is unnecessary when the result
        // cannot carry any reference origins.
        let fallback = match summary {
            None => arguments.iter().flat_map(Value::loans).collect(),
            Some(_) if frame.result.is_complete() && frame.result.paths.is_empty() => Loans::new(),
            Some(summary) => self.return_fallback(summary.definition, arguments, state),
        };
        let mut snapshot = Snapshot {
            conditional_inputs: conditional,
            erased_receiver: false,
            parameters: arguments,
            inputs: Vec::with_capacity(frame.inputs.len()),
            fallback,
            short_callback_parameters: summary.map_or_else(BTreeSet::new, |summary| {
                self.short_callback_parameters(summary.definition, conditional)
            }),
        };
        // A callable known only by its type keeps the conservative snapshot.
        let read_pointees = !frame.inputs.is_empty()
            && summary.is_none_or(|summary| snapshot_needs_pointees(summary, frame));
        for input in &frame.inputs {
            let saved = self.snapshot_input(input, &snapshot, state, read_pointees);
            snapshot.inputs.push(saved);
        }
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

    fn snapshot_input<'a>(
        &mut self,
        input: &'a summary::Input,
        snapshot: &Snapshot<'_>,
        state: &State,
        read_pointees: bool,
    ) -> InputSnapshot<'a> {
        let task_scope = crate::tasks::task_arguments(self.context.hir, input.ty).is_some();
        if inactive_input(input, snapshot) {
            // A verified callee can reach this payload only after its variant
            // check. An absent payload has no reference capability to demand.
            return InputSnapshot {
                input,
                dereferenced: !task_scope,
                inactive: true,
                capability: Value::default(),
                pointee: Some(Value::default()),
                target: Resolved::default(),
            };
        }
        let (value, inherited) = self.input_value(input, snapshot, state);
        let (capability, task_value) = if task_scope {
            (task_capability(&value), Some(value))
        } else {
            (value, None)
        };
        let mut target = self.value_target(&capability, state);
        // Access to a nested capability is delegated through its outer
        // reference as well. A shared outer reference stays read-only.
        target.via.extend(inherited.via);
        target.permissions.extend(inherited.permissions);
        let pointee = task_value.or_else(|| {
            if !(read_pointees || target.unknown) {
                return None;
            }
            let inner = match self.context.hir.types.get(input.ty) {
                Ty::Reference { inner, .. } => *inner,
                _ => TyId::ERROR,
            };
            Some(self.read_value(&target, inner, state))
        });
        InputSnapshot {
            input,
            dereferenced: !task_scope,
            inactive: false,
            capability,
            pointee,
            target,
        }
    }

    fn input_value(
        &mut self,
        input: &summary::Input,
        snapshot: &Snapshot<'_>,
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
                let mut target = snapshot.inputs[*parent as usize].target.clone();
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
            if let Operand::Function { definition, .. } = callee
                && let Some(frame) = &self.context.summaries.frames[definition.0 as usize]
                && frame.shared_reference_storage
            {
                let snapshot = self.snapshot(None, frame, arguments, state);
                self.check_shared_payload_lifetimes(frame, &snapshot, state);
            }
            return Value::default();
        }
        if let Operand::Function { definition, .. } = callee {
            return self.known_spawn_result(*definition, arguments, state);
        }
        let context = self.context;
        let block = self.point.block.0 as usize;
        let targets = &context.sites.calls[block];
        if let Some(mut returned) = targets
            .keys()
            .map(|&definition| self.known_spawn_result(definition, arguments, state))
            .reduce(|mut left, right| {
                left.merge(right);
                left
            })
        {
            self.collapse_forwarded_reborrows(&mut returned, state);
            return returned;
        }
        let Some(signature) = &context.sites.signatures[block] else {
            return Value::unknown();
        };
        let snapshot = self.snapshot(None, &signature.frame, arguments, state);
        self.static_inputs(&signature.frame, &snapshot, state);
        self.spawn_return(&signature.summary, &snapshot, &signature.loans[0], state)
    }

    fn collapse_forwarded_reborrows(&self, returned: &mut Value, state: &State) {
        if returned.unknown {
            return;
        }
        // A field can hold a forwarded loan or an equivalent reborrow from
        // another child target. Keep the later loan and its parent ancestry.
        for loans in returned.fields.values_mut().filter(|loans| loans.len() > 1) {
            let mut forwarded = Loans::new();
            for &child in loans.iter() {
                let origin = &state.loans[child.0 as usize];
                if origin.unknown {
                    continue;
                }
                for &parent in origin.parents.intersection(loans) {
                    let old = &state.loans[parent.0 as usize];
                    if parent < child
                        && !old.unknown
                        && old.targets == origin.targets
                        && origin
                            .parents
                            .iter()
                            .all(|ancestor| *ancestor == parent || old.parents.contains(ancestor))
                        && self.context.loans[parent.0 as usize].mutable
                            == self.context.loans[child.0 as usize].mutable
                    {
                        forwarded.insert(parent);
                    }
                }
            }
            loans.retain(|loan| !forwarded.contains(loan));
        }
    }

    fn known_spawn_result(
        &mut self,
        definition: hir::DefId,
        arguments: &[Value],
        state: &mut State,
    ) -> Value {
        let Some(summary) = self
            .context
            .summaries
            .for_call(definition, self.context.hir)
        else {
            return Value::unknown();
        };
        for &assumption in &summary.assumptions {
            self.reporter.assumption(assumption);
        }
        if let Some(gap) = summary.coverage_gap() {
            self.gap(gap);
            return Value::unknown();
        }
        let Some(frame) = &self.context.summaries.frames[definition.0 as usize] else {
            return Value::unknown();
        };
        let snapshot = self.snapshot(Some(summary), frame, arguments, state);
        self.static_inputs(frame, &snapshot, state);
        let slots = self.context.sites.calls[self.point.block.0 as usize]
            .get(&definition)
            .map(|exits| exits[0].as_slice())
            .unwrap_or(&[]);
        self.spawn_return(summary, &snapshot, slots, state)
    }

    fn spawn_return(
        &mut self,
        summary: &summary::FunctionSummary,
        snapshot: &Snapshot<'_>,
        slots: &[LoanId],
        state: &mut State,
    ) -> Value {
        if !summary.complete {
            self.gap_with_deferral(
                GapKind::CallReferenceEffects,
                summary.deferred_to_specialization,
            );
        }
        let Some(outcome) = &summary.normal else {
            return if summary.complete {
                Value::default()
            } else {
                Value::unknown()
            };
        };
        if slots.len() < outcome.loans.len() {
            self.gap(GapKind::CallReferenceEffects);
            return Value::unknown();
        }
        self.fresh_loans(&outcome.loans, slots, snapshot, state);
        let mut returned = instantiate(
            &outcome.returned,
            snapshot,
            slots,
            self.context.sites.static_loan,
        );
        // A template can forward a by-value generic input by path before its
        // fields are known. Concrete analysis still checks the resulting loans.
        returned.unknown |=
            (!summary.complete && !summary.deferred_to_specialization) || outcome.unmodeled;
        returned
    }

    pub(super) fn complete_task_writes(
        &mut self,
        site: TaskSlot,
        captures: &Value,
        state: &mut State,
    ) {
        if !self.replay_task_writes(site, captures, state) {
            let values: Vec<_> = captures.loans().into_iter().map(Value::loan).collect();
            self.clobber_inputs(&values, state);
        }
    }

    fn replay_task_writes(&mut self, site: TaskSlot, captures: &Value, state: &mut State) -> bool {
        let Terminator::Spawn {
            callee: Operand::Function { definition, .. },
            arguments,
            child_result,
            ..
        } = &self.context.body.block(site.spawn).terminator
        else {
            return false;
        };
        // A drain can also drop an unobserved result. Keep the conservative
        // transfer when child exit summaries cannot account for all cleanup.
        if captures.unknown
            || captures.opaque
            || state.task_slots.get(&site) != Some(&TaskCount::AtMostOne)
            || self.context.properties.get(*child_result).may_drop
        {
            return false;
        }
        let Some(summary) = self
            .context
            .summaries
            .for_call(*definition, self.context.hir)
        else {
            return false;
        };
        let Some(writes) = scoped_write_outcomes(summary) else {
            return false;
        };
        let Some(frame) = &self.context.summaries.frames[definition.0 as usize] else {
            return false;
        };
        for &assumption in &summary.assumptions {
            self.reporter.assumption(assumption);
        }
        if writes.clone().next().is_none() {
            return true;
        }
        let values: Vec<_> = (1..=arguments.len())
            .map(|index| captures.project(&[Key::Field(index as u32)]))
            .collect();
        let snapshot = self.snapshot(Some(summary), frame, &values, state);
        if writes.clone().any(|write| {
            !snapshot.inputs[write.target.input as usize].inactive
                && footprint(&write.target, &snapshot).unknown
        }) {
            return false;
        }
        // Any child's exit can precede the observation, including cancel.
        self.apply_writes(writes, &snapshot, &[], state, Update::Weak);
        true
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
        snapshot: &Snapshot<'_>,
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
        snapshot: &Snapshot<'_>,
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
        snapshot: &Snapshot<'_>,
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
        self.apply_writes(
            outcome.writes.iter(),
            snapshot,
            slots,
            &mut state,
            Update::Strong,
        );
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

    fn apply_writes<'a>(
        &mut self,
        writes: impl Iterator<Item = &'a summary::Write>,
        snapshot: &Snapshot<'_>,
        slots: &[LoanId],
        state: &mut State,
        update: Update,
    ) {
        // Read every source from the entry snapshot before any store is applied.
        // This is required for swaps and aliases among reference-valued cells.
        let writes: Vec<_> = writes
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
            let update = if definite { update } else { Update::Weak };
            self.store_with_update(&target, value, state, update);
        }
    }

    fn fresh_loans(
        &mut self,
        loans: &[summary::FreshLoan],
        slots: &[LoanId],
        snapshot: &Snapshot<'_>,
        state: &mut State,
    ) {
        for (index, loan) in loans.iter().enumerate() {
            let mut origin = LoanState {
                unknown: loan.unknown,
                ..LoanState::default()
            };
            for target in &loan.targets {
                let target = footprint(target, snapshot).into_owned();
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
                extend_origin_loans(
                    &mut origin.parents,
                    *parent,
                    snapshot,
                    slots,
                    self.context.sites.static_loan,
                );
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

    fn clobber_inputs(&mut self, arguments: &[Value], state: &mut State) {
        use summary::signature::{SharedReferenceStorage, shared_reference_storage};
        for value in arguments {
            let target = self.value_target(value, state);
            let shared = !target.unknown
                && target
                    .permissions
                    .iter()
                    .any(|loan| !self.context.loans[loan.0 as usize].mutable);
            for location in target.locations {
                if location.root == Root::Static {
                    continue;
                }
                let storage = shared_reference_storage(
                    self.location_type(&location),
                    self.context.hir,
                    self.context.properties,
                );
                match storage {
                    // The shared heap may be written, but the captures do not
                    // identify its contents or the sources of those writes.
                    Some(SharedReferenceStorage::Opaque) => {
                        self.gap(GapKind::CallReferenceEffects);
                    }
                    None if shared => {}
                    _ => self.clobber_input(&location, arguments, state),
                }
            }
        }
    }

    fn clobber_input(&mut self, location: &Location, arguments: &[Value], state: &mut State) {
        let mut value = Value::unknown();
        if self
            .context
            .properties
            .get(self.location_type(location))
            .references
        {
            let target = Resolved {
                locations: Locations::from([location.clone()]),
                ..Resolved::default()
            };
            let stored = self.storable_loans(arguments.iter(), &target, state);
            if !stored.is_empty() {
                value.fields.insert(Vec::new(), stored);
            }
        }
        self.store_at(location, value, state, Update::Weak);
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

fn task_capability(value: &Value) -> Value {
    Value {
        fields: value
            .fields
            .get::<[Key]>(&[])
            .map(|loans| BTreeMap::from([(Vec::new(), loans.clone())]))
            .unwrap_or_default(),
        unknown: value.unknown,
        ..Value::default()
    }
}

fn footprint<'a>(footprint: &summary::Footprint, snapshot: &'a Snapshot<'_>) -> Cow<'a, Resolved> {
    let target = &snapshot.inputs[footprint.input as usize].target;
    if footprint.path.is_empty() || (snapshot.erased_receiver && footprint.input == 0) {
        return Cow::Borrowed(target);
    }
    let mut projected = target.clone();
    for &step in &footprint.path {
        projected.project(step);
    }
    Cow::Owned(projected)
}

fn extend_origin_loans(
    loans: &mut Loans,
    origin: summary::Origin,
    snapshot: &Snapshot<'_>,
    slots: &[LoanId],
    static_loan: Option<LoanId>,
) {
    match origin {
        summary::Origin::Input(input) => {
            loans.extend(snapshot.inputs[input as usize].capability.loan_ids());
        }
        summary::Origin::Fresh(index) => {
            loans.insert(slots[index as usize]);
        }
        summary::Origin::Static => {
            loans.insert(static_loan.expect("summary static site"));
        }
    }
}

fn instantiate(
    template: &summary::Value,
    snapshot: &Snapshot<'_>,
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
        if origins.is_empty() {
            continue;
        }
        let loans = value.fields.entry(path.clone()).or_default();
        for &origin in origins {
            extend_origin_loans(loans, origin, snapshot, slots, static_loan);
            if let summary::Origin::Input(input) = origin {
                let capability = &snapshot.inputs[input as usize].capability;
                value.unknown |= capability.unknown;
                value.vtables.extend(&capability.vtables);
            }
        }
    }
    value
}

fn parameter_value(source: &summary::ParameterOrigin, snapshot: &Snapshot<'_>) -> Value {
    let input = snapshot
        .inputs
        .iter()
        .filter_map(|input| Some((input, input.remaining_path(source)?)))
        .max_by_key(|(_, remaining)| source.path.len() - remaining.len());
    if let Some((input, remaining)) = input {
        return input
            .pointee
            .as_ref()
            .map_or_else(Value::unknown, |value| value.project(remaining));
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
    fn entry_projection_consumes_a_dereference_only_for_reference_inputs() {
        let input = summary::Input {
            parameter: 1,
            path: vec![Key::Field(0)],
            storage: summary::Storage::Parameter {
                parameter: 1,
                path: vec![Key::Field(0)],
            },
            ty: TyId::BOOL,
            region: crate::types::Region::Static,
            mutable: false,
            shared_payload: false,
        };
        let mut saved = InputSnapshot {
            input: &input,
            dereferenced: true,
            inactive: false,
            capability: Value::default(),
            pointee: Some(Value::default()),
            target: Resolved::default(),
        };
        let mut source = summary::ParameterOrigin {
            parameter: 1,
            path: vec![Key::Field(0), Key::Deref, Key::Field(2)],
        };
        assert_eq!(saved.remaining_path(&source), Some(&source.path[2..]));
        saved.dereferenced = false;
        assert_eq!(saved.remaining_path(&source), Some(&source.path[1..]));
        source.parameter = 0;
        assert_eq!(saved.remaining_path(&source), None);
    }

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
            shared_payload: false,
        };
        let parameters = [Value {
            variants: BTreeMap::from([(Vec::new(), hir::DefId(1))]),
            ..Value::default()
        }];
        let mut snapshot = Snapshot {
            conditional_inputs: false,
            erased_receiver: false,
            parameters: &parameters,
            inputs: Vec::new(),
            fallback: Loans::new(),
            short_callback_parameters: BTreeSet::new(),
        };
        assert!(!inactive_input(&input, &snapshot));
        snapshot.conditional_inputs = true;
        assert!(inactive_input(&input, &snapshot));
    }
}
