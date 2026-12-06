use super::*;

impl Engine<'_> {
    pub(super) fn edges(&self, exit: &Terminator, mut state: State) -> Vec<(BlockId, State)> {
        match exit {
            Terminator::Spawn { .. } => self.spawn_edges(exit, state),
            Terminator::Call { .. } | Terminator::DynCall { .. } => self.call_edges(exit, state),
            Terminator::TaskDrain {
                registry,
                next,
                abort,
                ..
            } => {
                state.values[registry.0 as usize] = Value::default();
                self.invalidate_unknown(&mut state);
                vec![(*next, state.clone()), (*abort, state)]
            }
            Terminator::Checked {
                value,
                destination,
                normal,
                trap,
            } => {
                let failure = state.clone();
                let span = self.context.body.blocks[self.block].span;
                let mut evaluated = self.evaluate_value(value, span, &state);
                self.checked_number(value, &mut evaluated, &mut state);
                self.store(destination, evaluated, span, &mut state);
                vec![(*normal, state), (*trap, failure)]
            }
            Terminator::Switch { condition, yes, no } => {
                let condition = self.operand(condition, &state);
                match condition.boolean {
                    Some(value) => {
                        self.refine(&condition, value, &mut state);
                        vec![(if value { *yes } else { *no }, state)]
                    }
                    None => {
                        let mut success = state.clone();
                        self.refine(&condition, true, &mut success);
                        self.refine(&condition, false, &mut state);
                        vec![(*yes, success), (*no, state)]
                    }
                }
            }
            Terminator::Drop {
                place,
                next,
                unwind,
            } => {
                // User Drop runs before storage dies. Its unknown heap effects
                // must not leave a pre-drop allocation/initialization witness.
                let uninitialized = place.projection.is_empty()
                    && state
                        .allocations
                        .get(&AllocationId::Local(place.local.0))
                        .is_some_and(|allocation| {
                            allocation.initialized == Truth::No
                                && allocation.initialized_ranges.is_empty()
                        });
                // MIR Drop is conditional. A definitely uninitialized local
                // cannot execute user code; all other cases retain havoc.
                if !uninitialized && self.context.properties.get(self.place_type(place)).may_drop {
                    self.invalidate_unknown(&mut state);
                }
                let id = self
                    .address(place, &state)
                    .map_or(AllocationId::Local(place.local.0), |p| p.allocation);
                if let Some(allocation) = state.allocations.get_mut(&id) {
                    allocation.initialized = Truth::No;
                    allocation.symbolic_cell = None;
                }
                vec![(*next, state.clone()), (*unwind, state)]
            }
            _ => fan_out(exit, state),
        }
    }

    fn spawn_edges(&self, exit: &Terminator, mut state: State) -> Vec<(BlockId, State)> {
        let Terminator::Spawn {
            destination,
            registry,
            normal,
            panic,
            cancel,
            arguments,
            ..
        } = exit
        else {
            unreachable!("spawn transfer");
        };
        let captured = Value {
            fields: arguments
                .iter()
                .enumerate()
                .map(|(index, arg)| (vec![index as u32], self.operand(arg, &state)))
                .collect(),
            ..Value::default()
        };
        let mut lease = captured.clone();
        retain_child(
            &mut lease,
            self.basis(self.context.body.blocks[self.block].span),
        );
        state.values[registry.0 as usize]
            .fields
            .insert(vec![self.block as u32], lease);
        let failure = state.clone();
        self.store(
            destination,
            captured,
            self.context.body.blocks[self.block].span,
            &mut state,
        );
        self.invalidate_unknown(&mut state);
        vec![
            (*normal, state),
            (*panic, failure.clone()),
            (*cancel, failure),
        ]
    }

    fn call_edges(&self, exit: &Terminator, mut state: State) -> Vec<(BlockId, State)> {
        let dependency = match exit {
            Terminator::Call { callee, .. } => self.operand(callee, &state).function,
            Terminator::DynCall { trait_method, .. } => Some(*trait_method),
            _ => None,
        };
        let (destination, normal, panic, cancel) = match exit {
            Terminator::Call {
                callee,
                arguments,
                destination,
                normal,
                panic,
                cancel,
                ..
            } => {
                let definition = self.operand(callee, &state).function;
                if let Some(role) = definition
                    .and_then(|d| self.context.hir.contracts.intrinsics.get(&d))
                    .copied()
                {
                    if role == Intrinsic::Panic {
                        return vec![(*panic, state)];
                    }
                    if role == Intrinsic::Assert {
                        let condition = arguments
                            .first()
                            .map(|argument| self.operand(argument, &state))
                            .unwrap_or_default();
                        return match condition.boolean {
                            Some(value) => {
                                self.refine(&condition, value, &mut state);
                                vec![(if value { *normal } else { *panic }, state)]
                            }
                            None => {
                                let mut success = state.clone();
                                self.refine(&condition, true, &mut success);
                                self.refine(&condition, false, &mut state);
                                vec![(*normal, success), (*panic, state)]
                            }
                        };
                    }
                    self.intrinsic(role, arguments, destination, &mut state);
                    if matches!(
                        role,
                        Intrinsic::IoWrite
                            | Intrinsic::IoWriteInteger
                            | Intrinsic::IoWriteBytes
                            | Intrinsic::IoWriteFormat
                            | Intrinsic::IoWriteStyled
                    ) || crate::sys_io::parks(role)
                    {
                        return vec![(*normal, state.clone()), (*cancel, state)];
                    }
                    return vec![(*normal, state)];
                }
                (destination, normal, panic, cancel)
            }
            Terminator::DynCall {
                destination,
                normal,
                panic,
                cancel,
                ..
            } => (destination, normal, panic, cancel),
            _ => unreachable!("call transfer"),
        };
        self.ordinary_call(
            exit,
            dependency,
            destination,
            [*normal, *panic, *cancel],
            state,
        )
    }

    fn ordinary_call(
        &self,
        exit: &Terminator,
        dependency: Option<hir::DefId>,
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let mut argument_trust = BTreeSet::new();
        if let Terminator::Call { arguments, .. } | Terminator::DynCall { arguments, .. } = exit {
            for argument in arguments {
                argument_trust.extend(self.operand(argument, &state).trust);
            }
        }
        if let Terminator::DynCall { receiver, .. } = exit {
            argument_trust.extend(self.operand(receiver, &state).trust);
        }
        if !dependency.is_some_and(|definition| self.context.pure(definition)) {
            self.invalidate_unknown(&mut state);
        }
        let failure = state.clone();
        let mut result = Value {
            opaque_references: self
                .context
                .properties
                .get(self.place_type(destination))
                .references,
            trust: dependency
                .map_or_else(BTreeSet::new, |definition| self.context.trust(definition)),
            ..Value::default()
        };
        result.trust.extend(argument_trust);
        if result.opaque_references {
            state.new_reference();
        }
        self.store(
            destination,
            result,
            self.context.body.blocks[self.block].span,
            &mut state,
        );
        vec![
            (exits[0], state),
            (exits[1], failure.clone()),
            (exits[2], failure),
        ]
    }

    pub(super) fn invalidate_unknown(&self, state: &mut State) {
        for allocation in state.allocations.values_mut() {
            if allocation.live != Truth::No {
                allocation.live = Truth::Unknown;
                allocation.initialized = Truth::Unknown;
                allocation.invalidation = None;
                allocation.active_union = None;
            }
            allocation.owned = allocation.owned.join(Truth::Unknown);
            allocation.initialized_ranges.clear();
            allocation.uninitialized_ranges.clear();
            allocation.symbolic_cell = None;
        }
        // Havoc(Default) is Default; absent cells need no materialization.
        for value in state.values.iter_mut() {
            value.havoc();
        }
        state.assumptions.clear();
        state.contents.clear();
    }

    fn intrinsic(
        &self,
        role: Intrinsic,
        arguments: &[Operand],
        destination: &Place,
        state: &mut State,
    ) {
        let span = self.context.body.blocks[self.block].span;
        let values: Vec<_> = arguments
            .iter()
            .map(|value| self.operand(value, state))
            .collect();
        let first = values.first().cloned().unwrap_or_default();
        let mut result = self.intrinsic_value(role, arguments, &values, destination, state);
        if let Some(pointer) = &first.pointer {
            for fact in &state.assumptions {
                if fact
                    .value
                    .pointer
                    .as_ref()
                    .is_some_and(|p| p.allocation == pointer.allocation)
                {
                    result.trust.extend(fact.basis.trust.iter().cloned());
                }
            }
        }
        let result_type = self.place_type(destination);
        if self.context.properties.get(result_type).references
            && result.pointer.is_none()
            && result.fields.is_empty()
        {
            result.opaque_references = true;
        }
        if self.context.properties.get(result_type).references {
            state.new_reference();
        }
        self.store(destination, result, span, state);
    }

    fn intrinsic_value(
        &self,
        role: Intrinsic,
        arguments: &[Operand],
        values: &[Value],
        destination: &Place,
        state: &mut State,
    ) -> Value {
        let first = values.first().cloned().unwrap_or_default();
        match role {
            Intrinsic::Scalar(crate::std_scalar::ScalarOp::ParseFloat) => {
                self.io_count(&values[1], state);
                self.io_count(&values[2], state);
                Value::default()
            }
            Intrinsic::System(operation) => {
                for &index in operation.accesses().1 {
                    self.io_count(&values[index], state);
                }
                Value::default()
            }
            Intrinsic::SharedPtrEq | Intrinsic::Simd(_) | Intrinsic::Scalar(_) => Value::default(),
            Intrinsic::LocalKeyNew
            | Intrinsic::LocalSet
            | Intrinsic::LocalGet
            | Intrinsic::LocalTake
            | Intrinsic::ExecutorNew
            | Intrinsic::ExecutorSpawn
            | Intrinsic::LocalSpawnerCurrent
            | Intrinsic::LocalSpawn
            | Intrinsic::SupervisorNew
            | Intrinsic::SupervisorSpawn
            | Intrinsic::SupervisorCancel
            | Intrinsic::SupervisorWait
            | Intrinsic::ObservationJoin
            | Intrinsic::ObservationCancel
            | Intrinsic::TimeNow
            | Intrinsic::TimeSleep
            | Intrinsic::RwPause
            | Intrinsic::SelectWait
            | Intrinsic::ChannelNew
            | Intrinsic::ChannelSend
            | Intrinsic::ChannelRecv
            | Intrinsic::ChannelClone
            | Intrinsic::ChannelClose
            | Intrinsic::MutexNew
            | Intrinsic::MutexLock
            | Intrinsic::MutexLockUntil
            | Intrinsic::GuardGet
            | Intrinsic::GuardGetMut
            | Intrinsic::RwReadView
            | Intrinsic::CondvarNew
            | Intrinsic::CondvarWait
            | Intrinsic::CondvarNotifyOne
            | Intrinsic::CondvarNotifyAll
            | Intrinsic::SharedNew
            | Intrinsic::SharedGet
            | Intrinsic::SharedClone
            | Intrinsic::SharedDowngrade
            | Intrinsic::WeakClone
            | Intrinsic::WeakUpgrade
            | Intrinsic::CellNew
            | Intrinsic::CellGet
            | Intrinsic::CellSet
            | Intrinsic::CellReplace
            | Intrinsic::CellIntoInner => {
                self.invalidate_unknown(state);
                Value {
                    opaque_references: true,
                    ..Value::default()
                }
            }
            Intrinsic::AtomicNew
            | Intrinsic::AtomicLoad
            | Intrinsic::AtomicStore
            | Intrinsic::AtomicSwap
            | Intrinsic::AtomicCompareExchange
            | Intrinsic::AtomicFetchAdd
            | Intrinsic::AtomicFetchSub
            | Intrinsic::AtomicFetchAnd
            | Intrinsic::AtomicFetchOr
            | Intrinsic::AtomicFetchXor
            | Intrinsic::AtomicFence => {
                // Shared mutation invalidates raw facts; no raw permission or
                // allocation evidence is obtained from an atomic snapshot.
                self.invalidate_unknown(state);
                Value::default()
            }
            Intrinsic::VectorNew
            | Intrinsic::VectorWithCapacity
            | Intrinsic::VectorLength
            | Intrinsic::VectorCapacity
            | Intrinsic::VectorExtendBytes
            | Intrinsic::VectorReserve
            | Intrinsic::VectorReserveExactBytes
            | Intrinsic::VectorPush
            | Intrinsic::VectorPop
            | Intrinsic::VectorIterNext
            | Intrinsic::VectorGet
            | Intrinsic::VectorGetMut
            | Intrinsic::VectorSlice
            | Intrinsic::VectorSliceMut
            | Intrinsic::VectorClear
            | Intrinsic::VectorClearIter
            | Intrinsic::VectorTruncate => {
                if matches!(
                    role,
                    Intrinsic::VectorClear
                        | Intrinsic::VectorClearIter
                        | Intrinsic::VectorTruncate
                        | Intrinsic::VectorExtendBytes
                        | Intrinsic::VectorReserve
                        | Intrinsic::VectorReserveExactBytes
                        | Intrinsic::VectorPush
                        | Intrinsic::VectorPop
                        | Intrinsic::VectorIterNext
                ) {
                    self.invalidate_unknown(state);
                }
                // The separate typed ownership domain tracks elements and
                // borrows. Opaque headers confer no raw allocation authority.
                Value {
                    opaque_references: true,
                    ..Value::default()
                }
            }
            Intrinsic::OwnedNew
            | Intrinsic::OwnedBorrow
            | Intrinsic::OwnedBorrowMut
            | Intrinsic::OwnedTake => {
                // Affine payload identity and self-tied loans are checked by
                // the ownership domain. This raw-memory domain grants no raw
                // allocation authority from an opaque owner or unknown branch.
                Value {
                    opaque_references: true,
                    ..Value::default()
                }
            }
            Intrinsic::MemReplace | Intrinsic::Exchange => self.exchange_value(
                first,
                &values[1],
                self.operand_type(&arguments[1]),
                role,
                state,
            ),
            Intrinsic::MemSwap => {
                self.swap_values(values, self.operand_type(&arguments[0]), state);
                Value::default()
            }
            Intrinsic::SliceSwap => {
                state.memory_write();
                self.invalidate_unknown(state);
                Value::default()
            }
            Intrinsic::Panic | Intrinsic::Assert => Value::default(),
            Intrinsic::StrBytes => first,
            Intrinsic::StrFromUtf8
            | Intrinsic::StringAsStr
            | Intrinsic::SliceSplitMut
            | Intrinsic::SliceDisjointMut
            | Intrinsic::SliceRange => Value {
                opaque_references: true,
                ..Value::default()
            },
            Intrinsic::CharCodepoint => first,
            Intrinsic::CharFromCodepoint => Value::default(),
            Intrinsic::IoWrite
            | Intrinsic::IoWriteInteger
            | Intrinsic::IoWriteBytes
            | Intrinsic::IoWriteFormat
            | Intrinsic::IoWriteStyled => {
                self.io_count(&values[role.io_parameters().written], state);
                Value::default()
            }
            Intrinsic::EnvArgsLen
            | Intrinsic::EnvArgLen
            | Intrinsic::EnvArgCopy
            | Intrinsic::EnvVarLen
            | Intrinsic::EnvVarCopy
            | Intrinsic::SysRead
            | Intrinsic::SysNetRead
            | Intrinsic::SysWrite
            | Intrinsic::SysNetWrite
            | Intrinsic::SysClose
            | Intrinsic::SysFsOpen
            | Intrinsic::SysFsStat
            | Intrinsic::SysFsRemove
            | Intrinsic::SysFsSync
            | Intrinsic::SysFsControl
            | Intrinsic::SysFsReadAt
            | Intrinsic::SysFsWriteAt
            | Intrinsic::SysFsRename
            | Intrinsic::SysFsSyncDir
            | Intrinsic::SysFsCreateDir
            | Intrinsic::SysFsReadDir
            | Intrinsic::SysNetBind
            | Intrinsic::SysNetLocalPort
            | Intrinsic::SysNetAccept
            | Intrinsic::SysNetConnect
            | Intrinsic::SysNetResolve
            | Intrinsic::SysUdpBind
            | Intrinsic::SysUdpSend
            | Intrinsic::SysUdpRecv
            | Intrinsic::SysProcessStatus
            | Intrinsic::SysProcessOutput
            | Intrinsic::SysIsTimeout
            | Intrinsic::SysHashSeed => {
                for value in values {
                    if value.pointer.is_some() {
                        self.io_count(value, state);
                    }
                }
                Value::default()
            }
            Intrinsic::FormatInteger => {
                self.io_count(&values[0], state);
                Value::default()
            }
            Intrinsic::FormatPrepare => {
                self.io_count(&values[2], state);
                self.io_count(&values[3], state);
                Value::default()
            }
            Intrinsic::TaskJoin => {
                self.invalidate_unknown(state);
                Value::default()
            }
            Intrinsic::TaskIgnore | Intrinsic::TaskCancel => Value::default(),
            Intrinsic::AsPtr | Intrinsic::AsMutPtr => {
                let mut value = first;
                if let Some(pointer) = &mut value.pointer {
                    pointer.raw = true;
                }
                value
            }
            Intrinsic::SlicePtr => {
                self.slice_pointer(first, &values[1], self.place_type(destination))
            }
            Intrinsic::Allocate => self.allocate(self.place_type(destination), &first, state),
            Intrinsic::Deallocate => {
                if let Some(pointer) = first.pointer {
                    self.deallocate(&pointer, state);
                }
                Value::default()
            }
            Intrinsic::Initialize | Intrinsic::Replace | Intrinsic::WriteUnaligned => {
                if let Some(pointer) = first.pointer {
                    self.initialize_range(
                        &pointer,
                        self.operand_type(&arguments[1]),
                        values[1].clone(),
                        state,
                    );
                }
                Value::default()
            }
            Intrinsic::Take => first.pointer.map_or_else(Value::default, |pointer| {
                self.take(&pointer, self.place_type(destination), state)
            }),
            Intrinsic::Offset => self.offset(first, &values[1], self.operand_type(&arguments[0])),
            Intrinsic::Length => match self.context.hir.types.get(self.operand_type(&arguments[0]))
            {
                Ty::Reference { inner, .. } => self.length_value(*inner, first.pointer.as_ref()),
                _ => Value::default(),
            },
            Intrinsic::Read | Intrinsic::ReadUnaligned => {
                first.pointer.map_or_else(Value::default, |pointer| {
                    if self.sequence_element_storage(&pointer, self.place_type(destination), state)
                    {
                        Value::default()
                    } else {
                        read_pointer(&pointer, state)
                    }
                })
            }
        }
    }

    fn io_count(&self, count: &Value, state: &mut State) {
        state.memory_write();
        let Some(pointer) = &count.pointer else {
            // An unresolved mutable reference can alias any tracked scalar.
            // Do not let a pre-call constant survive an unknown count write.
            self.invalidate_unknown(state);
            return;
        };
        // Only the referenced allocation is modified. Forget scalar/range
        // facts there, preserving all unrelated allocation ownership evidence.
        if let AllocationId::Local(local) = pointer.allocation {
            state.values[local as usize].havoc();
        }
        for ((allocation, _), value) in &mut state.contents {
            if *allocation == pointer.allocation {
                value.havoc();
            }
        }
        state.assumptions.retain(|fact| {
            fact.value
                .pointer
                .as_ref()
                .is_none_or(|p| p.allocation != pointer.allocation)
        });
    }

    fn exchange_value(
        &self,
        first: Value,
        value: &Value,
        ty: TyId,
        role: Intrinsic,
        state: &mut State,
    ) -> Value {
        let Some(pointer) = first.pointer else {
            return Value::default();
        };
        if role == Intrinsic::Exchange && self.replace_sequence_element(&pointer, ty, value, state)
        {
            return Value::default();
        }
        let old = read_pointer(&pointer, state);
        if role == Intrinsic::MemReplace {
            self.initialize_typed(&pointer, ty, value.clone(), state);
        } else {
            self.initialize_range(&pointer, ty, value.clone(), state);
        }
        old
    }

    fn sequence_element_storage(&self, pointer: &Pointer, ty: TyId, state: &State) -> bool {
        state
            .allocations
            .get(&pointer.allocation)
            .and_then(|allocation| allocation.initialized_type)
            .and_then(|ty| self.sequence_element(ty))
            == Some(ty)
    }

    fn replace_sequence_element(
        &self,
        pointer: &Pointer,
        ty: TyId,
        value: &Value,
        state: &mut State,
    ) -> bool {
        if pointer.expired
            || pointer.checked_element != Some(CheckedElement::Slice(ty))
            || !self.raw_copy_type(ty)
            || !self.sequence_element_storage(pointer, ty, state)
        {
            return false;
        }
        let Some(allocation) = state
            .allocations
            .get_mut(&pointer.allocation)
            .filter(|allocation| allocation.typed_contents_intact())
        else {
            return false;
        };
        // The bounds guard and typed replacement preserve initialized elements.
        // Cached values may refer to the element that was just overwritten.
        allocation.basis.trust.extend(value.trust.iter().cloned());
        state.memory_write();
        state
            .contents
            .retain(|(id, _), _| *id != pointer.allocation);
        if let AllocationId::Local(local) = pointer.allocation {
            state.local_mut(LocalId(local)).havoc();
        }
        true
    }

    fn swap_values(&self, values: &[Value], reference: TyId, state: &mut State) {
        let (Some(left), Some(right)) = (&values[0].pointer, &values[1].pointer) else {
            return;
        };
        let Ty::Reference { inner: ty, .. } = self.context.hir.types.get(reference) else {
            return;
        };
        let first = read_pointer(left, state);
        let second = read_pointer(right, state);
        self.initialize_typed(left, *ty, second, state);
        self.initialize_typed(right, *ty, first, state);
    }

    fn initialize_typed(&self, pointer: &Pointer, ty: TyId, value: Value, state: &mut State) {
        let whole = pointer.offset == Some(0)
            && state
                .allocations
                .get(&pointer.allocation)
                .is_some_and(|allocation| allocation.initialized_type == Some(ty));
        self.initialize_range(pointer, ty, value, state);
        // Whole-value typed exchange establishes a valid T. A projected write
        // retains the parent's partial initialization obligation.
        if whole && let Some(allocation) = state.allocations.get_mut(&pointer.allocation) {
            allocation.raw_touched = false;
        }
    }

    fn allocate(&self, ty: TyId, count: &Value, state: &mut State) -> Value {
        let span = self.context.body.blocks[self.block].span;
        let id =
            AllocationId::Heap((self.context.events[self.block] + self.statement as u64) as u32);
        let inner = match self.context.hir.types.get(ty) {
            Ty::Pointer { inner, .. } => *inner,
            _ => TyId::ERROR,
        };
        let size = self.size(inner);
        let mut basis = self.basis(span);
        basis.trust.extend(count.trust.iter().cloned());
        state.expire(id, basis.clone());
        let extent = byte_distance(count, size);
        let constant = extent.as_ref().and_then(Affine::as_constant);
        state.allocations.insert(
            id,
            Allocation {
                initialized_type: None,
                raw_touched: false,
                live: Truth::Yes,
                initialized: Truth::No,
                initialized_ranges: BTreeSet::new(),
                uninitialized_ranges: BTreeSet::new(),
                symbolic_cell: None,
                extent: constant,
                dynamic_extent: extent.filter(|_| constant.is_none()),
                alignment: size.map_or(0, |size| size.alignment),
                owned: Truth::Yes,
                basis: basis.clone(),
                invalidation: None,
                active_union: None,
            },
        );
        Value {
            pointer: Some(Pointer {
                owned: Truth::Yes,
                ancestors: BTreeSet::new(),
                allocation: id,
                offset: Some(0),
                dynamic_offset: None,
                slice_length: None,
                checked_element: None,
                readable: Truth::Yes,
                raw: true,
                writable: Truth::Yes,
                unaligned: false,
                expired: false,
                basis,
            }),
            ..Value::default()
        }
    }

    fn deallocate(&self, pointer: &Pointer, state: &mut State) {
        let mut basis = self.basis(self.context.body.blocks[self.block].span);
        for fact in &state.assumptions {
            if fact
                .value
                .pointer
                .as_ref()
                .is_some_and(|p| p.allocation == pointer.allocation)
            {
                basis.trust.extend(fact.basis.trust.iter().cloned());
            }
        }
        state.memory_free();
        state.expire(pointer.allocation, basis);
    }

    fn take(&self, pointer: &Pointer, ty: TyId, state: &mut State) -> Value {
        let Some(offset) = pointer.offset else {
            self.symbolic_write(pointer, ty, false, &Value::default(), state);
            return Value::default();
        };
        state.memory_write();
        let value = read_pointer(pointer, state);
        if let AllocationId::Local(local) = pointer.allocation {
            state.values[local as usize] = Value::default();
        } else {
            state.contents.remove(&(pointer.allocation, offset));
        }
        let size = self.size(ty);
        if let Some(allocation) = state.allocations.get_mut(&pointer.allocation) {
            allocation.initialized = if offset == 0 && size.is_none() {
                Truth::No
            } else {
                Truth::Unknown
            };
            allocation.raw_touched = true;
            allocation.symbolic_cell = None;
            if let Some(size) = size {
                allocation.initialized_ranges.retain(|&(start, bytes, _)| {
                    start.saturating_add(bytes) <= offset
                        || start >= offset.saturating_add(size.bytes)
                });
                allocation.uninitialized_ranges.insert((offset, size.bytes));
            } else {
                allocation.initialized_ranges.clear();
            }
        }
        value
    }

    fn offset(&self, mut value: Value, count: &Value, ty: TyId) -> Value {
        let inner = match self.context.hir.types.get(ty) {
            Ty::Pointer { inner, .. } => *inner,
            _ => TyId::ERROR,
        };
        let bytes = byte_distance(count, self.size(inner));
        value.trust.extend(count.trust.iter().cloned());
        if let Some(pointer) = &mut value.pointer {
            let offset = pointer
                .byte_offset()
                .zip(bytes)
                .and_then(|(offset, bytes)| offset.add(&bytes));
            pointer.set_offset(offset);
            pointer.basis.trust.extend(count.trust.iter().cloned());
        }
        value
    }

    fn slice_pointer(&self, mut value: Value, index: &Value, ty: TyId) -> Value {
        let Ty::Pointer { inner, constant } = self.context.hir.types.get(ty) else {
            return Value::default();
        };
        value.trust.extend(index.trust.iter().cloned());
        let Some(pointer) = &mut value.pointer else {
            return value;
        };
        if pointer.raw {
            return Value::default();
        }
        let delta = byte_distance(index, self.size(*inner));
        let offset = pointer
            .byte_offset()
            .zip(delta)
            .and_then(|(base, delta)| base.add(&delta));
        pointer.set_offset(offset);
        pointer.raw = true;
        pointer.checked_element = Some(CheckedElement::Slice(*inner));
        if *constant {
            pointer.writable = Truth::No;
        }
        pointer.basis.trust.extend(index.trust.iter().cloned());
        value
    }

    fn symbolic_write(
        &self,
        pointer: &Pointer,
        ty: TyId,
        initialized: bool,
        value: &Value,
        state: &mut State,
    ) {
        self.unknown_range_write(pointer.allocation, state);
        if matches!(pointer.allocation, AllocationId::Heap(_))
            && let Some(offset) = &pointer.dynamic_offset
            && self.size(ty).is_some_and(|size| size.bytes != 0)
            && !self.context.properties.carries_origins(ty)
            && let Some(allocation) = state.allocations.get_mut(&pointer.allocation)
        {
            allocation.symbolic_cell = Some(SymbolicCell {
                offset: offset.clone(),
                ty,
                initialized,
            });
            allocation.basis.trust.extend(value.trust.iter().cloned());
        }
    }

    fn initialize_range(&self, pointer: &Pointer, ty: TyId, value: Value, state: &mut State) {
        let Some(offset) = pointer.offset else {
            self.symbolic_write(pointer, ty, true, &value, state);
            return;
        };
        state.memory_write();
        let Some(size) = self.size(ty) else {
            if let Some(allocation) = state.allocations.get_mut(&pointer.allocation) {
                allocation.initialized = if offset == 0 {
                    Truth::Yes
                } else {
                    Truth::Unknown
                };
                allocation.initialized_type = Some(ty);
                allocation.raw_touched = true;
                allocation.symbolic_cell = None;
                allocation.active_union = value.active_union;
                allocation.basis.trust.extend(value.trust.iter().cloned());
            }
            state.contents.insert((pointer.allocation, offset), value);
            return;
        };
        if let Some(allocation) = state.allocations.get_mut(&pointer.allocation) {
            if offset == 0 && allocation.extent == Some(size.bytes) {
                allocation.initialized = Truth::Yes;
                allocation.initialized_type = Some(ty);
                allocation.active_union = value.active_union;
            }
            allocation.raw_touched = true;
            allocation.symbolic_cell = None;
            allocation.basis.trust.extend(value.trust.iter().cloned());
            if allocation.initialized_ranges.len() < 256 {
                allocation
                    .initialized_ranges
                    .insert((offset, size.bytes, ty.0));
                allocation.uninitialized_ranges.retain(|&(start, bytes)| {
                    start.saturating_add(bytes) <= offset
                        || start >= offset.saturating_add(size.bytes)
                });
            }
        }
        if let AllocationId::Local(local) = pointer.allocation {
            if offset == 0 {
                state.values[local as usize] = value;
            }
        } else {
            state.contents.insert((pointer.allocation, offset), value);
        }
    }

    pub(super) fn unknown_range_write(&self, id: AllocationId, state: &mut State) {
        state.memory_write();
        if let Some(allocation) = state.allocations.get_mut(&id) {
            allocation.initialized = Truth::Unknown;
            allocation.initialized_type = None;
            allocation.raw_touched = true;
            allocation.active_union = None;
            allocation.initialized_ranges.clear();
            allocation.uninitialized_ranges.clear();
            allocation.symbolic_cell = None;
        }
        if let AllocationId::Local(local) = id {
            state.local_mut(LocalId(local)).havoc();
        }
        state
            .contents
            .retain(|(allocation, _), _| *allocation != id);
    }
}

fn byte_distance(count: &Value, size: Option<Size>) -> Option<Affine> {
    count.amount()?.scale(size?.bytes.into())
}

fn read_pointer(pointer: &Pointer, state: &State) -> Value {
    if pointer.expired {
        return Value::default();
    }
    match pointer.allocation {
        AllocationId::Local(local) if pointer.offset == Some(0) => {
            state.values[local as usize].clone()
        }
        _ => pointer
            .offset
            .and_then(|offset| state.contents.get(&(pointer.allocation, offset)))
            .cloned()
            .unwrap_or_default(),
    }
}

fn fan_out(exit: &Terminator, state: State) -> Vec<(BlockId, State)> {
    let mut targets = exit.successors();
    let Some(last) = targets.next_back() else {
        return Vec::new();
    };
    let mut edges: Vec<_> = targets.map(|next| (next, state.clone())).collect();
    edges.push((last, state));
    edges
}

fn retain_child(value: &mut Value, basis: Basis) {
    if let Some(pointer) = &mut value.pointer {
        pointer.raw = false;
        pointer.ancestors.insert(pointer.basis.event);
        pointer.basis = basis.clone();
    }
    for field in value.fields.values_mut() {
        retain_child(field, basis.clone());
    }
}
