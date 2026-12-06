use super::*;
use cavo_compiler::contracts::Intrinsic as I;

impl Machine<'_> {
    pub(super) fn intrinsic(
        &mut self,
        role: I,
        arguments: Vec<Value>,
        result: TyId,
    ) -> Result<Outcome> {
        self.tick()?;
        if let I::Scalar(operation) = role {
            return self
                .scalar_intrinsic(operation, &arguments, result)
                .map(Outcome::Returned);
        }
        if matches!(role, I::System(_)) {
            return Err(Error::Unsupported("system calls require native execution"));
        }
        let first = arguments
            .first()
            .ok_or(Error::Undefined("intrinsic argument"))?;
        let value = match role {
            I::Scalar(_) | I::System(_) => {
                unreachable!("scalar and system dispatch precede operands")
            }
            I::Simd(operation) => self.simd(operation, &arguments, result)?,
            I::ExecutorNew
            | I::ExecutorSpawn
            | I::LocalSpawnerCurrent
            | I::LocalSpawn
            | I::SupervisorNew
            | I::SupervisorSpawn
            | I::SupervisorCancel
            | I::SupervisorWait
            | I::ObservationJoin
            | I::ObservationCancel => {
                return Err(Error::Unsupported(
                    "supervised tasks require native LLAM execution",
                ));
            }
            I::LocalKeyNew | I::LocalSet | I::LocalGet | I::LocalTake => {
                return Err(Error::Unsupported("task locals require native execution"));
            }
            I::TimeNow | I::TimeSleep => {
                return Err(Error::Unsupported("time requires native execution"));
            }
            I::SelectWait => {
                return Err(Error::Unsupported("select requires native LLAM execution"));
            }
            I::ChannelNew | I::ChannelSend | I::ChannelRecv | I::ChannelClone | I::ChannelClose => {
                return Err(Error::Unsupported("channels require native LLAM execution"));
            }
            I::MutexNew
            | I::MutexLock
            | I::MutexLockUntil
            | I::GuardGet
            | I::GuardGetMut
            | I::RwReadView
            | I::RwPause
            | I::CondvarNew
            | I::CondvarWait
            | I::CondvarNotifyOne
            | I::CondvarNotifyAll => {
                return Err(Error::Unsupported("locks require native LLAM execution"));
            }
            I::SharedNew
            | I::SharedGet
            | I::SharedClone
            | I::SharedDowngrade
            | I::SharedPtrEq
            | I::WeakClone
            | I::WeakUpgrade => {
                return Err(Error::Unsupported(
                    "shared ownership requires native execution",
                ));
            }
            I::CellNew | I::CellGet | I::CellSet | I::CellReplace | I::CellIntoInner => {
                return Err(Error::Unsupported("Cell storage requires native execution"));
            }
            I::AtomicNew
            | I::AtomicLoad
            | I::AtomicStore
            | I::AtomicSwap
            | I::AtomicCompareExchange
            | I::AtomicFetchAdd
            | I::AtomicFetchSub
            | I::AtomicFetchAnd
            | I::AtomicFetchOr
            | I::AtomicFetchXor
            | I::AtomicFence => {
                return Err(Error::Unsupported(
                    "atomic storage requires native execution",
                ));
            }
            I::VectorNew
            | I::VectorWithCapacity
            | I::VectorLength
            | I::VectorCapacity
            | I::VectorExtendBytes
            | I::VectorReserve
            | I::VectorReserveExactBytes
            | I::VectorPush
            | I::VectorPop
            | I::VectorIterNext
            | I::VectorGet
            | I::VectorGetMut
            | I::VectorSlice
            | I::VectorSliceMut
            | I::VectorClear
            | I::VectorClearIter
            | I::VectorTruncate => {
                return Err(Error::Unsupported(
                    "dynamic vector storage requires native execution",
                ));
            }
            I::OwnedNew | I::OwnedBorrow | I::OwnedBorrowMut | I::OwnedTake => {
                return Err(Error::Unsupported(
                    "owned storage requires native execution",
                ));
            }
            I::StrFromUtf8 => {
                return Err(Error::Unsupported(
                    "UTF-8 validation requires native execution",
                ));
            }
            I::StringAsStr => {
                return Err(Error::Unsupported("owned string requires native execution"));
            }
            I::MemReplace | I::Exchange => {
                let pointer = first.address()?;
                let address = Address {
                    pointer,
                    ty: result,
                    metadata: None,
                    variant: None,
                };
                let previous = self.read(&address)?;
                self.write(&address, &arguments[1])?;
                previous
            }
            I::MemSwap => {
                let left = self.reference_target(first)?;
                let right = self.reference_target(&arguments[1])?;
                let previous = self.read(&left)?;
                let replacement = self.read(&right)?;
                self.write(&left, &replacement)?;
                self.write(&right, &previous)?;
                Value::unit()
            }
            I::SliceSwap => {
                let slice = self.reference_target(first)?;
                let Ty::Slice(element) = self.program.hir.types.get(slice.ty) else {
                    return Err(Error::Undefined("slice_swap requires slice reference"));
                };
                let element = *element;
                let length = self.length(&slice)?;
                let left = arguments[1].unsigned()? as u64;
                let right = arguments[2].unsigned()? as u64;
                if left >= length || right >= length {
                    return Ok(Outcome::Aborted);
                }
                if left != right {
                    let stride = self.layout(element)?.size;
                    let left_addr = Address {
                        pointer: self.memory.offset(&slice.pointer, left * stride)?,
                        ty: element,
                        metadata: None,
                        variant: None,
                    };
                    let right_addr = Address {
                        pointer: self.memory.offset(&slice.pointer, right * stride)?,
                        ty: element,
                        metadata: None,
                        variant: None,
                    };
                    let previous = self.read(&left_addr)?;
                    let replacement = self.read(&right_addr)?;
                    self.write(&left_addr, &replacement)?;
                    self.write(&right_addr, &previous)?;
                }
                Value::unit()
            }
            I::Panic => return Ok(Outcome::Panicked),
            I::IoWrite
            | I::IoWriteInteger
            | I::IoWriteBytes
            | I::IoWriteFormat
            | I::IoWriteStyled
            | I::EnvArgsLen
            | I::EnvArgLen
            | I::EnvArgCopy
            | I::EnvVarLen
            | I::EnvVarCopy
            | I::SysRead
            | I::SysNetRead
            | I::SysWrite
            | I::SysNetWrite
            | I::SysClose
            | I::SysFsOpen
            | I::SysFsStat
            | I::SysFsRemove
            | I::SysFsSync
            | I::SysFsControl
            | I::SysFsReadAt
            | I::SysFsWriteAt
            | I::SysFsRename
            | I::SysFsSyncDir
            | I::SysFsCreateDir
            | I::SysFsReadDir
            | I::SysNetBind
            | I::SysNetLocalPort
            | I::SysNetAccept
            | I::SysNetConnect
            | I::SysNetResolve
            | I::SysUdpBind
            | I::SysUdpSend
            | I::SysUdpRecv
            | I::SysProcessStatus
            | I::SysProcessOutput
            | I::SysHashSeed
            | I::SysIsTimeout => {
                return Err(Error::Undefined(
                    "native I/O is not modeled by the reference interpreter",
                ));
            }
            I::FormatInteger => self.format_integer(&arguments, result)?,
            I::CharCodepoint => Value::bits(result, first.unsigned()?),
            I::CharFromCodepoint => self.char_from_codepoint(first, result)?,
            I::SliceSplitMut => self.split_slice(first, &arguments[1], result)?,
            I::SliceDisjointMut => self.disjoint_elements(first, &arguments[1..], result)?,
            I::SliceRange => self.slice_range(first, &arguments[1..], result)?,
            I::FormatPrepare => self.prepare_format(&arguments, result)?,
            I::Assert => {
                if first.unsigned()? == 0 {
                    return Ok(Outcome::Panicked);
                }
                Value::unit()
            }
            I::AsPtr | I::AsMutPtr | I::StrBytes => Value {
                ty: result,
                kind: first.kind.clone(),
            },
            I::Length => {
                let address = self.reference_target(first)?;
                Value::bits(result, self.length(&address)?.into())
            }
            I::SlicePtr => return self.slice_pointer(first, &arguments[1], result),
            I::Allocate => return self.allocate_intrinsic(first, result),
            I::Offset => return self.offset_intrinsic(&arguments, result),
            I::Deallocate => {
                let pointer = first.address()?;
                self.memory.free(&pointer)?;
                self.events.push(Event::Freed(pointer.allocation));
                Value::unit()
            }
            I::Read | I::ReadUnaligned | I::Take => self.raw_read(role, first, result)?,
            I::Initialize | I::Replace | I::WriteUnaligned => self.raw_write(role, &arguments)?,
            I::TaskJoin => return self.join_task(first, result),
            I::TaskCancel | I::TaskIgnore => self.task_intrinsic(role, first)?,
        };
        Ok(Outcome::Returned(value))
    }

    fn char_from_codepoint(&self, value: &Value, result: TyId) -> Result<Value> {
        let Some(scalar) = char::from_u32(value.unsigned()? as u32) else {
            return self.variant(result, "None", Vec::new());
        };
        let scalar = Value::bits(TyId::CHAR, scalar as u128);
        self.variant(result, "Some", vec![scalar])
    }

    fn split_slice(&self, value: &Value, midpoint: &Value, result: TyId) -> Result<Value> {
        let slice = self.reference_target(value)?;
        let length = self.length(&slice)?;
        let midpoint = midpoint.unsigned()? as u64;
        if midpoint > length {
            return self.variant(result, "None", Vec::new());
        }
        let (ty, [left, right]) = self.view_pair_type(result)?;
        let parts = Value {
            ty,
            kind: ValueKind::Fields(vec![
                self.slice_window(&slice, left, 0, midpoint)?,
                self.slice_window(&slice, right, midpoint, length - midpoint)?,
            ]),
        };
        self.variant(result, "Some", vec![parts])
    }

    fn disjoint_elements(
        &mut self,
        value: &Value,
        indices: &[Value],
        result: TyId,
    ) -> Result<Value> {
        let slice = self.reference_target(value)?;
        let first = indices[0].unsigned()? as u64;
        let second = indices[1].unsigned()? as u64;
        let (lower, upper) = (first.min(second), first.max(second));
        if lower == upper || upper >= self.length(&slice)? {
            return self.variant(result, "None", Vec::new());
        }
        let (ty, [left, right]) = self.view_pair_type(result)?;
        let lower = self.element_address(&slice, lower)?;
        let upper = self.element_address(&slice, upper)?;
        let pair = Value {
            ty,
            kind: ValueKind::Fields(vec![
                Value::pointer(left, lower.pointer, None),
                Value::pointer(right, upper.pointer, None),
            ]),
        };
        self.variant(result, "Some", vec![pair])
    }

    fn view_pair_type(&self, result: TyId) -> Result<(TyId, [TyId; 2])> {
        let ty = self.variant_field_type(result, "Some", 0)?;
        let layout::Kind::Record { fields, .. } = &self.layout(ty)?.kind else {
            return Err(Error::Undefined("expected slice view pair"));
        };
        let [left, right] = fields.as_slice() else {
            return Err(Error::Undefined("slice view pair must contain two fields"));
        };
        Ok((ty, [left.ty, right.ty]))
    }

    fn slice_range(&self, value: &Value, range: &[Value], result: TyId) -> Result<Value> {
        let slice = self.reference_target(value)?;
        let start = range[0].unsigned()? as u64;
        let end = range[1].unsigned()? as u64;
        let length = self.length(&slice)?;
        if start > end || end > length {
            return self.variant(result, "None", Vec::new());
        }
        if slice.ty == TyId::STR
            && (!self.str_boundary(&slice, length, start)?
                || !self.str_boundary(&slice, length, end)?)
        {
            return self.variant(result, "None", Vec::new());
        }
        let ty = self.variant_field_type(result, "Some", 0)?;
        let view = self.slice_window(&slice, ty, start, end - start)?;
        self.variant(result, "Some", vec![view])
    }

    fn str_boundary(&self, text: &Address, length: u64, index: u64) -> Result<bool> {
        if index == length {
            return Ok(true);
        }
        let pointer = self.memory.offset(&text.pointer, index)?;
        let byte = self.memory.read_bytes(&pointer, 1)?[0];
        Ok(byte & 0b1100_0000 != 0b1000_0000)
    }

    fn slice_window(&self, slice: &Address, ty: TyId, start: u64, length: u64) -> Result<Value> {
        let stride = match self.program.hir.types.get(slice.ty) {
            Ty::Slice(element) => self.layout(*element)?.size,
            Ty::Str => 1,
            _ => return Err(Error::Undefined("expected slice view")),
        };
        if stride == 0 && start != 0 && length != 0 {
            return Err(Error::Unsupported("translated zero-sized slice windows"));
        }
        let offset = start
            .checked_mul(stride)
            .ok_or(Error::Undefined("slice offset overflow"))?;
        let pointer = self.memory.offset(&slice.pointer, offset)?;
        Ok(Value::pointer(ty, pointer, Some(Metadata::Length(length))))
    }

    fn format_integer(&mut self, arguments: &[Value], result: TyId) -> Result<Value> {
        let address = self.reference_target(&arguments[0])?;
        let value = &arguments[1];
        let raw = value.unsigned()?;
        let text = if matches!(
            self.program.hir.types.get(value.ty),
            Ty::Integer { signed: true, .. }
        ) {
            (raw as i128).to_string()
        } else {
            raw.to_string()
        };
        if text.len() as u64 > self.length(&address)? {
            return Ok(Value::bits(result, 0));
        }
        for (index, byte) in text.bytes().enumerate() {
            let pointer = self.memory.offset(&address.pointer, index as u64)?;
            self.write_word(&pointer, 1, byte.into())?;
        }
        Ok(Value::bits(result, text.len() as u128))
    }

    fn allocate_intrinsic(&mut self, count: &Value, result: TyId) -> Result<Outcome> {
        let Ty::Pointer { inner, .. } = self.program.hir.types.get(result) else {
            return Err(Error::Undefined("allocation result type"));
        };
        let size = self.layout(*inner)?.size;
        let Some(bytes) = count
            .unsigned()?
            .checked_mul(size.into())
            .and_then(|bytes| u64::try_from(bytes).ok())
        else {
            return Ok(Outcome::Panicked);
        };
        let pointer = self.memory.heap(bytes)?;
        Ok(Outcome::Returned(Value::pointer(result, pointer, None)))
    }

    fn offset_intrinsic(&mut self, arguments: &[Value], result: TyId) -> Result<Outcome> {
        let first = &arguments[0];
        let Ty::Pointer { inner, .. } = self.program.hir.types.get(first.ty) else {
            return Err(Error::Undefined("offset input type"));
        };
        let size = self.layout(*inner)?.size;
        let count = arguments
            .get(1)
            .ok_or(Error::Undefined("offset count"))?
            .unsigned()?;
        let Some(bytes) = count
            .checked_mul(size.into())
            .and_then(|bytes| u64::try_from(bytes).ok())
        else {
            return Ok(Outcome::Panicked);
        };
        Ok(Outcome::Returned(Value::pointer(
            result,
            self.memory.offset(&first.address()?, bytes)?,
            None,
        )))
    }

    fn slice_pointer(&mut self, value: &Value, index: &Value, result: TyId) -> Result<Outcome> {
        let slice = self.reference_target(value)?;
        let length = self.length(&slice)?;
        let index = index.unsigned()?;
        if index >= u128::from(length) {
            return Ok(Outcome::Panicked); // The MIR failure edge aborts.
        }
        let element = self.element_address(&slice, index as u64)?;
        Ok(Outcome::Returned(Value::pointer(
            result,
            element.pointer,
            None,
        )))
    }

    fn raw_write(&mut self, role: I, arguments: &[Value]) -> Result<Value> {
        let first = &arguments[0];
        let Ty::Pointer { inner, .. } = self.program.hir.types.get(first.ty) else {
            return Err(Error::Undefined("raw write input type"));
        };
        let ty = *inner;
        let value = arguments
            .get(1)
            .ok_or(Error::Undefined("raw write value"))?;
        let pointer = first.address()?;
        if role != I::WriteUnaligned {
            self.memory
                .check(&pointer, self.layout(ty)?.size, self.layout(ty)?.alignment)?;
        }
        let address = Address {
            pointer,
            ty,
            metadata: None,
            variant: None,
        };
        if role == I::Replace {
            self.read(&address)?;
        }
        self.write(&address, value)?;
        Ok(Value::unit())
    }

    fn task_intrinsic(&mut self, role: I, value: &Value) -> Result<Value> {
        if role == I::TaskCancel {
            let address = self.reference_target(value)?;
            let ValueKind::Task(task) = self.read(&address)?.kind else {
                return Err(Error::Undefined("invalid task handle"));
            };
            if self.tasks.get(task).is_none() {
                return Err(Error::Undefined("invalid task record"));
            }
            // This deterministic schedule completes children before their
            // parent resumes; a later cancellation cannot change that result.
        } else {
            let ValueKind::Task(task) = value.kind else {
                return Err(Error::Undefined("invalid task handle"));
            };
            self.observe_task(task, false)?;
        }
        Ok(Value::unit())
    }

    fn raw_read(&mut self, role: I, first: &Value, result: TyId) -> Result<Value> {
        let pointer = first.address()?;
        if role != I::ReadUnaligned {
            self.memory.check(
                &pointer,
                self.layout(result)?.size,
                self.layout(result)?.alignment,
            )?;
        }
        let address = Address {
            pointer,
            ty: result,
            metadata: None,
            variant: None,
        };
        let value = self.read(&address)?;
        if role == I::Take {
            self.memory
                .invalidate(&address.pointer, self.layout(result)?.size)?;
        }
        Ok(value)
    }

    pub(super) fn reference_target(&self, value: &Value) -> Result<Address> {
        let Ty::Reference { inner, .. } = self.program.hir.types.get(value.ty) else {
            return Err(Error::Undefined("expected reference"));
        };
        let metadata = match value.kind {
            ValueKind::Pointer { metadata, .. } => metadata,
            _ => None,
        };
        Ok(Address {
            pointer: value.address()?,
            ty: *inner,
            metadata,
            variant: None,
        })
    }

    pub(super) fn spawn_branch(
        &mut self,
        exit: &mir::Terminator,
        frame: &mut Frame<'_>,
    ) -> Result<usize> {
        let mir::Terminator::Spawn {
            callee,
            arguments,
            registry,
            destination,
            ..
        } = exit
        else {
            return Err(Error::Undefined("invalid spawn"));
        };
        if self.tasks.len() >= self.limits.objects {
            return Err(Error::Limit("task budget"));
        }
        let ValueKind::Function(definition) = self.operand(callee, frame)?.kind else {
            return Err(Error::Undefined("invalid child entry"));
        };
        let arguments = arguments
            .iter()
            .map(|argument| self.operand(argument, frame))
            .collect::<Result<_>>()?;
        let index = self.tasks.len();
        self.tasks.push(Task {
            outcome: None,
            observed: false,
        });
        let outcome = self.invoke(definition, arguments)?;
        if outcome == Outcome::Aborted {
            return Err(Error::Trap("child aborted"));
        }
        self.tasks[index].outcome = Some(outcome);
        frame
            .registries
            .get_mut(registry)
            .ok_or(Error::Undefined("spawn outside a live registry"))?
            .push(index);
        let address = self.place(destination, frame)?;
        let task_ty = self.variant_field_type(address.ty, "Ok", 0)?;
        let task = Value {
            ty: task_ty,
            kind: ValueKind::Task(index),
        };
        let admission = self.variant(address.ty, "Ok", vec![task])?;
        self.write(&address, &admission)?;
        Ok(0)
    }

    fn join_task(&mut self, value: &Value, result: TyId) -> Result<Outcome> {
        let ValueKind::Task(task) = value.kind else {
            return Err(Error::Undefined("join input is not a task"));
        };
        let outcome = self
            .observe_task(task, true)?
            .ok_or(Error::Undefined("task already observed"))?;
        let value = match outcome {
            Outcome::Returned(value) => self.variant(result, "Ok", vec![value])?,
            Outcome::Panicked | Outcome::Cancelled => {
                let error = self.variant_field_type(result, "Err", 0)?;
                let error = self.variant(
                    error,
                    if outcome == Outcome::Panicked {
                        "Panicked"
                    } else {
                        "Cancelled"
                    },
                    vec![],
                )?;
                self.variant(result, "Err", vec![error])?
            }
            Outcome::Aborted => return Ok(Outcome::Aborted),
        };
        Ok(Outcome::Returned(value))
    }

    pub(super) fn observe_task(&mut self, task: usize, keep: bool) -> Result<Option<Outcome>> {
        let record = self
            .tasks
            .get_mut(task)
            .ok_or(Error::Undefined("invalid task observation"))?;
        if record.observed {
            return Err(Error::Undefined("task observation used twice"));
        }
        record.observed = true;
        let outcome = record
            .outcome
            .take()
            .ok_or(Error::Undefined("task has not completed"))?;
        if keep {
            return Ok(Some(outcome));
        }
        if let Outcome::Returned(value) = outcome {
            self.drop_value(value)?;
        }
        Ok(None)
    }

    pub(super) fn release_observation(&mut self, task: usize) -> Result<()> {
        let record = self
            .tasks
            .get_mut(task)
            .ok_or(Error::Undefined("invalid task observation"))?;
        if record.observed {
            return Err(Error::Undefined("task observation used twice"));
        }
        // Releasing a handle never takes the registry's result or its lifetime
        // responsibility. Drain and explicit ignore/join own result disposal.
        record.observed = true;
        Ok(())
    }

    pub(super) fn drain(&mut self, registry: mir::LocalId, frame: &mut Frame<'_>) -> Result<bool> {
        let tasks = frame
            .registries
            .remove(&registry)
            .ok_or(Error::Undefined("registry drained twice"))?;
        for task in tasks {
            if let Some(Outcome::Returned(value)) = self.tasks[task].outcome.take() {
                self.drop_value(value)?;
            }
        }
        Ok(true)
    }

    pub(super) fn variant(&self, ty: TyId, name: &str, values: Vec<Value>) -> Result<Value> {
        let layout::Kind::Enum { ref variants, .. } = self.layout(ty)?.kind else {
            return Err(Error::Undefined("expected result enum"));
        };
        let definition = variants
            .iter()
            .find(|variant| {
                self.symbols
                    .get(self.program.hir.definitions[variant.definition].name)
                    == name
            })
            .ok_or(Error::Undefined("missing result variant"))?
            .definition;
        Ok(Value {
            ty,
            kind: ValueKind::Variant(definition, values),
        })
    }
    fn variant_field_type(&self, ty: TyId, name: &str, index: usize) -> Result<TyId> {
        let layout::Kind::Enum { ref variants, .. } = self.layout(ty)?.kind else {
            return Err(Error::Undefined("expected result enum"));
        };
        variants
            .iter()
            .find(|variant| {
                self.symbols
                    .get(self.program.hir.definitions[variant.definition].name)
                    == name
            })
            .and_then(|variant| variant.fields.get(index))
            .map(|field| field.ty)
            .ok_or(Error::Undefined("missing result payload"))
    }
}
