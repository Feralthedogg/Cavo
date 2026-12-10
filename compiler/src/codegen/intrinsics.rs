use super::{body::Emitter, *};
use crate::contracts::Intrinsic as I;

impl Emitter<'_, '_> {
    pub fn intrinsic(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
        block: &mir::Block,
    ) -> Result<(), Error> {
        if crate::supervised::intrinsic(role) {
            return self.supervised_intrinsic(role, arguments, destination, labels);
        }
        if crate::task_local::intrinsic(role) {
            return self.local_intrinsic(role, arguments, destination, labels);
        }
        if matches!(role, I::TimeNow | I::TimeSleep | I::RwPause) {
            return self.time_intrinsic(arguments, destination, labels, role);
        }
        if role == I::SelectWait {
            return self.select_intrinsic(arguments, destination, labels);
        }
        if crate::channel::intrinsic(role) {
            return self.channel_intrinsic(role, arguments, destination, labels);
        }
        if crate::locks::intrinsic(role) {
            return self.lock_intrinsic(role, arguments, destination, labels);
        }
        if crate::shared::intrinsic(role) {
            return self.shared_intrinsic(role, arguments, destination, labels);
        }
        if crate::cell::intrinsic(role) {
            return self.cell_intrinsic(role, arguments, destination, &labels[0]);
        }
        if crate::atomic::intrinsic(role) {
            return self.atomic_intrinsic(
                role,
                arguments,
                destination,
                &labels[0],
                &block.statements,
            );
        }
        if crate::sys_io::intrinsic(role) {
            return self.sys_io_intrinsic(role, arguments, destination, labels);
        }
        match role {
            I::Simd(operation) => return self.simd(operation, arguments, destination, &labels[0]),
            I::Scalar(operation) => {
                return self.std_scalar(operation, arguments, destination, &labels[0]);
            }
            I::ExecutorNew
            | I::ExecutorSpawn
            | I::LocalSpawnerCurrent
            | I::LocalSpawn
            | I::SupervisorNew
            | I::SupervisorSpawn
            | I::SupervisorCancel
            | I::SupervisorWait
            | I::ObservationJoin
            | I::ObservationCancel => unreachable!("supervised handled above"),
            I::LocalKeyNew | I::LocalSet | I::LocalGet | I::LocalTake => {
                unreachable!("task-local handled above")
            }
            I::TimeNow | I::TimeSleep | I::RwPause => unreachable!("time handled above"),
            I::SelectWait => unreachable!("select handled above"),
            I::ChannelNew | I::ChannelSend | I::ChannelRecv | I::ChannelClone | I::ChannelClose => {
                unreachable!("channel role handled above")
            }
            I::MutexNew
            | I::MutexLock
            | I::MutexLockUntil
            | I::GuardGet
            | I::GuardGetMut
            | I::RwReadView
            | I::CondvarNew
            | I::CondvarWait
            | I::CondvarNotifyOne
            | I::CondvarNotifyAll => unreachable!("lock dispatch precedes raw operations"),
            I::SharedNew
            | I::SharedGet
            | I::SharedPtrEq
            | I::SharedClone
            | I::SharedDowngrade
            | I::WeakClone
            | I::WeakUpgrade => unreachable!("shared dispatch precedes raw operations"),
            I::CellNew | I::CellGet | I::CellSet | I::CellReplace | I::CellIntoInner => {
                unreachable!("Cell dispatched before raw operations")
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
            | I::AtomicFence => unreachable!("atomic dispatch precedes raw memory"),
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
                return self.vector_intrinsic(role, arguments, destination, &labels[0]);
            }
            I::OwnedNew | I::OwnedBorrow | I::OwnedBorrowMut | I::OwnedTake => {
                return self.owned_intrinsic(role, arguments, destination, &labels[0]);
            }
            I::CharCodepoint => {
                let (_, value) = self.scalar(&arguments[0])?;
                let target = self.address(destination)?;
                self.store_scalar(&target.pointer, target.ty, &value)?;
            }
            I::CharFromCodepoint => {
                return self.char_from_codepoint(&arguments[0], destination, &labels[0]);
            }
            I::FormatInteger => return self.format_integer(arguments, destination, &labels[0]),
            I::FormatPrepare => return self.format_prepare(arguments, destination, &labels[0]),
            I::IoWriteFormat | I::IoWriteStyled => {
                return self.io_format(role, arguments, destination, labels);
            }
            I::MemReplace | I::Exchange => return self.exchange(arguments, destination, labels),
            I::MemSwap => return self.swap(arguments, labels),
            I::SliceSwap => return self.slice_swap(arguments, labels),
            I::SliceSplitMut => return self.slice_split_mut(arguments, destination, &labels[0]),
            I::SliceDisjointMut => {
                return self.slice_disjoint_mut(arguments, destination, &labels[0]);
            }
            I::SliceRange => return self.slice_range(arguments, destination, &labels[0]),
            I::Panic | I::Assert => {
                return self.panic_intrinsic(role, arguments, labels, block.span);
            }
            I::IoWrite | I::IoWriteInteger | I::IoWriteBytes => {
                return self.io_output(role, arguments, destination, labels);
            }
            I::System(_)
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
            | I::SysIsTimeout
            | I::SysHashSeed => unreachable!("sys_io handled above"),
            I::TaskJoin => return self.task_join(arguments, destination, labels),
            I::TaskCancel => return self.task_cancel(arguments, labels),
            // The record keeps the result; the scope drain drops it after the
            // child has actually terminated.
            I::TaskIgnore => {}
            I::Length => self.intrinsic_length(&arguments[0], destination)?,
            I::StrBytes => self.str_bytes(&arguments[0], destination)?,
            I::StrFromUtf8 => return self.str_from_utf8(&arguments[0], destination, labels),
            I::StringAsStr => self.string_as_str(&arguments[0], destination)?,
            I::AsPtr | I::AsMutPtr => {
                let (_, pointer) = self.scalar(&arguments[0])?;
                let destination = self.address(destination)?;
                self.store_scalar(&destination.pointer, destination.ty, &pointer)?;
            }
            I::SlicePtr => return self.checked_slice_pointer(arguments, destination, labels),
            I::Read | I::ReadUnaligned | I::Take => {
                let (_, pointer) = self.scalar(&arguments[0])?;
                let destination = self.address(destination)?;
                self.copy(
                    &destination.pointer,
                    &pointer,
                    self.module.layout(destination.ty)?.size,
                )?;
            }
            I::Initialize | I::Replace | I::WriteUnaligned => {
                let (ty, pointer) = self.scalar(&arguments[0])?;
                let Ty::Pointer { inner, .. } = self.module.program.hir.types.get(ty) else {
                    return Err(self.error("raw write is missing its element type"));
                };
                self.copy_operand(&pointer, &arguments[1], *inner)?;
            }
            I::Allocate => return self.allocate(&arguments[0], destination, labels),
            I::Deallocate => {
                let (_, pointer) = self.scalar(&arguments[0])?;
                self.module
                    .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
                self.ir
                    .line(format!("call void @cavo_rt_free(ptr {pointer})"));
            }
            I::Offset => return self.pointer_offset(arguments, destination, labels),
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn intrinsic_length(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
    ) -> Result<(), Error> {
        let length = match argument {
            mir::Operand::Copy(place) | mir::Operand::Move(place) => {
                self.length(&place.clone().project(mir::Projection::Deref))?
            }
            mir::Operand::Constant { value, .. } => match value.literal_bytes() {
                Some(bytes) => bytes.len().to_string(),
                None => self.slice_header(argument)?.1,
            },
            _ => return Err(self.error("length intrinsic has no reference storage")),
        };
        let destination = self.address(destination)?;
        self.store_scalar(&destination.pointer, destination.ty, &length)
    }

    fn allocate(
        &mut self,
        count: &mir::Operand,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, count) = self.scalar(count)?;
        let destination = self.address(destination)?;
        let Ty::Pointer { inner, .. } = self.module.program.hir.types.get(destination.ty) else {
            return Err(self.error("allocation result is not a raw pointer"));
        };
        let layout = self.module.layout(*inner)?;
        let (size, alignment) = (layout.size, layout.alignment);
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        let pointer = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 {count}, i64 {size}, i64 {alignment})"
        ));
        let failed = self.ir.temp(format!("icmp eq ptr {pointer}, null"));
        let success = self.ir.fresh("allocation_ok");
        self.ir.line(format!(
            "br i1 {failed}, label %{}, label %{success}",
            labels[1]
        ));
        self.ir.start(&success);
        self.store_scalar(&destination.pointer, destination.ty, &pointer)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn pointer_offset(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (ty, pointer) = self.scalar(&arguments[0])?;
        let (_, count) = self.scalar(&arguments[1])?;
        let Ty::Pointer { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("pointer offset lacks its element type"));
        };
        let size = self.module.layout(*inner)?.size;
        let (bad, bytes) = self.overflow(
            crate::syntax::ast::BinaryOp::Multiply,
            "i64",
            false,
            &count,
            &size.to_string(),
        )?;
        let success = self.ir.fresh("pointer_offset_ok");
        self.ir.line(format!(
            "br i1 {bad}, label %{}, label %{success}",
            labels[1]
        ));
        self.ir.start(&success);
        let bytes = bytes.expect("checked multiplication result");
        let pointer = self
            .ir
            .temp(format!("getelementptr i8, ptr {pointer}, i64 {bytes}"));
        let destination = self.address(destination)?;
        self.store_scalar(&destination.pointer, destination.ty, &pointer)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn checked_slice_pointer(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (data, length, element) = self.slice_header(&arguments[0])?;
        let (_, index) = self.scalar(&arguments[1])?;
        let stride = self.module.layout(element)?.size;
        let within = self.ir.temp(format!("icmp ult i64 {index}, {length}"));
        let success = self.ir.fresh("slice_pointer_ok");
        self.ir.line(format!(
            "br i1 {within}, label %{success}, label %{}",
            labels[1]
        ));
        self.ir.start(&success);
        let bytes = self.ir.temp(format!("mul i64 {index}, {stride}"));
        let pointer = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {bytes}"));
        let destination = self.address(destination)?;
        self.store_scalar(&destination.pointer, destination.ty, &pointer)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
}
