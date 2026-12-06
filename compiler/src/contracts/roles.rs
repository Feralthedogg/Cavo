//! Compiler roles are declarations of built-in semantics, never user function
//! names. The same structural checks run before registration and at HIR gates.
use super::*;
use crate::types::{Ty, TyId, TypeContext};

fn same(types: &TypeContext, left: TyId, right: TyId) -> bool {
    types.compatible(left, right) && types.region_invariant(left, right)
}

pub(crate) fn intrinsic_shape(types: &TypeContext, ty: TyId, role: Intrinsic) -> bool {
    let Ty::Function {
        parameters, result, ..
    } = types.get(ty)
    else {
        return false;
    };
    let usize_ty = |ty| {
        matches!(
            types.get(ty),
            Ty::Integer {
                signed: false,
                bits: 0
            }
        )
    };
    let first = parameters.first().map(|&ty| types.get(ty));
    match role {
        Intrinsic::Simd(operation) => crate::simd::shape(types, parameters, *result, operation),
        Intrinsic::Scalar(operation) => {
            crate::std_scalar::shape(types, parameters, *result, operation)
        }
        Intrinsic::System(operation) => {
            crate::std_system::shape(types, parameters, *result, operation)
        }
        Intrinsic::LocalKeyNew
        | Intrinsic::LocalSet
        | Intrinsic::LocalGet
        | Intrinsic::LocalTake => true,
        Intrinsic::ExecutorNew
        | Intrinsic::ExecutorSpawn
        | Intrinsic::LocalSpawnerCurrent
        | Intrinsic::LocalSpawn
        | Intrinsic::SupervisorNew
        | Intrinsic::SupervisorSpawn
        | Intrinsic::SupervisorCancel
        | Intrinsic::SupervisorWait
        | Intrinsic::ObservationJoin
        | Intrinsic::ObservationCancel => true,
        Intrinsic::TimeNow | Intrinsic::TimeSleep | Intrinsic::RwPause => true,
        Intrinsic::SelectWait => true,
        Intrinsic::ChannelNew
        | Intrinsic::ChannelSend
        | Intrinsic::ChannelRecv
        | Intrinsic::ChannelClone
        | Intrinsic::ChannelClose => true,
        Intrinsic::MutexNew
        | Intrinsic::MutexLock
        | Intrinsic::MutexLockUntil
        | Intrinsic::GuardGet
        | Intrinsic::GuardGetMut
        | Intrinsic::RwReadView
        | Intrinsic::CondvarNew
        | Intrinsic::CondvarWait
        | Intrinsic::CondvarNotifyOne
        | Intrinsic::CondvarNotifyAll => true,
        Intrinsic::SharedNew
        | Intrinsic::SharedGet
        | Intrinsic::SharedPtrEq
        | Intrinsic::SharedClone
        | Intrinsic::SharedDowngrade
        | Intrinsic::WeakClone
        | Intrinsic::WeakUpgrade => true,
        Intrinsic::CellNew
        | Intrinsic::CellGet
        | Intrinsic::CellSet
        | Intrinsic::CellReplace
        | Intrinsic::CellIntoInner => true,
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
        | Intrinsic::AtomicFence => true,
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
        | Intrinsic::VectorTruncate => true,
        Intrinsic::OwnedNew
        | Intrinsic::OwnedBorrow
        | Intrinsic::OwnedBorrowMut
        | Intrinsic::OwnedTake => parameters.len() == 1,
        Intrinsic::MemReplace => {
            parameters.len() == 2
                && matches!(first, Some(Ty::Reference { inner, mutable: true, .. }) if same(types, *inner, parameters[1]) && same(types, *inner, *result))
        }
        Intrinsic::MemSwap => {
            parameters.len() == 2
                && *result == TyId::VOID
                && matches!((first, types.get(parameters[1])), (Some(Ty::Reference { inner: a, mutable: true, .. }), Ty::Reference { inner: b, mutable: true, .. }) if same(types, *a, *b))
        }
        Intrinsic::SliceSwap => {
            parameters.len() == 3
                && *result == TyId::VOID
                && matches!(first, Some(Ty::Reference { inner, mutable: true, .. })
                    if matches!(types.get(*inner), Ty::Slice(_)))
                && usize_ty(parameters[1])
                && usize_ty(parameters[2])
        }
        Intrinsic::SliceSplitMut | Intrinsic::SliceDisjointMut => {
            let arity = if role == Intrinsic::SliceSplitMut {
                2
            } else {
                3
            };
            parameters.len() == arity
                && matches!(first, Some(Ty::Reference { inner, mutable: true, .. })
                    if matches!(types.get(*inner), Ty::Slice(_)))
                && parameters[1..].iter().copied().all(usize_ty)
        }
        Intrinsic::SliceRange => {
            parameters.len() == 3
                && matches!(first, Some(Ty::Reference { inner, mutable: false, .. })
                    if matches!(types.get(*inner), Ty::Slice(_) | Ty::Str))
                && usize_ty(parameters[1])
                && usize_ty(parameters[2])
        }
        Intrinsic::Exchange => {
            parameters.len() == 2
                && matches!(first, Some(Ty::Pointer { inner, constant: false }) if same(types, *inner, parameters[1]) && same(types, *inner, *result))
        }
        Intrinsic::Panic => {
            parameters.len() == 1 && *result == TyId::VOID && string_reference(types, parameters[0])
        }
        Intrinsic::Assert => {
            parameters.len() == 2
                && *result == TyId::VOID
                && parameters[0] == TyId::BOOL
                && string_reference(types, parameters[1])
        }
        Intrinsic::IoWrite
        | Intrinsic::IoWriteInteger
        | Intrinsic::IoWriteBytes
        | Intrinsic::IoWriteFormat
        | Intrinsic::IoWriteStyled => io_shape(types, parameters, *result, role),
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
        | Intrinsic::SysHashSeed => crate::sys_io::shape(types, ty, role),
        Intrinsic::StrBytes => str_bytes_shape(types, parameters, *result),
        Intrinsic::StrFromUtf8 | Intrinsic::StringAsStr => parameters.len() == 1,
        Intrinsic::CharCodepoint => {
            parameters.as_slice() == [TyId::CHAR]
                && matches!(
                    types.get(*result),
                    Ty::Integer {
                        signed: false,
                        bits: 32
                    }
                )
        }
        Intrinsic::CharFromCodepoint => matches!(parameters.as_slice(), [ty]
            if matches!(types.get(*ty), Ty::Integer { signed: false, bits: 32 })),
        Intrinsic::FormatInteger => format_integer_shape(types, parameters, *result),
        Intrinsic::FormatPrepare => super::format::prepare_signature(types, parameters, *result),
        Intrinsic::TaskJoin | Intrinsic::TaskIgnore => {
            parameters.len() == 1 && matches!(first, Some(Ty::Named { .. }))
        }
        Intrinsic::TaskCancel => {
            parameters.len() == 1
                && *result == TyId::VOID
                && matches!(first, Some(Ty::Reference { .. }))
        }
        Intrinsic::Length => {
            parameters.len() == 1
                && usize_ty(*result)
                && matches!(first, Some(Ty::Reference { inner, .. }) if matches!(types.get(*inner), Ty::Slice(_) | Ty::Array { .. } | Ty::SymbolicArray { .. } | Ty::Str))
        }
        Intrinsic::AsPtr | Intrinsic::AsMutPtr => {
            parameters.len() == 1
                && matches!((first, types.get(*result)),
            (Some(Ty::Reference { inner, mutable, .. }), Ty::Pointer { inner: out, constant })
            if same(types, *inner, *out) && (role == Intrinsic::AsPtr && *constant || role == Intrinsic::AsMutPtr && *mutable && !constant))
        }
        Intrinsic::SlicePtr => {
            parameters.len() == 2
                && usize_ty(parameters[1])
                && matches!((first, types.get(*result)),
                    (Some(Ty::Reference { inner, mutable, .. }), Ty::Pointer { inner: out, constant })
                    if (*mutable || *constant)
                        && matches!(types.get(*inner), Ty::Slice(element) if same(types, *element, *out)))
        }
        Intrinsic::Read | Intrinsic::ReadUnaligned | Intrinsic::Take => {
            parameters.len() == 1
                && matches!(first, Some(Ty::Pointer { inner, constant }) if same(types, *inner, *result) && (role != Intrinsic::Take || !constant))
        }
        Intrinsic::Initialize | Intrinsic::Replace | Intrinsic::WriteUnaligned => {
            parameters.len() == 2
                && *result == TyId::VOID
                && matches!(first, Some(Ty::Pointer { inner, constant: false }) if same(types, *inner, parameters[1]))
        }
        Intrinsic::Allocate => {
            parameters.len() == 1
                && usize_ty(parameters[0])
                && matches!(
                    types.get(*result),
                    Ty::Pointer {
                        constant: false,
                        ..
                    }
                )
        }
        Intrinsic::Deallocate => {
            parameters.len() == 1
                && *result == TyId::VOID
                && matches!(
                    first,
                    Some(Ty::Pointer {
                        constant: false,
                        ..
                    })
                )
        }
        Intrinsic::Offset => {
            parameters.len() == 2
                && usize_ty(parameters[1])
                && parameters[0] == *result
                && matches!(first, Some(Ty::Pointer { .. }))
        }
    }
}

fn format_integer_shape(types: &TypeContext, parameters: &[TyId], result: TyId) -> bool {
    let [output, value] = parameters else {
        return false;
    };
    matches!(
        types.get(result),
        Ty::Integer {
            signed: false,
            bits: 0
        }
    ) && matches!(types.get(*output), Ty::Reference { mutable: true, inner, .. }
            if matches!(types.get(*inner), Ty::Slice(element)
                if matches!(types.get(*element), Ty::Integer { signed: false, bits: 8 })))
        && matches!(types.get(*value), Ty::Integer { bits: 128, .. })
}

fn io_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: Intrinsic) -> bool {
    let i32_ty = |ty| {
        matches!(
            types.get(ty),
            Ty::Integer {
                signed: true,
                bits: 32
            }
        )
    };
    let expected = if matches!(role, Intrinsic::IoWriteBytes | Intrinsic::IoWriteStyled) {
        5
    } else {
        4
    };
    if parameters.len() != expected {
        return false;
    }
    let shape = role.io_parameters();
    let (data, stream, newline, written) = (
        parameters[0],
        parameters[shape.stream],
        parameters[shape.newline],
        parameters[shape.written],
    );
    i32_ty(result)
        && i32_ty(stream)
        && newline == TyId::BOOL
        && matches!(types.get(written), Ty::Reference { inner, mutable: true, .. }
            if matches!(types.get(*inner), Ty::Integer { signed: false, bits: 0 }))
        && match role {
            Intrinsic::IoWrite => string_reference(types, data),
            Intrinsic::IoWriteFormat | Intrinsic::IoWriteStyled => {
                matches!(types.get(data), Ty::Reference { mutable: false, inner, .. }
                if matches!(types.get(*inner), Ty::Slice(element) if matches!(types.get(*element), Ty::Named { .. })))
            }
            Intrinsic::IoWriteBytes => {
                byte_slice_reference(types, data)
                    && matches!(
                        types.get(parameters[1]),
                        Ty::Integer {
                            signed: false,
                            bits: 0
                        }
                    )
            }
            Intrinsic::IoWriteInteger => matches!(
                types.get(data),
                Ty::Integer {
                    signed: true,
                    bits: 32 | 64
                }
            ),
            _ => unreachable!("I/O role shape"),
        }
}

fn byte_slice_reference(types: &TypeContext, ty: TyId) -> bool {
    matches!(types.get(ty), Ty::Reference { mutable: false, inner, .. }
        if matches!(types.get(*inner), Ty::Slice(element)
            if matches!(types.get(*element), Ty::Integer { signed: false, bits: 8 })))
}

fn string_reference(types: &TypeContext, ty: TyId) -> bool {
    matches!(types.get(ty), Ty::Reference { inner, mutable: false, .. } if *inner == TyId::STR)
}

fn str_bytes_shape(types: &TypeContext, parameters: &[TyId], result: TyId) -> bool {
    let [input] = parameters else { return false };
    let Ty::Reference {
        region,
        mutable: false,
        inner,
    } = types.get(*input)
    else {
        return false;
    };
    if *inner != TyId::STR {
        return false;
    }
    matches!(types.get(result), Ty::Reference { region: output, mutable: false, inner }
        if region == output && matches!(types.get(*inner), Ty::Slice(element)
            if matches!(types.get(*element), Ty::Integer { signed: false, bits: 8 })))
}

pub(crate) fn predicate_shape(types: &TypeContext, ty: TyId, role: MemoryPredicate) -> bool {
    let Ty::Function {
        parameters, result, ..
    } = types.get(ty)
    else {
        return false;
    };
    if *result != TyId::BOOL {
        return false;
    }
    let pointer = |index: usize| {
        parameters
            .get(index)
            .is_some_and(|&ty| matches!(types.get(ty), Ty::Pointer { .. }))
    };
    let count = |index: usize| {
        parameters.get(index).is_some_and(|&ty| {
            matches!(
                types.get(ty),
                Ty::Integer {
                    signed: false,
                    bits: 0
                }
            )
        })
    };
    match role {
        MemoryPredicate::Readable
        | MemoryPredicate::ReadableUnaligned
        | MemoryPredicate::Initialized
        | MemoryPredicate::ActiveUnion => parameters.len() == 2 && pointer(0) && count(1),
        MemoryPredicate::Writable | MemoryPredicate::WritableUnaligned => {
            parameters.len() == 2
                && count(1)
                && matches!(
                    types.get(parameters[0]),
                    Ty::Pointer {
                        constant: false,
                        ..
                    }
                )
        }
        MemoryPredicate::OwnedAllocation => {
            parameters.len() == 1
                && matches!(
                    types.get(parameters[0]),
                    Ty::Pointer {
                        constant: false,
                        ..
                    }
                )
        }
        MemoryPredicate::Disjoint => {
            parameters.len() == 4 && pointer(0) && count(1) && pointer(2) && count(3)
        }
        MemoryPredicate::BorrowedFrom => {
            parameters.len() == 2
                && pointer(0)
                && matches!(
                    types.get(parameters[1]),
                    Ty::Reference { .. } | Ty::Pointer { .. }
                )
        }
        MemoryPredicate::NoRetain | MemoryPredicate::NoCallback => {
            parameters.len() == 1
                && matches!(
                    types.get(parameters[0]),
                    Ty::Function { .. } | Ty::ForAll { .. }
                )
        }
        MemoryPredicate::Scalar => false,
    }
}

pub(crate) fn intrinsic_hir_shape(program: &hir::Program, ty: TyId, role: Intrinsic) -> bool {
    if role == Intrinsic::Scalar(crate::std_scalar::ScalarOp::EmptySlots) {
        let Ty::Function { result, .. } = program.types.get(ty) else {
            return false;
        };
        let (Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. }) =
            program.types.get(*result)
        else {
            return false;
        };
        matches!(program.types.get(*inner), Ty::Named { definition, .. } if Some(*definition) == program.option)
    } else if crate::task_local::intrinsic(role) {
        crate::task_local::shape(program, ty, role)
    } else if crate::supervised::intrinsic(role) {
        crate::supervised::shape(program, ty, role)
    } else if matches!(
        role,
        Intrinsic::TimeNow | Intrinsic::TimeSleep | Intrinsic::RwPause
    ) {
        crate::time::shape(program, ty, role != Intrinsic::TimeNow)
    } else if role == Intrinsic::SelectWait {
        crate::select::shape(program, ty)
    } else if crate::channel::intrinsic(role) {
        crate::channel::shape(program, ty, role)
    } else if crate::locks::intrinsic(role) {
        crate::locks::shape(program, ty, role)
    } else if crate::shared::intrinsic(role) {
        crate::shared::shape(program, ty, role)
    } else if crate::cell::intrinsic(role) {
        crate::cell::shape(program, ty, role)
    } else if crate::atomic::intrinsic(role) {
        crate::atomic::shape(program, ty, role)
    } else if role == Intrinsic::VectorIterNext {
        crate::vector::intrinsic_shape(program, ty, role)
    } else if role == Intrinsic::StrFromUtf8 {
        super::utf8::shape(program, ty)
    } else if role == Intrinsic::StringAsStr {
        super::utf8::string_as_str_shape(program, ty)
    } else if matches!(role, Intrinsic::SliceSplitMut | Intrinsic::SliceDisjointMut) {
        super::slice::split_shape(program, ty, role == Intrinsic::SliceDisjointMut)
    } else if matches!(role, Intrinsic::SliceRange | Intrinsic::CharFromCodepoint) {
        super::slice::option_shape(program, ty, role)
    } else {
        super::format::shape(program, ty, role)
    }
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    for (&id, &role) in &program.contracts.intrinsics {
        let definition = program
            .definitions
            .get(id.0 as usize)
            .ok_or_else(|| hir::InvariantError("intrinsic identity is out of range".into()))?;
        if definition.kind != hir::DefinitionKind::Function
            || definition.foreign_abi.is_some()
            || !definition.declaration_clauses.is_empty()
            || program.functions.iter().any(|f| f.definition == id)
            || !intrinsic_shape(&program.types, definition.ty, role)
            || !intrinsic_hir_shape(program, definition.ty, role)
        {
            return Err(hir::InvariantError(
                "intrinsic metadata no longer describes a bodyless compiler operation".into(),
            ));
        }
    }
    for (&id, predicate) in &program.contracts.predicates {
        let definition = program
            .definitions
            .get(id.0 as usize)
            .ok_or_else(|| hir::InvariantError("predicate identity is out of range".into()))?;
        if definition.kind != hir::DefinitionKind::Contract
            || predicate
                .memory
                .is_some_and(|role| !predicate_shape(&program.types, definition.ty, role))
        {
            return Err(hir::InvariantError(
                "logical predicate metadata has an incompatible declaration".into(),
            ));
        }
    }
    Ok(())
}
