//! Typed compiler roles for practical system I/O (`std::env`, `std::io::read_stdin`,
//! `std::fs`, `std::net`). Managed builds use the pinned LLAM SDK for
//! asynchronous operations. `Runtime::None` emits native synchronous helpers.

use crate::{
    contracts::Intrinsic as I,
    mir::effects::{Boundedness, Effect, FunctionEffects},
    types::{Ty, TyId, TypeContext},
};

pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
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
            | I::SysHashSeed
    )
}

pub(crate) fn parks(role: I) -> bool {
    matches!(
        role,
        I::System(
            crate::std_system::SystemOp::Path
                | crate::std_system::SystemOp::CoordinationWait
                | crate::std_system::SystemOp::UnixConnect
                | crate::std_system::SystemOp::TlsOpen
                | crate::std_system::SystemOp::TlsRead
                | crate::std_system::SystemOp::TlsWrite
        ) | I::SysRead
            | I::SysNetRead
            | I::SysWrite
            | I::SysNetWrite
            | I::SysFsOpen
            | I::SysFsStat
            | I::SysFsCreateDir
            | I::SysFsReadDir
            | I::SysNetAccept
            | I::SysNetConnect
            | I::SysNetResolve
            | I::SysUdpSend
            | I::SysUdpRecv
            | I::SysProcessStatus
            | I::SysProcessOutput
    )
}

pub(crate) fn effects(role: I, summary: &mut FunctionEffects) {
    use crate::std_system::SystemOp;
    match role {
        I::System(SystemOp::CoordinationWait | SystemOp::CoordinationNotify) => {
            summary.effects.insert(Effect::MemoryWrite);
            if role == I::System(SystemOp::CoordinationWait) {
                summary.effects.extend([Effect::Park, Effect::Cancel]);
                summary.bounded = Boundedness::MayDiverge;
            }
        }
        I::System(SystemOp::TlsOpen | SystemOp::TlsRead | SystemOp::TlsWrite) => {
            summary.effects.extend([
                Effect::Ffi,
                Effect::MemoryWrite,
                Effect::Allocate,
                Effect::MemoryFree,
                Effect::Poll,
                Effect::Park,
                Effect::Cancel,
            ]);
            summary.bounded = Boundedness::MayDiverge;
        }
        I::System(SystemOp::TlsFree) => {
            summary
                .effects
                .extend([Effect::Ffi, Effect::MemoryWrite, Effect::MemoryFree]);
        }
        I::System(operation) => {
            summary.effects.insert(Effect::Ffi);
            if !operation.accesses().1.is_empty() || operation == SystemOp::NetControl {
                summary.effects.insert(Effect::MemoryWrite);
            }
            if operation == SystemOp::UnixBind {
                summary.effects.insert(Effect::Block);
            }
            if matches!(operation, SystemOp::Path | SystemOp::UnixConnect) {
                summary.bounded = Boundedness::MayDiverge;
            }
        }
        I::EnvArgsLen => {
            summary.effects.insert(Effect::Ffi);
        }
        I::SysIsTimeout => {}
        I::EnvArgLen
        | I::EnvArgCopy
        | I::EnvVarLen
        | I::EnvVarCopy
        | I::SysHashSeed
        | I::SysClose
        | I::SysNetLocalPort => {
            summary.effects.extend([Effect::MemoryWrite, Effect::Ffi]);
        }
        I::SysFsRemove
        | I::SysFsSync
        | I::SysFsControl
        | I::SysFsReadAt
        | I::SysFsWriteAt
        | I::SysFsRename
        | I::SysFsSyncDir
        | I::SysNetBind
        | I::SysUdpBind => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::Ffi, Effect::Block]);
        }
        I::SysRead
        | I::SysNetRead
        | I::SysWrite
        | I::SysNetWrite
        | I::SysFsOpen
        | I::SysFsStat
        | I::SysFsCreateDir
        | I::SysFsReadDir
        | I::SysNetAccept
        | I::SysNetConnect
        | I::SysNetResolve
        | I::SysUdpSend
        | I::SysUdpRecv
        | I::SysProcessStatus
        | I::SysProcessOutput => {
            summary.effects.extend([Effect::MemoryWrite, Effect::Ffi]);
            summary.bounded = Boundedness::MayDiverge;
            summary.may_abort = true;
        }
        _ => {}
    }
}

pub(crate) fn shape(types: &TypeContext, ty: TyId, role: I) -> bool {
    let Ty::Function {
        parameters, result, ..
    } = types.get(ty)
    else {
        return false;
    };
    match role {
        I::EnvArgsLen | I::EnvArgLen | I::EnvArgCopy | I::EnvVarLen | I::EnvVarCopy => {
            env_shape(types, parameters, *result, role)
        }
        I::SysRead
        | I::SysNetRead
        | I::SysWrite
        | I::SysNetWrite
        | I::SysClose
        | I::SysIsTimeout => xfer_shape(types, parameters, *result, role),
        I::SysFsOpen | I::SysFsStat | I::SysFsRemove | I::SysFsSync => {
            fs_shape(types, parameters, *result, role)
        }
        I::SysFsControl | I::SysFsReadAt | I::SysFsWriteAt | I::SysFsRename | I::SysFsSyncDir => {
            fs_durability_shape(types, parameters, *result, role)
        }
        I::SysFsCreateDir | I::SysFsReadDir | I::SysNetResolve => {
            name_job_shape(types, parameters, *result, role)
        }
        I::SysNetBind | I::SysNetLocalPort | I::SysNetAccept | I::SysNetConnect | I::SysUdpBind => {
            net_shape(types, parameters, *result, role)
        }
        I::SysUdpSend | I::SysUdpRecv => datagram_shape(types, parameters, *result, role),
        I::SysProcessStatus => {
            matches!(parameters.as_slice(), [argv, input, feed_input, kind, status]
            if is_i32(types, *result) && is_u8_slice(types, *argv, false)
                && is_u8_slice(types, *input, false) && *feed_input == TyId::BOOL
                && is_mut_ref(types, *kind, is_u32) && is_mut_ref(types, *status, is_i32))
        }
        I::SysProcessOutput => {
            matches!(parameters.as_slice(), [argv, input, feed_input, kind, status, output, errors, output_count, error_count]
            if is_i32(types, *result) && is_u8_slice(types, *argv, false)
                && is_u8_slice(types, *input, false) && *feed_input == TyId::BOOL
                && is_mut_ref(types, *kind, is_u32) && is_mut_ref(types, *status, is_i32)
                && is_u8_slice(types, *output, true) && is_u8_slice(types, *errors, true)
                && is_mut_ref(types, *output_count, is_usize) && is_mut_ref(types, *error_count, is_usize))
        }
        I::SysHashSeed => matches!(parameters.as_slice(), [first, second]
            if is_i32(types, *result) && is_mut_ref(types, *first, is_u64)
                && is_mut_ref(types, *second, is_u64)),
        _ => false,
    }
}

fn name_job_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    if !is_i32(types, result) {
        return false;
    }
    let (name, buffer, count) = match (role, parameters) {
        (I::SysFsCreateDir, [path]) => return is_str(types, *path),
        (I::SysFsReadDir, [path, buffer, count]) => (path, buffer, count),
        (I::SysNetResolve, [host, port, deadline, buffer, count])
            if is_u16(types, *port) && is_u64(types, *deadline) =>
        {
            (host, buffer, count)
        }
        _ => return false,
    };
    is_str(types, *name) && is_u8_slice(types, *buffer, true) && is_mut_ref(types, *count, is_usize)
}

fn env_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    match role {
        I::EnvArgsLen => parameters.is_empty() && is_usize(types, result),
        I::EnvArgLen => {
            parameters.len() == 2
                && is_i32(types, result)
                && is_usize(types, parameters[0])
                && is_mut_ref(types, parameters[1], is_usize)
        }
        I::EnvArgCopy => {
            parameters.len() == 3
                && is_i32(types, result)
                && is_usize(types, parameters[0])
                && is_u8_slice(types, parameters[1], true)
                && is_mut_ref(types, parameters[2], is_usize)
        }
        I::EnvVarLen => {
            parameters.len() == 2
                && is_i32(types, result)
                && is_str(types, parameters[0])
                && is_mut_ref(types, parameters[1], is_usize)
        }
        I::EnvVarCopy => {
            parameters.len() == 3
                && is_i32(types, result)
                && is_str(types, parameters[0])
                && is_u8_slice(types, parameters[1], true)
                && is_mut_ref(types, parameters[2], is_usize)
        }
        _ => false,
    }
}

fn xfer_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    match role {
        I::SysRead | I::SysNetRead => {
            parameters.len() == 4
                && is_i32(types, result)
                && is_i64(types, parameters[0])
                && is_u8_slice(types, parameters[1], true)
                && is_u64(types, parameters[2])
                && is_mut_ref(types, parameters[3], is_usize)
        }
        I::SysWrite | I::SysNetWrite => {
            parameters.len() == 5
                && is_i32(types, result)
                && is_i64(types, parameters[0])
                && is_u8_slice(types, parameters[1], false)
                && is_usize(types, parameters[2])
                && is_u64(types, parameters[3])
                && is_mut_ref(types, parameters[4], is_usize)
        }
        I::SysClose => {
            parameters.len() == 1 && is_i32(types, result) && is_i64(types, parameters[0])
        }
        I::SysIsTimeout => {
            parameters.len() == 1 && result == TyId::BOOL && is_i32(types, parameters[0])
        }
        _ => false,
    }
}

fn fs_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    match role {
        I::SysFsOpen => {
            parameters.len() == 3
                && is_i32(types, result)
                && is_str(types, parameters[0])
                && is_i32(types, parameters[1])
                && is_mut_ref(types, parameters[2], is_i64)
        }
        I::SysFsStat => {
            parameters.len() == 3
                && is_i32(types, result)
                && is_str(types, parameters[0])
                && is_mut_ref(types, parameters[1], is_u64)
                && is_mut_ref(types, parameters[2], is_u32)
        }
        I::SysFsRemove => {
            parameters.len() == 1 && is_i32(types, result) && is_str(types, parameters[0])
        }
        I::SysFsSync => {
            parameters.len() == 1 && is_i32(types, result) && is_i64(types, parameters[0])
        }
        _ => false,
    }
}

fn net_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    match role {
        I::SysNetBind | I::SysUdpBind => {
            parameters.len() == 4
                && is_i32(types, result)
                && is_u8_slice(types, parameters[0], false)
                && is_u16(types, parameters[1])
                && is_u32(types, parameters[2])
                && is_mut_ref(types, parameters[3], is_i64)
        }
        I::SysNetConnect => {
            matches!(parameters, [address, port, scope, deadline, stream]
                if is_i32(types, result) && is_u8_slice(types, *address, false)
                    && is_u16(types, *port) && is_u32(types, *scope) && is_u64(types, *deadline)
                    && is_mut_ref(types, *stream, is_i64))
        }
        I::SysNetLocalPort => {
            parameters.len() == 2
                && is_i32(types, result)
                && is_i64(types, parameters[0])
                && is_mut_ref(types, parameters[1], is_u16)
        }
        I::SysNetAccept => {
            matches!(parameters, [listener, deadline, stream]
                if is_i32(types, result) && is_i64(types, *listener) && is_u64(types, *deadline)
                    && is_mut_ref(types, *stream, is_i64))
        }
        _ => false,
    }
}

fn datagram_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    if !is_i32(types, result) {
        return false;
    }
    match (role, parameters) {
        (I::SysUdpSend, [fd, buffer, ip, port, scope, out]) => {
            is_i64(types, *fd)
                && is_u8_slice(types, *buffer, false)
                && is_u8_slice(types, *ip, false)
                && is_u16(types, *port)
                && is_u32(types, *scope)
                && is_mut_ref(types, *out, is_usize)
        }
        (I::SysUdpRecv, [fd, buffer, peer, out]) => {
            is_i64(types, *fd)
                && is_u8_slice(types, *buffer, true)
                && is_u8_slice(types, *peer, true)
                && is_mut_ref(types, *out, is_usize)
        }
        _ => false,
    }
}

fn fs_durability_shape(types: &TypeContext, parameters: &[TyId], result: TyId, role: I) -> bool {
    if !is_i32(types, result) {
        return false;
    }
    match (role, parameters) {
        (I::SysFsControl, [fd, op, value, out]) => {
            is_i64(types, *fd)
                && is_i32(types, *op)
                && is_u64(types, *value)
                && is_mut_ref(types, *out, is_u64)
        }
        (I::SysFsReadAt | I::SysFsWriteAt, [fd, buffer, offset, n]) => {
            is_i64(types, *fd)
                && is_u8_slice(types, *buffer, role == I::SysFsReadAt)
                && is_u64(types, *offset)
                && is_mut_ref(types, *n, is_usize)
        }
        (I::SysFsRename, [source, destination]) => {
            is_str(types, *source) && is_str(types, *destination)
        }
        (I::SysFsSyncDir, [path]) => is_str(types, *path),
        _ => false,
    }
}

fn is_mut_ref(types: &TypeContext, ty: TyId, check: fn(&TypeContext, TyId) -> bool) -> bool {
    matches!(types.get(ty), Ty::Reference { mutable: true, inner, .. } if check(types, *inner))
}
fn is_str(types: &TypeContext, ty: TyId) -> bool {
    matches!(types.get(ty), Ty::Reference { mutable: false, inner, .. } if *inner == TyId::STR)
}
fn is_u8_slice(types: &TypeContext, ty: TyId, mutable: bool) -> bool {
    matches!(types.get(ty), Ty::Reference { mutable: m, inner, .. }
        if *m == mutable && matches!(types.get(*inner), Ty::Slice(e)
            if matches!(types.get(*e), Ty::Integer { signed: false, bits: 8 })))
}
fn is_i32(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: true,
            bits: 32
        }
    )
}

fn is_usize(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 0
        }
    )
}
fn is_i64(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: true,
            bits: 64
        }
    )
}
fn is_u64(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 64
        }
    )
}
fn is_u32(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 32
        }
    )
}
fn is_u16(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 16
        }
    )
}
