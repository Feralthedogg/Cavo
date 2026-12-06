use crate::types::{GenericArg, Ty, TyId, TypeContext};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SystemOp {
    Path,
    WallTime,
    ProcessId,
    ProcessExit,
    SignalOpen,
    SignalClose,
    CoordinationWait,
    CoordinationNotify,
    NetEndpoint,
    NetControl,
    NetDisconnected,
    UnixBind,
    UnixConnect,
    TlsOpen,
    TlsRead,
    TlsWrite,
    TlsFree,
    NetTransientAccept,
}

impl SystemOp {
    pub(crate) fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "system_path" => Self::Path,
            "system_wall_time" => Self::WallTime,
            "system_process_id" => Self::ProcessId,
            "system_process_exit" => Self::ProcessExit,
            "system_signal_open" => Self::SignalOpen,
            "system_signal_close" => Self::SignalClose,
            "system_coordination_wait" => Self::CoordinationWait,
            "system_coordination_notify" => Self::CoordinationNotify,
            "system_net_endpoint" => Self::NetEndpoint,
            "system_net_control" => Self::NetControl,
            "system_net_disconnected" => Self::NetDisconnected,
            "system_net_transient_accept" => Self::NetTransientAccept,
            "system_unix_bind" => Self::UnixBind,
            "system_unix_connect" => Self::UnixConnect,
            "system_tls_open" => Self::TlsOpen,
            "system_tls_read" => Self::TlsRead,
            "system_tls_write" => Self::TlsWrite,
            "system_tls_free" => Self::TlsFree,
            _ => return None,
        })
    }

    pub(crate) fn accesses(self) -> (&'static [usize], &'static [usize]) {
        match self {
            Self::Path => (&[0, 1], &[3, 4]),
            Self::WallTime | Self::SignalOpen => (&[], &[0, 1]),
            Self::CoordinationWait | Self::CoordinationNotify => (&[0], &[]),
            Self::NetEndpoint => (&[], &[2]),
            Self::UnixBind => (&[0], &[1]),
            Self::UnixConnect => (&[0], &[2]),
            Self::TlsOpen => (&[0, 1], &[4]),
            Self::TlsRead => (&[], &[2, 4]),
            Self::TlsWrite => (&[2], &[3]),
            _ => (&[], &[]),
        }
    }
}

pub(crate) fn shape(types: &TypeContext, parameters: &[TyId], result: TyId, op: SystemOp) -> bool {
    let int = |ty, signed, bits| {
        matches!(types.get(ty),
        Ty::Integer { signed: s, bits: n } if *s == signed && *n == bits)
    };
    let output = |ty, signed, bits| {
        matches!(types.get(ty),
        Ty::Reference { mutable: true, inner, .. } if int(*inner, signed, bits))
    };
    let text = |ty| {
        matches!(
            types.get(ty),
            Ty::Reference {
                mutable: false,
                inner: TyId::STR,
                ..
            }
        )
    };
    let buffer = |ty| {
        matches!(types.get(ty),
        Ty::Reference { mutable: true, inner, .. }
        if matches!(types.get(*inner), Ty::Slice(element) if int(*element, false, 8)))
    };
    let atomic_word = |ty| {
        matches!(types.get(ty), Ty::Reference { mutable: false, inner, .. }
            if matches!(types.get(*inner), Ty::Named { arguments, .. }
                if matches!(arguments.as_slice(), [GenericArg::Type(t)] if int(*t, false, 64))))
    };
    let bytes = |ty| {
        matches!(types.get(ty), Ty::Reference { mutable: false, inner, .. }
        if matches!(types.get(*inner), Ty::Slice(element) if int(*element, false, 8)))
    };
    match (op, parameters) {
        (SystemOp::Path, [first, second, operation, bytes, used]) => {
            text(*first)
                && text(*second)
                && int(*operation, true, 32)
                && buffer(*bytes)
                && output(*used, false, 0)
                && int(result, true, 32)
        }
        (SystemOp::WallTime | SystemOp::SignalOpen, [first, second]) => {
            output(*first, true, 64) && output(*second, false, 32) && int(result, true, 32)
        }
        (SystemOp::ProcessId, []) => int(result, false, 64),
        (SystemOp::ProcessExit, [code]) => int(*code, true, 32) && result == TyId::VOID,
        (SystemOp::SignalClose, [epoch]) => int(*epoch, false, 32) && result == TyId::VOID,
        (SystemOp::CoordinationWait, [state, observed]) => {
            atomic_word(*state) && int(*observed, false, 64) && result == TyId::VOID
        }
        (SystemOp::CoordinationNotify, [state]) => atomic_word(*state) && result == TyId::VOID,
        (SystemOp::NetEndpoint, [fd, kind, bytes]) => {
            int(*fd, true, 64) && int(*kind, true, 32) && buffer(*bytes) && int(result, true, 32)
        }
        (SystemOp::NetControl, [fd, action, value]) => {
            int(*fd, true, 64)
                && int(*action, true, 32)
                && int(*value, true, 32)
                && int(result, true, 32)
        }
        (SystemOp::NetDisconnected | SystemOp::NetTransientAccept, [error]) => {
            int(*error, true, 32) && int(result, true, 32)
        }
        (SystemOp::UnixBind, [path, stream]) => {
            text(*path) && output(*stream, true, 64) && int(result, true, 32)
        }
        (SystemOp::UnixConnect, [path, deadline, stream]) => {
            text(*path)
                && int(*deadline, false, 64)
                && output(*stream, true, 64)
                && int(result, true, 32)
        }
        (SystemOp::TlsOpen, [first, second, flags, owner, handle]) => {
            text(*first)
                && text(*second)
                && int(*flags, false, 32)
                && int(*owner, false, 64)
                && output(*handle, false, 64)
                && int(result, true, 32)
        }
        (SystemOp::TlsRead, [handle, action, data, start, used]) => {
            int(*handle, false, 64)
                && int(*action, false, 32)
                && buffer(*data)
                && int(*start, false, 0)
                && output(*used, false, 0)
                && int(result, true, 32)
        }
        (SystemOp::TlsWrite, [handle, action, data, used]) => {
            int(*handle, false, 64)
                && int(*action, false, 32)
                && bytes(*data)
                && output(*used, false, 0)
                && int(result, true, 32)
        }
        (SystemOp::TlsFree, [handle, session]) => {
            int(*handle, false, 64) && int(*session, false, 32) && result == TyId::VOID
        }
        _ => false,
    }
}
