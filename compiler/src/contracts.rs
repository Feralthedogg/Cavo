//! Contract identities, evidence and checks are independent of their renderer.
//! A logical predicate is never an ordinary bool that can forge permission.

mod analysis;
mod audit;
pub(crate) use audit::snapshot as audit_snapshot;
pub use audit::{Audit, AuditEntry, AuditKind, VerificationContext};
mod checks;
mod dependencies;
mod evidence;
mod format;
mod guard;
mod json;
mod roles;
mod slice;
mod utf8;
pub(crate) use analysis::editor;
pub(crate) use analysis::{AnalysisError, BoundReport, analyze};
pub(crate) use dependencies::collect as trust_dependencies;
pub(crate) use roles::{intrinsic_hir_shape, intrinsic_shape, predicate_shape, validate_hir};
pub(crate) mod memory;
pub(crate) mod purity;
pub(crate) mod source;
pub use crate::simd::Operation as SimdOperation;
pub use crate::std_scalar::{Arithmetic, FloatOp, Overflow, ScalarOp};
pub use evidence::*;
pub use guard::*;
pub use source::Report;

use crate::{hir, source::Span, types::GenericArg};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Default)]
pub struct Declarations {
    pub predicates: BTreeMap<hir::DefId, PredicateDefinition>,
    pub intrinsics: BTreeMap<hir::DefId, Intrinsic>,
    /// Only the typed signature expressions, before the body is checked.
    pub signatures: BTreeMap<hir::DefId, hir::Function>,
}

#[derive(Clone, Debug)]
pub struct PredicateDefinition {
    pub memory: Option<MemoryPredicate>,
    pub body: Option<hir::Function>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryPredicate {
    Scalar,
    Readable,
    Writable,
    ReadableUnaligned,
    WritableUnaligned,
    Initialized,
    Disjoint,
    OwnedAllocation,
    BorrowedFrom,
    ActiveUnion,
    NoRetain,
    NoCallback,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    Simd(SimdOperation),
    Scalar(crate::std_scalar::ScalarOp),
    System(crate::std_system::SystemOp),
    LocalKeyNew,
    LocalSet,
    LocalGet,
    LocalTake,
    ExecutorNew,
    ExecutorSpawn,
    LocalSpawnerCurrent,
    LocalSpawn,
    SupervisorNew,
    SupervisorSpawn,
    SupervisorCancel,
    SupervisorWait,
    ObservationJoin,
    ObservationCancel,
    TimeNow,
    TimeSleep,
    RwPause,
    SelectWait,
    ChannelNew,
    ChannelSend,
    ChannelRecv,
    ChannelClone,
    ChannelClose,
    MutexNew,
    MutexLock,
    MutexLockUntil,
    GuardGet,
    GuardGetMut,
    RwReadView,
    CondvarNew,
    CondvarWait,
    CondvarNotifyOne,
    CondvarNotifyAll,

    SharedNew,
    SharedGet,
    SharedPtrEq,
    SharedClone,
    SharedDowngrade,
    WeakClone,
    WeakUpgrade,
    CellNew,
    CellGet,
    CellSet,
    CellReplace,
    CellIntoInner,

    AtomicNew,
    AtomicLoad,
    AtomicStore,
    AtomicSwap,
    AtomicCompareExchange,
    AtomicFetchAdd,
    AtomicFetchSub,
    AtomicFetchAnd,
    AtomicFetchOr,
    AtomicFetchXor,
    AtomicFence,

    VectorNew,
    VectorWithCapacity,
    VectorLength,
    VectorCapacity,
    VectorReserve,
    VectorExtendBytes,
    VectorPush,
    VectorPop,
    VectorIterNext,
    VectorGet,
    VectorGetMut,
    VectorSlice,
    VectorSliceMut,
    VectorClear,
    VectorClearIter,
    VectorTruncate,
    OwnedNew,
    OwnedBorrow,
    OwnedBorrowMut,
    OwnedTake,
    Panic,
    Assert,
    IoWrite,
    IoWriteInteger,
    IoWriteBytes,
    IoWriteFormat,
    IoWriteStyled,
    EnvArgsLen,
    EnvArgLen,
    EnvArgCopy,
    EnvVarLen,
    EnvVarCopy,
    SysRead,
    SysNetRead,
    SysWrite,
    SysClose,
    SysFsOpen,
    SysFsStat,
    SysFsRemove,
    SysFsSync,
    SysFsControl,
    SysFsReadAt,
    SysFsWriteAt,
    SysFsRename,
    SysFsSyncDir,
    SysFsCreateDir,
    SysFsReadDir,
    SysNetBind,
    SysNetLocalPort,
    SysNetAccept,
    SysNetConnect,
    SysNetResolve,
    SysUdpBind,
    SysUdpSend,
    SysUdpRecv,
    SysProcessStatus,
    SysProcessOutput,
    SysIsTimeout,
    SysHashSeed,
    FormatInteger,
    FormatPrepare,
    StrBytes,
    StrFromUtf8,
    StringAsStr,
    CharCodepoint,
    CharFromCodepoint,
    MemReplace,
    MemSwap,
    SliceSwap,
    SliceSplitMut,
    SliceDisjointMut,
    SliceRange,
    Exchange,
    TaskJoin,
    TaskCancel,
    TaskIgnore,
    Length,
    AsPtr,
    SlicePtr,
    AsMutPtr,
    Read,
    ReadUnaligned,
    Take,
    Initialize,
    Replace,
    WriteUnaligned,
    Allocate,
    Deallocate,
    Offset,
    SysNetWrite,
    VectorReserveExactBytes,
}

impl Intrinsic {
    /// Built-in parking semantics also drive MIR effects and live-frame checks.
    pub(crate) fn parks(self) -> bool {
        matches!(
            self,
            Self::ExecutorNew
                | Self::SupervisorWait
                | Self::ObservationJoin
                | Self::TimeSleep
                | Self::RwPause
                | Self::SelectWait
                | Self::ChannelSend
                | Self::ChannelRecv
                | Self::MutexLock
                | Self::MutexLockUntil
                | Self::CondvarWait
                | Self::TaskJoin
                | Self::IoWrite
                | Self::IoWriteInteger
                | Self::IoWriteBytes
                | Self::IoWriteFormat
                | Self::IoWriteStyled
        ) || crate::sys_io::parks(self)
    }
}

pub(crate) struct IoParameters {
    pub stream: usize,
    pub newline: usize,
    pub written: usize,
}

impl Intrinsic {
    pub(crate) fn io_parameters(self) -> IoParameters {
        match self {
            Self::IoWrite | Self::IoWriteInteger | Self::IoWriteFormat => IoParameters {
                stream: 1,
                newline: 2,
                written: 3,
            },
            Self::IoWriteBytes | Self::IoWriteStyled => IoParameters {
                stream: 2,
                newline: 3,
                written: 4,
            },
            _ => unreachable!("I/O parameter roles"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Precondition,
    Requirement,
    Postcondition,
    Assume { reason: std::sync::Arc<str> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub predicate: MemoryPredicate,
    pub type_arguments: Vec<GenericArg>,
    pub arguments: Vec<crate::mir::Operand>,
    pub declaration: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub action: Action,
    pub atom: Atom,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceAssumption {
    pub predicate: hir::ExprId,
    pub reason: std::sync::Arc<str>,
}
