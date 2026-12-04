//! Type identities and intrinsic signatures shared by the compiler passes.

pub(super) mod atomic;
pub(super) mod cell;
pub(super) mod channel;
pub(super) mod locks;
pub(super) mod owned;
pub(super) mod select;
pub(super) mod shared;
pub(super) mod simd;
pub(super) mod std_scalar;
pub(super) mod std_system;
pub(super) mod supervised;
pub(super) mod sys_io;
pub(super) mod task_local;
pub(super) mod time;
pub(super) mod vector;
