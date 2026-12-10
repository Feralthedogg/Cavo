//! Frontend artifacts are owned by a compilation and contain no LLVM/runtime state.

mod arena;
mod artifact;
mod build_cache;
mod builtins;
pub mod c_abi;
pub mod codegen;
mod compilation;
pub mod contracts;
pub mod ctfe;
mod derive;
pub mod diagnostic;
pub mod driver;
pub mod external;
mod graph;
pub mod hir;
pub mod layout;
pub mod local;
pub mod mir;
pub mod modular;
pub mod mono;
pub mod native;
mod obligations;
pub mod packages;
mod progress;
#[doc(hidden)]
pub mod reference;
mod reflection;
pub mod sema;
pub mod source;
pub mod stdlib;
pub mod symbol;
pub mod syntax;
pub mod tasks;
pub mod types;

pub use compilation::Compilation;

// Keep internal intrinsic paths available to the frontend and backend.
use builtins::{
    atomic, cell, channel, locks, owned, select, shared, simd, std_scalar, std_system, supervised,
    sys_io, task_local, time, vector,
};
