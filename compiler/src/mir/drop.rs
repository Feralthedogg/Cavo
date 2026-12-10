//! Concrete initialization flags and conditional cleanup control flow.
//!
//! Core instruction references deliberately reuse the validated MIR rather than
//! copying its expression/statement arenas. This artifact must travel with that
//! MIR and be revalidated after either representation changes.

pub(super) mod editor;
mod glue;
mod lower;
mod paths;
mod visit;
use glue::Glues;
use lower::Builder;
use paths::Paths;
use visit::{captures, droppable_places, visit_moves};

use super::{BlockId as CoreBlock, LocalKind, Operand, Place, Projection, Rvalue};
use crate::{
    hir::{self, properties::Structural},
    types::{GenericArg, Ty, TyId},
};
use std::{
    collections::{HashMap, HashSet},
    fmt::{self, Write},
    ops::Range,
};

const LIMIT: usize = 200_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FlagId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GlueId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub functions: Vec<Body>,
    pub glue: Vec<Glue>,
    value_glue: HashMap<TyId, GlueId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub definition: hir::DefId,
    /// Flags start Clear; StorageLive also clears them on loop re-entry.
    pub flags: Vec<Flag>,
    pub blocks: Vec<Block>,
    pub entry: BlockId,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flag {
    pub place: Place,
    pub ty: TyId,
    pub glue: GlueId,
    pub kind: FlagKind,
    pub guards: Vec<VariantGuard>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlagKind {
    Value,
    UserDestructor,
    Initialization,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantGuard {
    pub place: Place,
    pub variant: hir::DefId,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlagValue {
    Clear,
    Set,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Instruction {
    CoreStatement {
        source: CoreBlock,
        statement: u32,
    },
    SetFlag {
        flag: FlagId,
        value: FlagValue,
    },
    /// A destructor may run only after every field has become initialized.
    RecomputeFlag {
        flag: FlagId,
        all: Vec<FlagId>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    /// Successors have the core terminator's order: goto; yes/no;
    /// normal/panic/cancel; normal/trap. Terminal core operations have none.
    Core {
        source: CoreBlock,
        successors: Vec<BlockId>,
    },
    Goto(BlockId),
    TestFlag {
        flag: FlagId,
        initialized: BlockId,
        clear: BlockId,
    },
    TestVariant {
        place: Place,
        variant: hir::DefId,
        matches: BlockId,
        otherwise: BlockId,
    },
    InvokeGlue {
        place: Place,
        glue: GlueId,
        next: BlockId,
        unwind: BlockId,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Glue {
    pub ty: TyId,
    pub kind: GlueKind,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GlueKind {
    TaskHandle,
    Supervisor,
    Observation,
    Trivial,
    Record(Vec<FieldGlue>),
    Array {
        element: GlueId,
        count: u64,
    },
    SymbolicArray {
        element: GlueId,
        count: crate::types::ConstId,
    },
    /// Destroy initialized payload before the native mutex and allocation.
    Channel {
        receiver: bool,
        element: GlueId,
    },
    Mutex {
        element: GlueId,
    },
    MutexGuard,
    Condvar,
    /// Only the final strong reference destroys the payload.
    Shared {
        element: GlueId,
    },
    /// A weak reference releases control storage but never destroys T.
    Weak,
    /// A sealed initialized payload, dropped before its allocation is released.
    Owned {
        element: GlueId,
    },
    /// Erased owner that resolves the concrete cleanup through its vtable.
    ErasedOwned,
    /// Runtime ptr/initialized length/capacity, with no T in spare storage.
    Vector {
        element: GlueId,
    },
    /// The internal iterator owns the array and its current consumption cursor.
    ArrayTail {
        element: GlueId,
        count: ArrayLength,
    },
    User {
        destructor: hir::traits::MethodSelection,
        fields: GlueId,
        concrete: bool,
    },
    /// Per-place owner flag invokes only the user body; field flags run next.
    Destructor {
        destructor: hir::traits::MethodSelection,
        concrete: bool,
    },
    /// Dispatch only the active variant, then visit its fields in declaration order.
    Enum(Vec<VariantGlue>),
    /// Monomorphization must replace this with the concrete type's glue.
    Parameter {
        owner: hir::DefId,
        index: u32,
    },
    /// Unions and other opaque ownership cannot invent an active field to drop.
    Manual,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArrayLength {
    Concrete(u64),
    Deferred(crate::types::ConstId),
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldGlue {
    pub field: u32,
    pub glue: GlueId,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VariantGlue {
    pub variant: hir::DefId,
    pub fields: Vec<GlueId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    message: String,
    pub(crate) span: Option<crate::source::Span>,
}
impl Error {
    fn new(message: String) -> Self {
        Self {
            message,
            span: None,
        }
    }

    fn at(mut self, span: crate::source::Span) -> Self {
        self.span.get_or_insert(span);
        self
    }
}
impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}
impl std::error::Error for Error {}

pub fn elaborate(core: &super::Program, hir: &mut hir::Program) -> Result<Program, Error> {
    core.validate(hir)
        .map_err(|error| Error::new(error.to_string()))?;
    elaborate_validated(core, hir)
}

pub(crate) fn elaborate_validated(
    core: &super::Program,
    hir: &mut hir::Program,
) -> Result<Program, Error> {
    let properties = Structural::compute(hir);
    elaborate_with_properties(core, hir, &properties)
}

impl Body {
    pub(super) fn invoked_glues(&self) -> impl Iterator<Item = GlueId> + '_ {
        self.blocks
            .iter()
            .filter_map(|block| match block.terminator {
                Terminator::InvokeGlue { glue, .. } => Some(glue),
                _ => None,
            })
    }
}

impl Program {
    pub fn glue(&self, id: GlueId) -> &Glue {
        &self.glue[id.0 as usize]
    }

    pub fn value_glue(&self, ty: TyId) -> Option<GlueId> {
        self.value_glue.get(&ty).copied()
    }
    /// Canonical correspondence is intentionally strict until optimizing passes
    /// have their own flag-preservation certificates. A changed core is rechecked.
    pub fn validate(&self, core: &super::Program, hir: &mut hir::Program) -> Result<(), Error> {
        core.validate(hir)
            .map_err(|error| Error::new(error.to_string()))?;
        self.validate_checked(core, hir)
    }

    /// The caller has just verified the same core and HIR.
    pub(crate) fn validate_checked(
        &self,
        core: &super::Program,
        hir: &mut hir::Program,
    ) -> Result<(), Error> {
        let expected = elaborate_validated(core, hir)?;
        if *self != expected {
            return Err(Error::new(
                "drop elaboration differs from its verified core MIR".into(),
            ));
        }
        Ok(())
    }
    pub fn require_concrete(&self) -> Result<(), Error> {
        if self.glue.iter().any(|glue| {
            matches!(
                glue.kind,
                GlueKind::Parameter { .. }
                    | GlueKind::Manual
                    | GlueKind::SymbolicArray { .. }
                    | GlueKind::ArrayTail {
                        count: ArrayLength::Deferred(_),
                        ..
                    }
                    | GlueKind::User {
                        concrete: false,
                        ..
                    }
                    | GlueKind::Destructor {
                        concrete: false,
                        ..
                    }
            )
        }) {
            return Err(Error::new(
                "drop glue still has generic or manual ownership obligations".into(),
            ));
        }
        Ok(())
    }
    pub fn dump(&self) -> String {
        let mut output = String::new();
        self.write_dump(&mut output)
            .expect("writing to a String is infallible");
        output
    }

    pub(super) fn write_dump(&self, output: &mut impl Write) -> fmt::Result {
        output.write_str("\nexplicit drop flags and glue\n")?;
        for (index, glue) in self.glue.iter().enumerate() {
            writeln!(output, "  glue g{index}: ty{} {:?}", glue.ty.0, glue.kind)?;
        }
        for body in &self.functions {
            dump_body(body, output)?;
        }
        Ok(())
    }
}

fn dump_body(body: &Body, output: &mut impl Write) -> fmt::Result {
    writeln!(
        output,
        "drop fn #{} entry db{} {{",
        body.definition.0, body.entry.0
    )?;
    for (index, flag) in body.flags.iter().enumerate() {
        writeln!(
            output,
            "  flag d{index} = clear; {:?}, glue g{}",
            flag.place, flag.glue.0
        )?;
    }
    for (index, block) in body.blocks.iter().enumerate() {
        writeln!(output, "  db{index}:")?;
        for instruction in &block.instructions {
            writeln!(output, "    {instruction:?}")?;
        }
        writeln!(output, "    {:?}", block.terminator)?;
    }
    output.write_str("}\n")
}

/// The properties come from verification of this program's current HIR.
pub(super) fn elaborate_with_properties(
    core: &super::Program,
    hir: &mut hir::Program,
    properties: &Structural,
) -> Result<Program, Error> {
    let mut glue = Glues::new(hir, properties);
    let functions = core
        .functions
        .iter()
        .map(|body| elaborate_body(body, &mut glue))
        .collect::<Result<_, _>>()?;
    Ok(Program {
        functions,
        glue: glue.entries,
        value_glue: glue.indices,
    })
}

fn elaborate_body(body: &super::Body, glue: &mut Glues<'_>) -> Result<Body, Error> {
    for block in &body.blocks {
        for statement in &block.statements {
            if let super::StatementKind::Assign {
                value: super::Rvalue::DynCoerce { vtable, .. },
                ..
            } = statement.kind
                && let Some(table) = glue.hir.vtables.get(vtable as usize)
                && table.owned
            {
                glue.resolve(table.concrete, 0)?;
            }
        }
        match &block.terminator {
            super::Terminator::Spawn { child_result, .. } => {
                glue.resolve(*child_result, 0)?;
            }
            super::Terminator::Call {
                callee: Operand::Function { definition, .. },
                type_arguments,
                ..
            } if glue
                .hir
                .contracts
                .intrinsics
                .get(definition)
                .is_some_and(|&role| crate::vector::drops_elements(role)) =>
            {
                if let Some(element) =
                    crate::vector::call_element(glue.hir, *definition, type_arguments)
                {
                    glue.resolve(element, 0)?;
                }
            }
            _ => {}
        }
    }
    Builder::new(body, glue)?.build()
}
