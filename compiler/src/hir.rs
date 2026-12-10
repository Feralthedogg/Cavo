//! Resolved, typed high-level IR. Expression/local IDs are scoped to their function.
//! Type checking does not authorize alias, ownership, contract, or LLVM assumptions.

pub(crate) mod callables;
mod closures;
pub(crate) mod function_values;
pub(crate) mod patterns;
pub(crate) mod properties;
pub(crate) mod regions;
pub mod traits;
mod verify;
pub use closures::{Closure, ClosureKind};
pub use verify::InvariantError;

use crate::{
    source::Span,
    symbol::Symbol,
    syntax::ast::{BinaryOp, ClauseKind, UnaryOp, Visibility},
    types::{GenericArg, GenericParamKind, Ty, TyId, TypeContext},
};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModuleId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExprId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StmtId(pub u32);

#[derive(Debug)]
pub struct Program {
    pub cell: Option<DefId>,
    pub thread_executor: Option<DefId>,
    pub local_spawner: Option<DefId>,
    pub supervisor: Option<DefId>,
    pub observation: Option<DefId>,
    pub local_key: Option<DefId>,
    pub select_op: Option<DefId>,
    pub select_result: Option<DefId>,
    pub sender: Option<DefId>,
    pub receiver: Option<DefId>,
    pub mutex: Option<DefId>,
    pub mutex_guard: Option<DefId>,
    pub condvar: Option<DefId>,
    pub arc: Option<DefId>,
    pub weak: Option<DefId>,
    pub atomic: Option<DefId>,
    pub atomic_ordering: Option<DefId>,
    pub owned: Option<DefId>,
    pub vector: Option<DefId>,
    pub owned_string: Option<DefId>,
    pub option: Option<DefId>,
    pub modular: crate::modular::Declarations,
    pub tasks: crate::tasks::Declarations,
    pub contracts: crate::contracts::Declarations,
    pub constants: crate::ctfe::Program,
    pub stage: ValidationStage,
    pub modules: Vec<Module>,
    pub definitions: Vec<Definition>,
    pub types: TypeContext,
    pub records: Vec<Record>,
    pub enums: Vec<Enum>,
    pub functions: Vec<Function>,
    pub closures: Vec<Closure>,
    pub traits: Vec<traits::Trait>,
    pub associated: traits::AssociatedTypes,
    pub(crate) specialized_drops: std::collections::BTreeMap<TyId, traits::MethodSelection>,
    pub(crate) obligations: crate::obligations::Resources,
    pub implementations: traits::Implementations,
    pub vtables: Vec<traits::Vtable>,
}

impl Clone for Program {
    fn clone(&self) -> Self {
        self.clone_with_bodies(self.functions.clone())
    }
}

impl Program {
    pub(crate) fn clone_with_bodies(&self, functions: Vec<Function>) -> Self {
        Self {
            cell: self.cell,
            thread_executor: self.thread_executor,
            local_spawner: self.local_spawner,
            supervisor: self.supervisor,
            observation: self.observation,
            local_key: self.local_key,
            select_op: self.select_op,
            select_result: self.select_result,
            sender: self.sender,
            receiver: self.receiver,
            mutex: self.mutex,
            mutex_guard: self.mutex_guard,
            condvar: self.condvar,
            arc: self.arc,
            weak: self.weak,
            atomic: self.atomic,
            atomic_ordering: self.atomic_ordering,
            owned: self.owned,
            vector: self.vector,
            owned_string: self.owned_string,
            option: self.option,
            modular: self.modular.clone(),
            tasks: self.tasks.clone(),
            contracts: self.contracts.clone(),
            constants: self.constants.clone(),
            stage: self.stage,
            modules: self.modules.clone(),
            definitions: self.definitions.clone(),
            types: self.types.clone(),
            records: self.records.clone(),
            enums: self.enums.clone(),
            functions,
            closures: self.closures.clone(),
            traits: self.traits.clone(),
            associated: self.associated.clone(),
            specialized_drops: self.specialized_drops.clone(),
            obligations: self.obligations.clone(),
            implementations: self.implementations.clone(),
            vtables: self.vtables.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValidationStage {
    Types,
}
#[derive(Clone, Debug)]
pub struct Module {
    pub path: Vec<Symbol>,
    pub definitions: Vec<DefId>,
}
#[derive(Clone, Debug)]
pub struct Definition {
    /// Original checked const function, preserved by concrete instantiation.
    pub const_origin: Option<DefId>,
    pub name: Symbol,
    pub module: ModuleId,
    pub visibility: Visibility,
    pub kind: DefinitionKind,
    pub ty: TyId,
    pub span: Span,
    pub attributes: Vec<Attribute>,
    pub foreign_abi: Option<String>,
    pub c_variadic: bool,
    pub lifetime_parameters: Vec<Symbol>,
    pub type_parameter_count: u32,
    /// All parameter kinds in declaration order, including explicit lifetimes.
    pub generic_parameter_kinds: Vec<GenericParamKind>,
    /// Source contracts remain unproven; body clauses have a separate typed IR.
    pub declaration_clauses: Vec<(ClauseKind, Span)>,
    pub bounds: Vec<traits::TraitBound>,
}
#[derive(Clone, Debug)]
pub struct Attribute {
    pub constant: Option<crate::types::ConstId>,
    pub name: Symbol,
    pub arguments: Vec<crate::syntax::token::Token>,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionKind {
    Function,
    TypeAlias,
    EffectAlias,
    Record,
    Union,
    Enum,
    Variant { parent: DefId, index: u32 },
    Trait,
    Impl,
    Contract,
    Global,
}
#[derive(Clone, Debug)]
pub struct Record {
    pub definition: DefId,
    pub parameters: Vec<Symbol>,
    pub fields: Vec<Field>,
    pub bitfield: Option<Bitfield>,
}
impl Record {
    pub(crate) fn source_fields(&self) -> impl Iterator<Item = &Field> {
        let ordinary = self
            .bitfield
            .is_none()
            .then_some(&self.fields)
            .into_iter()
            .flatten();
        let packed = self
            .bitfield
            .iter()
            .flat_map(|item| item.fields.iter().map(|(field, _)| field));
        ordinary.chain(packed)
    }
}

/// A packed record has one physical field. These fields are source-level
/// values and never introduce storage projections or independently lent places.
#[derive(Clone, Debug)]
pub struct Bitfield {
    pub fields: Vec<(Field, BitRange)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitRange {
    pub offset: u16,
    pub width: u16,
}

impl BitRange {
    pub(crate) fn mask(self) -> u128 {
        u128::MAX >> (128 - self.width)
    }

    pub(crate) fn valid(self, types: &TypeContext, word: TyId, field: TyId) -> bool {
        let unsigned = |ty: TyId| match types.values().get(ty.0 as usize) {
            Some(Ty::Integer {
                signed: false,
                bits: bits @ (8 | 16 | 32 | 64 | 128),
            }) => *bits,
            _ => 0,
        };
        let width = if field == TyId::BOOL {
            1
        } else {
            unsigned(field)
        };
        self.width != 0
            && self.width <= width
            && self.offset.saturating_add(self.width) <= unsigned(word)
    }
}
#[derive(Clone, Debug)]
pub struct Field {
    pub name: Symbol,
    pub ty: TyId,
    pub visibility: Visibility,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Enum {
    pub definition: DefId,
    pub variants: Vec<DefId>,
    /// None is a unit/positional variant; Some preserves even an empty named
    /// payload. Types remain the canonical constructor parameter types.
    pub named_fields: Vec<Option<Vec<Symbol>>>,
    pub discriminants: Vec<crate::types::ConstId>,
}

impl Program {
    pub(crate) fn variant_payload_types(&self, variant: DefId) -> &[TyId] {
        match self.types.get(self.definitions[variant].ty) {
            Ty::Function { parameters, .. } => parameters,
            _ => &[],
        }
    }

    pub fn named_variant_fields(&self, variant: DefId) -> Option<&[Symbol]> {
        let DefinitionKind::Variant { parent, index } =
            self.definitions.get(variant.0 as usize)?.kind
        else {
            return None;
        };
        self.enums
            .iter()
            .find(|e| e.definition == parent)?
            .named_fields
            .get(index as usize)?
            .as_deref()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub definition: DefId,
    pub type_parameters: Vec<Symbol>,
    pub parameters: Vec<LocalId>,
    pub result: TyId,
    pub locals: Vec<Local>,
    pub clauses: Vec<Clause>,
    /// Runtime operations written inside a lexical contract boundary.
    pub contract_calls: Vec<ExprId>,
    pub body: Block,
    pub expressions: Vec<Expr>,
    pub statements: Vec<Stmt>,
}
impl Function {
    pub(crate) fn packed_place(&self, mut id: ExprId) -> Option<(ExprId, BitRange)> {
        for _ in 0..=self.expressions.len() {
            match self.expressions.get(id.0 as usize)?.kind {
                ExprKind::Group(inner) => id = inner,
                ExprKind::PackedField { storage, range } => return Some((storage, range)),
                _ => return None,
            }
        }
        None
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: Symbol,
    pub ty: TyId,
    pub mutable: bool,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub kind: ClauseKind,
    pub predicate: ExprId,
    pub result_local: Option<LocalId>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub statements: Vec<StmtId>,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: TyId,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Spawn {
        scope: u32,
        callee: ExprId,
        type_arguments: Vec<GenericArg>,
        arguments: Vec<ExprId>,
        parameter_types: Vec<TyId>,
        child_result: TyId,
        capture_type: TyId,
    },
    Constant(Constant),
    ConstTerm(crate::types::ConstId),
    Local(LocalId),
    Definition(DefId),
    Unary {
        op: UnaryOp,
        operand: ExprId,
    },
    Binary {
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
    },
    Call {
        callee: ExprId,
        type_arguments: Vec<GenericArg>,
        arguments: Vec<ExprId>,
        parameter_types: Vec<TyId>,
    },
    Field {
        base: ExprId,
        index: u32,
    },
    PackedField {
        storage: ExprId,
        range: BitRange,
    },
    PackBits {
        value: ExprId,
        range: BitRange,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    Array(Vec<ExprId>),
    Repeat {
        value: ExprId,
        count: u64,
    },
    RepeatConst {
        value: ExprId,
        count: crate::types::ConstId,
    },
    Record {
        definition: DefId,
        fields: Vec<(u32, ExprId)>,
    },
    CoerceArrayToSlice(ExprId),
    CoercePointerConst(ExprId),
    IntegerCast(ExprId),
    DynCoerce {
        value: ExprId,
        vtable: u32,
    },
    DynCall {
        receiver: ExprId,
        trait_method: DefId,
        arguments: Vec<ExprId>,
        parameter_types: Vec<TyId>,
    },
    IsVariant {
        base: ExprId,
        variant: DefId,
    },
    VariantField {
        base: ExprId,
        variant: DefId,
        index: u32,
    },
    Match {
        subject: ExprId,
        temporary: LocalId,
        arms: Vec<MatchArm>,
    },
    BlockValue {
        body: Block,
        value: Option<ExprId>,
    },
    Group(ExprId),
    TryScope {
        body: ExprId,
        boundary: u32,
    },
    Old(ExprId),
    Error,
}
#[derive(Clone, Debug)]
pub enum Constant {
    Integer {
        magnitude: u128,
        negative: bool,
    },
    Float(f64),
    Bool(bool),
    Char(char),
    String(String),
    Bytes(Arc<[u8]>),
    /// A compiler-owned, immutable native string descriptor, filled at link time.
    LinkedText(u32),
    Null,
}

impl Constant {
    pub(crate) fn has_static_origin(&self) -> bool {
        matches!(self, Self::String(_) | Self::Bytes(_) | Self::LinkedText(_))
    }

    pub(crate) fn literal_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::String(text) => Some(text.as_bytes()),
            Self::Bytes(bytes) => Some(bytes),
            _ => None,
        }
    }
}

impl PartialEq for Constant {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Integer {
                    magnitude: a,
                    negative: an,
                },
                Self::Integer {
                    magnitude: b,
                    negative: bn,
                },
            ) => a == b && an == bn,
            (Self::Float(a), Self::Float(b)) => a.to_bits() == b.to_bits(),
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Char(a), Self::Char(b)) => a == b,
            (Self::String(a), Self::String(b)) => a == b,
            (Self::Bytes(a), Self::Bytes(b)) => a == b,
            (Self::LinkedText(a), Self::LinkedText(b)) => a == b,
            (Self::Null, Self::Null) => true,
            _ => false,
        }
    }
}

impl Eq for Constant {}

pub(crate) fn linked_text_symbol(slot: u32) -> String {
    format!("__cavo_linked_text_{slot}")
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<ExprId>,
    pub value: ExprId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingMode {
    Copy,
    Move,
    Shared,
    Mutable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub ty: TyId,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Or(Vec<Pattern>),
    Record(Vec<Pattern>),
    Range {
        start: Constant,
        end: Constant,
        inclusive: bool,
    },
    Wildcard,
    Binding {
        local: LocalId,
        mode: BindingMode,
    },
    Literal(Constant),
    Variant {
        definition: DefId,
        fields: Vec<Pattern>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StmtKind {
    TryExit {
        value: ExprId,
        boundary: u32,
    },
    TaskScope {
        scope: u32,
        body: Block,
    },
    Assume(crate::contracts::SourceAssumption),
    Declare {
        local: LocalId,
        initializer: Option<ExprId>,
    },
    Expression(ExprId),
    Discard(ExprId),
    Assign {
        target: ExprId,
        op: Option<BinaryOp>,
        value: ExprId,
    },
    Return(Option<ExprId>),
    Block(Block),
    Defer {
        when: crate::syntax::ast::DeferWhen,
        /// Hidden reference bindings initialized when the cleanup is registered.
        captures: Vec<(LocalId, ExprId)>,
        body: Block,
    },
    If {
        condition: ExprId,
        then_block: Block,
        otherwise: Option<StmtId>,
    },
    While {
        condition: ExprId,
        body: Block,
    },
    For {
        initialize: Option<StmtId>,
        condition: Option<ExprId>,
        update: Option<StmtId>,
        body: Block,
    },
    ForIn {
        local: LocalId,
        iterable: ExprId,
        body: Block,
    },
    Break,
    Continue,
    Empty,
    Error,
}
