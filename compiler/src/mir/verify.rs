use super::*;
mod calls;
mod flow;
mod operations;
mod task_scopes;
use crate::diagnostic::MoveCertainty;
use crate::{hir::properties::Properties, types::Ty};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fmt,
    sync::{Arc, OnceLock},
};

const LIMIT: usize = 200_000;
const STATE_LIMIT: usize = 4_000_000;
// Retained states and transfer/edge work are different resources: even an
// acyclic CFG can copy a state onto several edges without retaining each copy.
const WORK_LIMIT: usize = 32_000_000;

#[derive(Debug, PartialEq, Eq)]
pub struct InvariantError {
    pub message: String,
    pub span: Option<Span>,
    kind: FailureKind,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FailureKind {
    Invariant,
    ResourceLimit(&'static str),
    UnfinishedResource,
    ValueUnavailable { moved_at: Option<MoveCause> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MoveCause {
    span: Span,
    certainty: MoveCertainty,
}

impl InvariantError {
    fn resource_limit(resource: &'static str) -> Self {
        Self {
            message: format!("MIR verifier {resource} budget exceeded"),
            span: None,
            kind: FailureKind::ResourceLimit(resource),
        }
    }
    pub fn new(message: String) -> Self {
        Self {
            message,
            span: None,
            kind: FailureKind::Invariant,
        }
    }
    fn unavailable(message: &str, moved_at: Option<MoveCause>) -> Self {
        Self {
            message: message.into(),
            span: None,
            kind: FailureKind::ValueUnavailable { moved_at },
        }
    }
    fn at(mut self, span: Span) -> Self {
        if self.span.is_none() {
            self.span = Some(span);
        }
        self
    }
    fn context(mut self, context: String) -> Self {
        self.message = format!("{context}: {}", self.message);
        self
    }
    pub fn user_code(&self) -> Option<&'static str> {
        match self.kind {
            FailureKind::Invariant => None,
            FailureKind::ResourceLimit(_) => Some("E-FRONTEND-LIMIT"),
            FailureKind::UnfinishedResource => Some("E-RESOURCE-FINISH"),
            FailureKind::ValueUnavailable { moved_at: Some(_) } => Some("E-MOVE-USE"),
            FailureKind::ValueUnavailable { moved_at: None } => Some("E-INIT-READ"),
        }
    }

    pub(crate) fn user_diagnostic(&self, fallback: Span) -> Option<crate::diagnostic::Diagnostic> {
        use crate::diagnostic::Diagnostic;
        let code = self.user_code()?;
        let span = self.span.unwrap_or(fallback);
        let diagnostic = match self.kind {
            FailureKind::ResourceLimit(resource) => Diagnostic::error(
                code,
                format!("this function exceeds the verifier's {resource} budget"),
                span,
            )
            .primary_label("analysis stopped before safety could be established")
            .note("resource exhaustion does not indicate that this program is unsafe")
            .help("split this function into smaller functions to reduce analysis work"),
            FailureKind::ValueUnavailable {
                moved_at: Some(moved),
            } => moved
                .certainty
                .diagnostic(span)
                .label(moved.span, "ownership moved here"),
            FailureKind::ValueUnavailable { moved_at: None } => {
                Diagnostic::error(code, "value is not initialized on every path", span)
                    .primary_label("used here before it is definitely initialized")
                    .help("initialize this place on every path before using it")
            }
            FailureKind::Invariant => return None,
            FailureKind::UnfinishedResource => Diagnostic::error(
                code,
                "resource leaves this path without an explicit finish",
                span,
            )
            .primary_label("this owner may still need to be finished")
            .help("call its finish or abort method, or move the owner into the returned value"),
        };
        Some(diagnostic)
    }
}

impl fmt::Display for InvariantError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for InvariantError {}

pub(super) struct Validated {
    setup: Arc<CachedSetup>,
    dropped: Vec<BTreeSet<u32>>,
}

struct CachedSetup {
    types: crate::types::TypeContext,
    inputs: VerificationInputs,
    // None inside the initialized cell means the recomputed facts matched
    // the verification facts, so both can use the same allocation.
    analysis_properties: OnceLock<Option<Properties>>,
}

struct VerificationInputs {
    properties: Properties,
    stable_properties: bool,
    callables: Vec<Option<TyId>>,
    signatures: calls::Signatures,
}

impl VerificationInputs {
    fn prepare(mir: &Program, program: &mut hir::Program) -> Result<Self, InvariantError> {
        let callables = callable_types(program)?;
        let signatures = calls::Signatures::prepare(mir, program)?;
        let before = program.types.interning_state();
        let properties = Properties::compute(program);
        Ok(Self {
            callables,
            signatures,
            properties,
            stable_properties: before == program.types.interning_state(),
        })
    }
}

impl Validated {
    pub(super) fn types(&self) -> &crate::types::TypeContext {
        &self.setup.types
    }

    pub(super) fn properties(&self) -> &Properties {
        &self.setup.inputs.properties
    }

    /// Use with the HIR just verified here. Later passes may intern types,
    /// but retain its declarations. Replay only computations that left the
    /// type graph intact and whose entire type environment still matches.
    pub(super) fn reusable_properties(&self, program: &hir::Program) -> Option<&Properties> {
        if self.types() != &program.types {
            return None;
        }
        if self.setup.inputs.stable_properties {
            return Some(self.properties());
        }
        self.setup
            .analysis_properties
            .get()
            .map(|properties| properties.as_ref().unwrap_or_else(|| self.properties()))
    }

    /// Compute on the current HIR after a reuse miss. Return the owned result
    /// when the computation extended the arena or started from different types.
    pub(super) fn compute_analysis_properties(
        &self,
        program: &mut hir::Program,
    ) -> Option<Properties> {
        let verified = self.types() == &program.types;
        let before = program.types.interning_state();
        let properties = Properties::compute(program);
        if !verified || before != program.types.interning_state() || self.types() != &program.types
        {
            return Some(properties);
        }
        let distinct = (properties != *self.properties()).then_some(properties);
        self.setup.analysis_properties.get_or_init(|| distinct);
        None
    }

    pub(super) fn matches_calls(&self, mir: &Program) -> bool {
        self.setup.inputs.signatures.matches_calls(mir)
    }
}

struct PreviousBodies<'a> {
    verified: &'a Validated,
    same: &'a [bool],
    same_setup: bool,
}

impl<'a> PreviousBodies<'a> {
    fn for_setup(
        (verified, same): (&'a Validated, &'a [bool]),
        setup: &Arc<CachedSetup>,
    ) -> Option<Self> {
        let same_setup = Arc::ptr_eq(&verified.setup, setup);
        let prior = &verified.setup;
        (same_setup
            || (setup.types.editor_compatibility(&prior.types).is_some()
                && prior.inputs.callables == setup.inputs.callables
                && prior
                    .inputs
                    .signatures
                    .same_dynamic(&setup.inputs.signatures)))
        .then_some(Self {
            verified,
            same,
            same_setup,
        })
    }

    fn dropped(
        &self,
        index: usize,
        body: &Body,
        current: &VerificationInputs,
    ) -> Option<&BTreeSet<u32>> {
        let previous = &self.verified.setup.inputs;
        if self.same.get(index) != Some(&true)
            || (!self.same_setup && !previous.signatures.same_direct(&current.signatures, body))
        {
            return None;
        }
        self.verified.dropped.get(index)
    }
}

impl Program {
    /// Checks executable structure, storage lifetimes and direct owned move paths.
    /// Indirect pointee initialization, loans, effects and Drop glue remain separate
    /// obligations; passing this verifier is not authorization for native codegen.
    pub fn validate(&self, program: &mut hir::Program) -> Result<(), InvariantError> {
        validate_hir(program)?;
        let inputs = VerificationInputs::prepare(self, program)?;
        self.validate_bodies(program, &inputs, None, false)
            .map(|_| ())
    }

    pub(super) fn validate_editor(
        &self,
        program: &mut hir::Program,
        previous: Option<(&Validated, &[bool])>,
        reuse_setup: bool,
    ) -> Result<(Validated, usize), InvariantError> {
        validate_hir(program)?;
        // The editor proves identical declaration and type inputs and the
        // same direct call instances before replaying the prepared arena.
        let setup = if let Some((old, _)) = previous.filter(|_| reuse_setup) {
            program.types.clone_from(&old.setup.types);
            Arc::clone(&old.setup)
        } else {
            let inputs = VerificationInputs::prepare(self, program)?;
            Arc::new(CachedSetup {
                types: program.types.editor_snapshot(),
                inputs,
                analysis_properties: OnceLock::new(),
            })
        };
        let saved = previous.and_then(|old| PreviousBodies::for_setup(old, &setup));
        let (dropped, checked) = self.validate_bodies(program, &setup.inputs, saved, true)?;
        Ok((Validated { setup, dropped }, checked))
    }

    fn validate_bodies(
        &self,
        program: &hir::Program,
        inputs: &VerificationInputs,
        previous: Option<PreviousBodies<'_>>,
        retain: bool,
    ) -> Result<(Vec<BTreeSet<u32>>, usize), InvariantError> {
        let sources = body_sources(program)?;
        let context = ValidationContext {
            program,
            properties: &inputs.properties,
            callable_types: &inputs.callables,
            signatures: &inputs.signatures,
            sources: &sources,
        };
        let mut definitions = HashSet::new();
        let mut dropped = HashMap::new();
        let mut local_drops = Vec::new();
        let mut checked = 0;
        for (index, body) in self.functions.iter().enumerate() {
            require(
                definitions.insert(body.definition),
                "duplicate MIR function",
            )?;
            let cached = previous
                .as_ref()
                .and_then(|old| old.dropped(index, body, inputs));
            let params = if let Some(saved) = cached {
                saved.clone()
            } else {
                checked += 1;
                context.check(body)?
            };
            if retain {
                local_drops.push(params.clone());
            }
            if !params.is_empty() {
                dropped.insert(body.definition, params);
            }
        }
        flow::check_generic_drops(self, program, &inputs.properties, &mut dropped)?;
        require(
            definitions.len() == program.functions.len(),
            "MIR program is missing a HIR function body",
        )?;
        Ok((local_drops, checked))
    }
}

pub(super) fn same_call_inputs(old: &Body, new: &Body) -> bool {
    calls::direct_calls(old).eq(calls::direct_calls(new))
}

fn validate_hir(program: &hir::Program) -> Result<(), InvariantError> {
    program
        .validate()
        .map_err(|error| InvariantError::new(format!("invalid HIR: {error}")))
}

struct ValidationContext<'a> {
    program: &'a hir::Program,
    properties: &'a Properties,
    callable_types: &'a [Option<TyId>],
    signatures: &'a calls::Signatures,
    sources: &'a [Option<&'a hir::Function>],
}

impl ValidationContext<'_> {
    fn check(&self, body: &Body) -> Result<BTreeSet<u32>, InvariantError> {
        let source = self
            .sources
            .get(body.definition.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(|| InvariantError::new("MIR body has no matching HIR function".into()))?;
        let verifier = Verifier {
            body,
            source,
            program: self.program,
            properties: self.properties,
            callable_types: self.callable_types,
            signatures: self.signatures,
        };
        verifier
            .structure()
            .and_then(|()| verifier.flow())
            .map_err(|error| error.context(format!("function #{}", body.definition.0)))
    }
}

fn body_sources(program: &hir::Program) -> Result<Vec<Option<&hir::Function>>, InvariantError> {
    let mut sources = vec![None; program.definitions.len()];
    for function in &program.functions {
        require(
            sources[function.definition.0 as usize]
                .replace(function)
                .is_none(),
            "duplicate HIR function body",
        )?;
    }
    Ok(sources)
}

fn callable_types(program: &mut hir::Program) -> Result<Vec<Option<TyId>>, InvariantError> {
    let mut values = Vec::with_capacity(program.definitions.len());
    for (index, definition) in program.definitions.iter().enumerate() {
        let ty = match definition.kind {
            hir::DefinitionKind::Function
                if program
                    .modular
                    .function_values
                    .contains_key(&hir::DefId(index as u32)) =>
            {
                Some(definition.ty)
            }
            hir::DefinitionKind::Function => {
                // A function value closes declaration lifetimes and applies
                // result elision. Comparing it with the unclosed declaration
                // would reject valid identity functions or lose binder scope.
                Some(
                    program
                        .types
                        .generalize_callable(definition.ty, hir::DefId(index as u32))
                        .ok_or_else(|| {
                            InvariantError::new("MIR callable generalization limit exceeded".into())
                        })?,
                )
            }
            hir::DefinitionKind::Variant { .. } => Some(definition.ty),
            _ => None,
        };
        values.push(ty);
    }
    Ok(values)
}

struct Verifier<'a> {
    body: &'a Body,
    program: &'a hir::Program,
    properties: &'a Properties,
    callable_types: &'a [Option<TyId>],
    signatures: &'a calls::Signatures,
    source: &'a hir::Function,
}

impl Verifier<'_> {
    fn ty(&self, id: TyId) -> Result<&Ty, InvariantError> {
        let ty = self
            .program
            .types
            .values()
            .get(id.0 as usize)
            .filter(|ty| !matches!(ty, Ty::Error))
            .ok_or_else(|| InvariantError::new("invalid MIR type ID".into()))?;
        require(
            self.program.types.nesting(id) <= 128,
            "MIR type depth limit exceeded",
        )?;
        require(
            match ty {
                Ty::Integer { bits, .. } => matches!(bits, 0 | 8 | 16 | 32 | 64 | 128),
                Ty::Float { bits } => matches!(bits, 32 | 64),
                _ => true,
            },
            "invalid numeric MIR type width",
        )?;
        Ok(ty)
    }
    fn local(&self, id: LocalId) -> Result<&Local, InvariantError> {
        self.body
            .locals
            .get(id.0 as usize)
            .ok_or_else(|| InvariantError::new("invalid MIR local ID".into()))
    }
    fn scope(&self, id: ScopeId) -> Result<&Scope, InvariantError> {
        self.body
            .scopes
            .get(id.0 as usize)
            .ok_or_else(|| InvariantError::new("invalid MIR scope ID".into()))
    }
    fn block(&self, id: BlockId) -> Result<&Block, InvariantError> {
        self.body
            .blocks
            .get(id.0 as usize)
            .ok_or_else(|| InvariantError::new("invalid MIR block ID".into()))
    }
    fn compatible(&self, actual: TyId, expected: TyId) -> Result<(), InvariantError> {
        self.ty(actual)?;
        self.ty(expected)?;
        if self.program.types.compatible(actual, expected) {
            return Ok(());
        }
        Err(InvariantError::new(format!(
            "MIR value type mismatch: {:?} versus {:?}",
            self.ty(actual)?,
            self.ty(expected)?
        )))
    }
    fn place(&self, place: &Place) -> Result<TyId, InvariantError> {
        require(
            place.projection.len() <= 128,
            "MIR projection depth limit exceeded",
        )?;
        let local = self.local(place.local)?;
        let mut ty = local.ty;
        let mut variant = None;
        for (index, projection) in place.projection.iter().enumerate() {
            ty = match projection {
                Projection::Deref if index == 0 && local.kind == LocalKind::Address => ty,
                Projection::Deref => match self.ty(ty)? {
                    Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                    _ => return fail("dereference projection requires a reference or pointer"),
                },
                Projection::Downcast(selected) => {
                    require(
                        variant.is_none(),
                        "nested downcast requires a payload field",
                    )?;
                    self.variant_fields(ty, *selected)?;
                    variant = Some(*selected);
                    ty
                }
                Projection::Field(field) => {
                    require(
                        crate::cell::element(self.program, ty).is_none()
                            && crate::locks::guard(self.program, ty).is_none(),
                        "Cell payload cannot be accessed by an ordinary field projection",
                    )?;
                    let fields = match variant.take() {
                        Some(selected) => self.variant_fields(ty, selected)?,
                        None => self.properties.fields(ty).ok_or_else(|| {
                            InvariantError::new("invalid record field projection".into())
                        })?,
                    };
                    *fields.get(*field as usize).ok_or_else(|| {
                        InvariantError::new("field projection is out of range".into())
                    })?
                }
                Projection::Index(index) => {
                    let index = self.local(*index)?;
                    require(
                        index.kind != LocalKind::Address
                            && matches!(
                                self.ty(index.ty)?,
                                Ty::Integer {
                                    signed: false,
                                    bits: 0
                                }
                            ),
                        "index must have usize value type",
                    )?;
                    match self.ty(ty)? {
                        Ty::Array { inner, .. }
                        | Ty::SymbolicArray { inner, .. }
                        | Ty::Slice(inner) => *inner,
                        _ => return fail("index projection requires an array or slice"),
                    }
                }
            };
        }
        if local.kind == LocalKind::Address {
            require(
                place.projection.first() == Some(&Projection::Deref),
                "internal place handle used as an ordinary value",
            )?;
        }
        require(variant.is_none(), "downcast must select a payload field")?;
        self.ty(ty)?;
        Ok(ty)
    }
    fn operand(&self, operand: &Operand) -> Result<TyId, InvariantError> {
        match operand {
            Operand::Copy(place) => {
                let ty = self.value_place(place)?;
                require(
                    self.properties.get(ty).copy,
                    "Copy operand has a non-Copy type",
                )?;
                Ok(ty)
            }
            Operand::Move(place) => self.value_place(place),
            Operand::ConstTerm { value, ty } => {
                let term = self
                    .program
                    .types
                    .active_const_term(*value)
                    .ok_or_else(|| {
                        InvariantError::new("invalid symbolic constant operand".into())
                    })?;
                self.compatible(term.ty, *ty)?;
                Ok(*ty)
            }
            Operand::Unit => Ok(TyId::VOID),
            Operand::Function { definition, ty } => self.function_operand(*definition, *ty),
            Operand::Constant { value, ty } => {
                let kind = self.ty(*ty)?;
                let valid = match value {
                    hir::Constant::Integer {
                        magnitude,
                        negative,
                    } => match kind {
                        Ty::Integer { signed, bits } => {
                            let bits = if *bits == 0 { 64 } else { *bits };
                            if !signed && *negative {
                                false
                            } else if *signed {
                                let bound = 1u128
                                    .checked_shl(u32::from(bits.saturating_sub(1)))
                                    .unwrap_or(0);
                                if *negative {
                                    *magnitude <= bound
                                } else {
                                    *magnitude < bound
                                }
                            } else {
                                bits == 128 || *magnitude < (1u128 << bits)
                            }
                        }
                        _ => false,
                    },
                    hir::Constant::Float(_) => matches!(kind, Ty::Float { .. }),
                    hir::Constant::Bool(_) => matches!(kind, Ty::Bool),
                    hir::Constant::Char(_) => matches!(kind, Ty::Char),
                    hir::Constant::Null => matches!(kind, Ty::Pointer { .. }),
                    hir::Constant::String(_) | hir::Constant::LinkedText(_) => {
                        matches!(kind, Ty::Reference { mutable: false, inner, .. } if *inner == TyId::STR)
                    }
                    hir::Constant::Bytes(_) => self.program.types.byte_slice_element(*ty).is_some(),
                };
                require(valid, "constant does not fit its MIR type")?;
                Ok(*ty)
            }
        }
    }
    fn function_operand(&self, definition: hir::DefId, ty: TyId) -> Result<TyId, InvariantError> {
        let expected = self
            .callable_types
            .get(definition.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(|| {
                InvariantError::new("function operand does not name a callable definition".into())
            })?;
        // The address must satisfy its exposed type. A wider row/view is safe;
        // a source operand cannot claim purer effects than the actual function.
        self.compatible(expected, ty)?;
        let binders = |ty| match self.program.types.get(ty) {
            Ty::ForAll { parameters, .. } => *parameters,
            _ => 0,
        };
        // The address retains its declaration's binder universe. Narrowing a
        // universal value belongs to the destination conversion, not a rewrite
        // of a direct-call operand whose resolved signature is checked separately.
        require(
            binders(expected) == binders(ty),
            "function operand does not retain its universal region binders",
        )?;
        require(
            matches!(self.ty(ty)?, Ty::Function { .. } | Ty::ForAll { .. }),
            "function operand has non-callable type",
        )?;
        Ok(ty)
    }
    fn rvalue(&self, value: &Rvalue, expected: TyId) -> Result<(), InvariantError> {
        match value {
            Rvalue::IntegerCast { operand, target } => {
                require(
                    matches!(self.ty(self.operand(operand)?)?, Ty::Integer { .. })
                        && matches!(self.ty(*target)?, Ty::Integer { .. }),
                    "integer conversion has noninteger types",
                )?;
                self.compatible(*target, expected)
            }
            Rvalue::IsVariant { .. } | Rvalue::RepeatConst { .. } | Rvalue::DynCoerce { .. } => {
                self.extended_value(value, expected)
            }
            Rvalue::Use(value) => self.compatible(self.operand(value)?, expected),
            Rvalue::Unary { op, operand } => {
                let ty = self.operand(operand)?;
                self.compatible(ty, expected)?;
                let valid = match op {
                    UnaryOp::Negate | UnaryOp::Positive => self.program.types.numeric(ty),
                    UnaryOp::Not => ty == TyId::BOOL,
                    UnaryOp::BitNot => self.program.types.integer(ty),
                    _ => false,
                };
                require(valid, "invalid MIR unary operation")
            }
            Rvalue::Binary { op, left, right } => {
                let left = self.operand(left)?;
                let right = self.operand(right)?;
                self.compatible(left, right)?;
                let valid = match op {
                    BinaryOp::And | BinaryOp::Or => false,
                    BinaryOp::Equal | BinaryOp::NotEqual => {
                        expected == TyId::BOOL
                            && (self.program.types.numeric(left)
                                || matches!(self.ty(left)?, Ty::Bool | Ty::Char))
                    }
                    BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual => {
                        expected == TyId::BOOL
                            && (self.program.types.numeric(left) || left == TyId::CHAR)
                    }
                    BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::BitXor
                    | BinaryOp::ShiftLeft
                    | BinaryOp::ShiftRight
                    | BinaryOp::Remainder => expected == left && self.program.types.integer(left),
                    _ => expected == left && self.program.types.numeric(left),
                };
                require(valid, "invalid MIR binary operation")
            }
            Rvalue::Borrow { mutable, place } => {
                let actual = self.value_place(place)?;
                match self.ty(expected)? {
                    Ty::Reference {
                        inner,
                        mutable: target,
                        ..
                    } if mutable == target => self.compatible(actual, *inner),
                    _ => fail("borrow has an incompatible reference result type"),
                }
            }
            Rvalue::AddressOf(_) => fail("place capture must initialize an internal address local"),
            Rvalue::Array(values) => match self.ty(expected)? {
                Ty::Array { inner, length } if *length == values.len() as u64 => {
                    for value in values {
                        self.compatible(self.operand(value)?, *inner)?;
                    }
                    Ok(())
                }
                _ => fail("array aggregate has an incompatible type or length"),
            },
            Rvalue::Repeat { value, count } => match self.ty(expected)? {
                Ty::Array { inner, length } if length == count => {
                    let actual = self.operand(value)?;
                    self.compatible(actual, *inner)?;
                    require(
                        *count <= 1 || self.properties.get(actual).copy,
                        "repeated element is not Copy",
                    )
                }
                _ => fail("repeat aggregate has an incompatible type or length"),
            },
            Rvalue::Record { definition, fields } => {
                require(
                    Some(*definition) != self.program.thread_executor
                        && Some(*definition) != self.program.local_spawner
                        && Some(*definition) != self.program.supervisor
                        && Some(*definition) != self.program.observation
                        && Some(*definition) != self.program.local_key
                        && Some(*definition) != self.program.sender
                        && Some(*definition) != self.program.receiver
                        && Some(*definition) != self.program.mutex
                        && Some(*definition) != self.program.mutex_guard
                        && Some(*definition) != self.program.condvar
                        && Some(*definition) != self.program.arc
                        && Some(*definition) != self.program.weak
                        && Some(*definition) != self.program.cell
                        && Some(*definition) != self.program.atomic
                        && Some(*definition) != self.program.owned
                        && Some(*definition) != self.program.vector,
                    "opaque owned storage cannot be constructed as a record",
                )?;
                require(
                    matches!(self.ty(expected)?, Ty::Named { definition: actual, .. } if actual == definition),
                    "record aggregate has a different nominal type",
                )?;
                let expected_fields = self
                    .properties
                    .fields(expected)
                    .ok_or_else(|| InvariantError::new("aggregate is not a record".into()))?;
                require(
                    if self.properties.union(expected) {
                        fields.len() == 1
                    } else {
                        fields.len() == expected_fields.len()
                    },
                    "record aggregate is incomplete",
                )?;
                let mut seen = HashSet::new();
                for (index, value) in fields {
                    let expected = expected_fields.get(*index as usize).ok_or_else(|| {
                        InvariantError::new("aggregate field index is out of range".into())
                    })?;
                    require(seen.insert(*index), "duplicate record aggregate field")?;
                    self.compatible(self.operand(value)?, *expected)?;
                }
                Ok(())
            }
            Rvalue::Variant { definition, fields } => {
                let parameters = self
                    .properties
                    .variant_fields(expected, *definition)
                    .ok_or_else(|| {
                        InvariantError::new(
                            "variant does not belong to the destination enum".into(),
                        )
                    })?;
                require(
                    fields.len() == parameters.len(),
                    "variant payload count mismatch",
                )?;
                for (value, &parameter) in fields.iter().zip(parameters) {
                    self.compatible(self.operand(value)?, parameter)?;
                }
                Ok(())
            }
            Rvalue::ArrayToSlice(value) => {
                let actual = self.operand(value)?;
                match (self.ty(actual)?, self.ty(expected)?) {
                    (
                        Ty::Reference {
                            inner: a,
                            mutable: am,
                            ..
                        },
                        Ty::Reference {
                            inner: b,
                            mutable: bm,
                            ..
                        },
                    ) if am == bm => match (self.ty(*a)?, self.ty(*b)?) {
                        (
                            Ty::Array { inner: a, .. } | Ty::SymbolicArray { inner: a, .. },
                            Ty::Slice(b),
                        ) => self.compatible(*a, *b),
                        _ => fail("invalid array-to-slice conversion"),
                    },
                    _ => fail("array-to-slice conversion requires matching reference types"),
                }
            }
            Rvalue::PointerToConst(value) => require(
                self.program
                    .types
                    .pointer_const_coercion(self.operand(value)?, expected),
                "pointer const conversion must preserve the exact pointee type",
            ),
            Rvalue::Length(place) => {
                let ty = self.value_place(place)?;
                require(
                    matches!(
                        self.ty(ty)?,
                        Ty::Array { .. } | Ty::SymbolicArray { .. } | Ty::Slice(_)
                    ),
                    "length requires an array or slice",
                )?;
                require(
                    matches!(
                        self.ty(expected)?,
                        Ty::Integer {
                            signed: false,
                            bits: 0
                        }
                    ),
                    "length result must be usize",
                )
            }
        }
    }
    fn assignment(&self, destination: &Place, value: &Rvalue) -> Result<(), InvariantError> {
        if let Rvalue::AddressOf(source) = value {
            let target = self.local(destination.local)?;
            require(
                target.kind == LocalKind::Address && destination.projection.is_empty(),
                "place capture requires an address local destination",
            )?;
            self.compatible(self.value_place(source)?, target.ty)
        } else {
            self.rvalue(value, self.value_place(destination)?)
        }
    }
    fn needs_checked(&self, value: &Rvalue) -> Result<bool, InvariantError> {
        let operand = match value {
            Rvalue::IntegerCast { .. } => return Ok(true),
            Rvalue::Unary {
                op: UnaryOp::Negate,
                operand,
            } => operand,
            Rvalue::Binary {
                op:
                    BinaryOp::Add
                    | BinaryOp::Subtract
                    | BinaryOp::Multiply
                    | BinaryOp::Divide
                    | BinaryOp::Remainder
                    | BinaryOp::ShiftLeft
                    | BinaryOp::ShiftRight,
                left,
                ..
            } => left,
            _ => return Ok(false),
        };
        Ok(self.program.types.integer(self.operand(operand)?))
    }
    fn structure(&self) -> Result<(), InvariantError> {
        require(
            self.body.blocks.len() <= LIMIT
                && self.body.locals.len() <= LIMIT
                && self.body.scopes.len() <= LIMIT,
            "MIR arena limit exceeded",
        )?;
        let source = self.source;
        self.compatible(self.body.result, source.result)?;
        self.block(self.body.entry)?;
        let returned = self.local(self.body.return_local)?;
        require(
            returned.kind == LocalKind::Return,
            "return local has the wrong kind",
        )?;
        self.compatible(returned.ty, self.body.result)?;
        let mut parameters = Vec::new();
        for (index, local) in self.body.locals.iter().enumerate() {
            self.ty(local.ty)?;
            self.scope(local.scope)?;
            require(
                local.kind != LocalKind::Return || index == self.body.return_local.0 as usize,
                "multiple return locals",
            )?;
            if local.kind == LocalKind::Parameter {
                parameters.push(local.ty);
            }
        }
        require(
            parameters.len() == source.parameters.len(),
            "MIR parameter count mismatch",
        )?;
        for (actual, expected) in parameters.into_iter().zip(&source.parameters) {
            self.compatible(actual, source.locals[expected].ty)?;
        }
        for (index, scope) in self.body.scopes.iter().enumerate() {
            require(
                if index == 0 {
                    scope.parent.is_none()
                } else {
                    scope
                        .parent
                        .is_some_and(|parent| (parent.0 as usize) < index)
                },
                "scope tree is not rooted or has a forward parent",
            )?;
        }
        let mut remaining = LIMIT;
        let mut arguments = vec![false; self.body.locals.len()];
        for (index, block) in self.body.blocks.iter().enumerate() {
            remaining = remaining
                .checked_sub(block.statements.len() + 1)
                .ok_or_else(|| InvariantError::new("MIR instruction limit exceeded".into()))?;
            self.block_structure(block)
                .map_err(|error| InvariantError::new(format!("bb{index}: {error}")))?;
            for statement in &block.statements {
                if let StatementKind::Argument(local) = statement.kind {
                    require(
                        index == self.body.entry.0 as usize && !arguments[local.0 as usize],
                        "parameter must be initialized exactly once in the entry block",
                    )?;
                    arguments[local.0 as usize] = true;
                }
            }
        }
        require(
            self.body
                .locals
                .iter()
                .zip(arguments)
                .all(|(local, initialized)| local.kind != LocalKind::Parameter || initialized),
            "parameter has no incoming argument initialization",
        )?;
        Ok(())
    }
    fn block_structure(&self, block: &Block) -> Result<(), InvariantError> {
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::EndDeferCapture(local) => {
                    require(
                        matches!(self.ty(self.local(*local)?.ty)?, Ty::Reference { .. })
                            && block.cleanup.is_some(),
                        "defer capture endpoint requires reference storage in cleanup",
                    )?;
                }
                StatementKind::RegistryStart(local) => {
                    require(
                        self.local(*local)?.kind == LocalKind::TaskRegistry,
                        "registry_start requires internal registry storage",
                    )?;
                }
                StatementKind::Contract(contract) => {
                    for argument in &contract.atom.arguments {
                        self.operand(argument)?;
                    }
                    if let crate::contracts::Action::Assume { reason } = &contract.action {
                        require(
                            !reason.trim().is_empty(),
                            "contract assumption has no justification",
                        )?;
                    }
                }
                StatementKind::IteratorStart { iterator, value } => {
                    self.iterator_element(*iterator)?;
                    self.compatible(self.operand(value)?, self.local(*iterator)?.ty)?;
                }
                StatementKind::EnterScope(scope) | StatementKind::ExitScope(scope) => {
                    self.scope(*scope)?;
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    self.local(*local)?;
                }
                StatementKind::Argument(local) => require(
                    self.local(*local)?.kind == LocalKind::Parameter,
                    "argument instruction requires a parameter local",
                )?,
                StatementKind::Assign { destination, value } => {
                    require(
                        !self.needs_checked(value)?,
                        "checked integer operation is missing its explicit trap edge",
                    )?;
                    self.assignment(destination, value)?
                }
            }
        }
        match &block.terminator {
            Terminator::Poll { normal, cancel, .. } => {
                require(
                    block.cleanup.is_none(),
                    "cancellation checkpoint inside cleanup",
                )?;
                self.block(*normal)?;
                require(
                    self.block(*cancel)?.cleanup == Some(ExitKind::Cancel),
                    "checkpoint requires cancellation cleanup",
                )?;
            }
            Terminator::Spawn { .. } => self.spawn_structure(&block.terminator)?,
            Terminator::TaskDrain {
                scope,
                registry,
                next,
                abort,
                exit,
            } => {
                self.task_registry(*scope, *registry)?;
                self.block(*next)?;
                require(
                    matches!(self.block(*abort)?.terminator, Terminator::Abort),
                    "fatal scope drain failure must abort",
                )?;
                super::tasks::lower_scope(self.body, *scope, *exit)
                    .map_err(|e| InvariantError::new(e.to_string()))?;
            }
            Terminator::Goto(target) => {
                self.block(*target)?;
            }
            Terminator::Switch { condition, yes, no } => {
                self.compatible(self.operand(condition)?, TyId::BOOL)?;
                self.block(*yes)?;
                self.block(*no)?;
            }
            Terminator::Call { .. } => self.call_structure(&block.terminator)?,
            Terminator::DynCall { .. } => self.dynamic_structure(&block.terminator)?,
            Terminator::IteratorNext {
                iterator,
                destination,
                some,
                none,
            } => self.iterator_structure(*iterator, destination, *some, *none)?,
            Terminator::Checked {
                value,
                destination,
                normal,
                trap,
            } => {
                require(
                    self.needs_checked(value)?,
                    "checked terminator requires a trapping integer operation",
                )?;
                self.assignment(destination, value)?;
                self.block(*normal)?;
                require(
                    matches!(self.block(*trap)?.terminator, Terminator::Abort),
                    "arithmetic trap must abort",
                )?;
            }
            Terminator::Bounds {
                base,
                index,
                normal,
                trap,
            } => {
                require(
                    matches!(
                        self.ty(self.place(base)?)?,
                        Ty::Array { .. } | Ty::SymbolicArray { .. } | Ty::Slice(_)
                    ),
                    "bounds check requires an array or slice",
                )?;
                let index = self.local(*index)?;
                require(
                    index.kind != LocalKind::Address
                        && matches!(
                            self.ty(index.ty)?,
                            Ty::Integer {
                                signed: false,
                                bits: 0
                            }
                        ),
                    "bounds index must be usize",
                )?;
                self.block(*normal)?;
                require(
                    matches!(self.block(*trap)?.terminator, Terminator::Abort),
                    "bounds trap must abort",
                )?;
            }
            Terminator::Drop {
                place,
                next,
                unwind,
            } => {
                self.place(place)?;
                require(
                    self.local(place.local)?.kind != LocalKind::ArrayIterator
                        || place.projection.is_empty(),
                    "owned iterator cleanup must drop its entire remaining tail",
                )?;
                self.block(*next)?;
                require(
                    matches!(self.block(*unwind)?.terminator, Terminator::Abort),
                    "Drop glue panic must abort",
                )?;
            }
            Terminator::Resume(reason) => require(
                *reason != ExitKind::Normal,
                "normal exit cannot resume unwinding",
            )?,
            Terminator::Return | Terminator::Abort | Terminator::Unreachable => {}
        }
        Ok(())
    }
    fn abnormal_target(&self, target: BlockId, kind: ExitKind) -> Result<(), InvariantError> {
        let block = self.block(target)?;
        require(
            block.cleanup == Some(kind) || matches!(block.terminator, Terminator::Abort),
            "abnormal edge does not enter matching cleanup",
        )
    }
}

fn require(condition: bool, message: &str) -> Result<(), InvariantError> {
    if condition { Ok(()) } else { fail(message) }
}
fn fail<T>(message: &str) -> Result<T, InvariantError> {
    Err(InvariantError::new(message.into()))
}

#[cfg(test)]
mod editor_properties_tests {
    use super::*;

    #[test]
    fn verified_properties_are_shared_only_with_the_current_type_arena() {
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add("main.cavo", "i32 main() { return 42; }".into())
            .unwrap();
        compilation.parse(file);
        let mut hir = compilation.check_types().unwrap();
        let mir = super::super::lower(&mut hir).unwrap();
        let (mut verified, _) = mir.validate_editor(&mut hir, None, false).unwrap();
        assert!(verified.reusable_properties(&hir).is_some());

        // Exercise a setup whose initial property computation extended the
        // type arena. The editor must verify reuse from the final state.
        Arc::get_mut(&mut verified.setup)
            .unwrap()
            .inputs
            .stable_properties = false;
        assert!(verified.reusable_properties(&hir).is_none());
        assert!(verified.compute_analysis_properties(&mut hir).is_none());
        assert!(verified.reusable_properties(&hir).is_some());

        hir.types.intern(Ty::Array {
            inner: TyId::BOOL,
            length: 317,
        });
        assert!(verified.reusable_properties(&hir).is_none());
        assert!(verified.compute_analysis_properties(&mut hir).is_some());
    }
}
