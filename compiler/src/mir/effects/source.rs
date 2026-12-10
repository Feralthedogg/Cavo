//! Conservative source precheck needed before deferred bodies can be lowered.
//! Actual MIR effects are analyzed independently after cleanup construction.

use super::{Boundedness, EffectCall, FunctionEffects, InvariantError, Unknown, error, propagate};
use crate::{
    diagnostic::{Diagnostic, report},
    hir::{
        self, ExprKind as H, StmtKind as S,
        properties::{Properties, Structural},
    },
    source::Span,
    types::{EffectRow, EffectTerm, Ty, TyId},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct CleanupError {
    pub span: Span,
    pub message: String,
}

/// Snapshot for one validated, unchanged HIR program. Recompute after edits;
/// this is a source lowering precondition, not a reusable effect certificate.
pub struct CleanupCandidates {
    allowed: Vec<bool>,
    bounded_leaves: Vec<bool>,
    properties: Properties,
}

impl CleanupCandidates {
    pub(in crate::mir) fn properties(&self) -> &Properties {
        &self.properties
    }

    pub(crate) fn can_omit_checkpoint(&self, definition: hir::DefId) -> bool {
        self.bounded_leaves
            .get(definition.0 as usize)
            .copied()
            .unwrap_or(false)
    }
    pub fn allows(&self, definition: hir::DefId) -> bool {
        self.allowed
            .get(definition.0 as usize)
            .copied()
            .unwrap_or(false)
    }
}

pub fn cleanup_candidates(program: &mut hir::Program) -> Result<CleanupCandidates, InvariantError> {
    program
        .validate()
        .map_err(|problem| error(&format!("invalid cleanup input HIR: {problem}")))?;
    cleanup_candidates_validated(program)
}

pub(in crate::mir) fn cleanup_candidates_validated(
    program: &mut hir::Program,
) -> Result<CleanupCandidates, InvariantError> {
    let properties = Properties::compute(program);
    let bounded_drops = prepare_drop_bounds(program, &properties);
    let mut indices = vec![None; program.definitions.len()];
    for (index, function) in program.functions.iter().enumerate() {
        indices[function.definition.0 as usize] = Some(index);
    }
    let mut summaries = Vec::with_capacity(program.functions.len());
    let mut dependencies = Vec::with_capacity(program.functions.len());
    for function in &program.functions {
        let scan = Scan::run(
            program,
            function,
            &function.body,
            &properties,
            Mode::Function(&bounded_drops),
        );
        let (summary, calls) = summarize_source(function, scan, &indices, &properties, program);
        summaries.push(summary);
        dependencies.push(calls);
    }
    propagate(&dependencies, &mut summaries)?;
    let mut bounded_leaves = vec![false; program.definitions.len()];
    for summary in summaries {
        bounded_leaves[summary.definition.0 as usize] = summary.cleanup_safe();
    }
    // A body may qualify for checkpoint omission without publishing a bounded
    // API. Conversely an interface promise cannot manufacture a body proof.
    let mut allowed = bounded_leaves.clone();
    for (&definition, contract) in &program.modular.functions {
        if crate::modular::usable(program, definition) {
            let index = definition.0 as usize;
            if indices[index].is_some() {
                // A local body's inferred failure is never replaced by its
                // declared promise, including the implicit Drop contract.
                allowed[index] &= contract.cleanup_safe();
            } else {
                allowed[index] = contract.cleanup_safe();
            }
        }
    }
    for (&definition, &role) in &program.contracts.intrinsics {
        allowed[definition.0 as usize] = super::intrinsic_cleanup_safe(definition, role);
    }
    Ok(CleanupCandidates {
        allowed,
        bounded_leaves,
        properties,
    })
}

type BoundedDrops = BTreeMap<TyId, Vec<hir::DefId>>;

fn prepare_drop_bounds(program: &mut hir::Program, properties: &Properties) -> BoundedDrops {
    let descriptors: BTreeSet<_> = program
        .types
        .effect_rows()
        .iter()
        .flat_map(|row| &row.terms)
        .filter_map(|term| {
            if let crate::types::EffectTerm::Drop(ty) = term {
                Some(program.types.drop_effect_type(*ty))
            } else {
                None
            }
        })
        .collect();
    let checked_drops = checked_drop_envelope(program).is_some();
    let local_types = program
        .functions
        .iter()
        .flat_map(|function| function.locals.iter().map(|local| local.ty))
        .filter(|&ty| checked_drops && properties.get(ty).may_drop);
    let types: BTreeSet<_> = descriptors.iter().copied().chain(local_types).collect();
    let mut bounded = BTreeMap::new();
    for ty in types {
        let mut bound = describe_drop(program, ty, properties);
        if checked_drops && bound.bounded {
            bounded.insert(ty, std::mem::take(&mut bound.destructors));
        }
        if descriptors.contains(&ty) {
            register_drop_bound(program, ty, bound, properties);
        }
    }
    bounded
}

pub(crate) fn prepare_drop_descriptors(
    program: &mut hir::Program,
    descriptors: BTreeSet<TyId>,
    properties: &Structural,
) {
    for ty in descriptors {
        if !program.types.has_drop_bound(ty) && describable_drop(program, ty, properties) {
            let bound = describe_drop(program, ty, properties);
            program.types.set_drop_bound(ty, bound.row, bound.exact);
        }
    }
}

fn register_drop_bound(
    program: &mut hir::Program,
    ty: TyId,
    bound: DropBound,
    properties: &Structural,
) {
    if describable_drop(program, ty, properties) {
        program.types.set_drop_bound(ty, bound.row, bound.exact);
    }
}

fn describable_drop(program: &hir::Program, ty: TyId, properties: &Structural) -> bool {
    match program
        .types
        .generic_arguments_concrete(&[crate::types::GenericArg::Type(ty)])
    {
        Ok(true) => true,
        // A generated environment has a known field layout even in a template.
        // Its owned captures can still contribute symbolic drop(T) terms.
        Ok(false) => matches!(program.types.get(ty), Ty::Named { definition, .. }
            if properties.fields(ty).is_some()
                && program.closures.iter().any(|closure| closure.environment == *definition)),
        Err(_) => false,
    }
}

struct DropBound {
    row: EffectRow,
    exact: bool,
    bounded: bool,
    destructors: Vec<hir::DefId>,
}

impl DropBound {
    fn uncertain(&mut self) {
        self.row.fixed.extend(conservative_drop_effects());
        self.exact = false;
        self.bounded = false;
    }
}

/// Describe owned cleanup using declared destructor bounds and structural fields.
/// MIR analysis still checks the actual cleanup paths and destructor bodies.
pub(crate) fn drop_effect_row(
    program: &mut hir::Program,
    root: TyId,
    properties: &Structural,
) -> EffectRow {
    describe_drop(program, root, properties).row
}

fn describe_drop(program: &mut hir::Program, root: TyId, properties: &Structural) -> DropBound {
    let mut bound = DropBound {
        row: EffectRow::default(),
        exact: true,
        bounded: true,
        destructors: Vec::new(),
    };
    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > 2048 {
            bound.uncertain();
            break;
        }
        collect_type_drop_effects(program, ty, properties, &mut bound, &mut pending);
    }
    bound
}

fn conservative_drop_effects() -> [super::Effect; 3] {
    [
        super::Effect::MemoryWrite,
        super::Effect::MemoryFree,
        super::Effect::Ffi,
    ]
}

fn builtin_drop_effects(
    program: &hir::Program,
    ty: crate::types::TyId,
    bound: &mut DropBound,
    pending: &mut Vec<crate::types::TyId>,
) -> bool {
    if crate::owned::dynamic_element(program, ty).is_some() {
        bound.uncertain();
        return true;
    }
    let effects = &mut bound.row.fixed;
    if let Some(inner) =
        crate::vector::element(program, ty).or_else(|| crate::owned::element(program, ty))
    {
        effects.insert(super::Effect::MemoryFree);
        pending.push(inner);
        return true;
    }
    if let Some((_, inner)) = crate::channel::endpoint(program, ty) {
        effects.extend([super::Effect::MemoryWrite, super::Effect::MemoryFree]);
        pending.push(inner);
        return true;
    }
    if let Some(inner) = crate::locks::element(program, ty) {
        effects.extend([super::Effect::MemoryWrite, super::Effect::MemoryFree]);
        pending.push(inner);
        return true;
    }
    if crate::locks::guard(program, ty).is_some() {
        effects.insert(super::Effect::MemoryWrite);
        return true;
    }
    if crate::locks::condvar(program, ty) {
        effects.insert(super::Effect::MemoryFree);
        return true;
    }
    if let Some((kind, inner)) = crate::shared::owner(program, ty) {
        effects.extend([super::Effect::MemoryWrite, super::Effect::MemoryFree]);
        if matches!(kind, crate::shared::Ownership::Strong) {
            pending.push(inner);
        }
        return true;
    }
    if crate::supervised::affine(program, ty) {
        effects.extend(conservative_drop_effects());
        return true;
    }
    crate::tasks::task_arguments(program, ty).is_some()
}

fn collect_type_drop_effects(
    program: &mut hir::Program,
    ty: TyId,
    properties: &Structural,
    bound: &mut DropBound,
    pending: &mut Vec<TyId>,
) {
    if builtin_drop_effects(program, ty, bound, pending) || !properties.get(ty).may_drop {
        return;
    }
    if matches!(program.types.get(ty), Ty::Parameter { .. }) {
        bound.row.terms.insert(EffectTerm::Drop(ty));
        return;
    }
    match hir::traits::select_drop(program, ty) {
        Ok(Some(selected)) => include_destructor(program, ty, &selected, bound),
        Ok(None) => {}
        Err(_) => {
            bound.uncertain();
            return;
        }
    }
    collect_structural_drop_children(program, ty, properties, bound, pending);
}

fn include_destructor(
    program: &mut hir::Program,
    ty: TyId,
    selected: &hir::traits::MethodSelection,
    bound: &mut DropBound,
) {
    let Some(contract) = program.modular.functions.get(&selected.definition) else {
        bound.uncertain();
        return;
    };
    bound.bounded &= contract.cleanup_safe();
    bound.destructors.push(selected.definition);
    if contract.inherited_effects {
        // Inherited effects bound the destructor. Its cleanup still has the
        // type's symbolic effect at a caller, including in an expected row.
        bound.row.terms.insert(EffectTerm::Drop(ty));
        program.types.intern_drop_type_row(ty);
        return;
    }
    bound.exact &= contract.explicit;
    if let Some(row) = contract.row
        && let Ok(row) =
            program
                .types
                .substitute_effect_row(row, selected.definition, &selected.type_arguments)
    {
        bound.row.union(program.types.effect_row(row));
    } else {
        bound.exact &= contract.row.is_none();
        bound.row.fixed.extend(&contract.upper);
    }
}

fn collect_structural_drop_children(
    program: &mut hir::Program,
    ty: crate::types::TyId,
    properties: &Structural,
    bound: &mut DropBound,
    pending: &mut Vec<crate::types::TyId>,
) {
    use crate::types::Ty;
    match program.types.get(ty).clone() {
        Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => pending.push(inner),
        Ty::Named {
            definition,
            arguments,
        } => {
            if let Some(fields) = properties.fields(ty) {
                pending.extend(fields.iter().copied());
                return;
            }
            let Some(variants) = program
                .enums
                .iter()
                .find(|item| item.definition == definition)
                .map(|item| item.variants.clone())
            else {
                bound.uncertain();
                return;
            };
            for variant in variants {
                let Ty::Function { parameters, .. } =
                    program.types.get(program.definitions[variant].ty).clone()
                else {
                    continue;
                };
                for field in parameters {
                    match program
                        .types
                        .substitute_generics(field, definition, &arguments)
                    {
                        Ok(substituted) => pending.push(substituted),
                        Err(_) => bound.uncertain(),
                    }
                }
            }
        }
        _ => bound.uncertain(),
    }
}

fn checked_drop_envelope(program: &hir::Program) -> Option<&crate::modular::Contract> {
    let role = program
        .traits
        .iter()
        .find(|t| t.language_item == Some(hir::traits::LanguageItem::Drop))?;
    let method = role.methods.first()?;
    let contract = program.modular.functions.get(&method.definition)?;
    // The language role imposes this bound on every implementation. Actual
    // destructor validation remains mandatory; an arbitrary annotation or a
    // missing role cannot provide this generic cleanup obligation.
    contract.cleanup_safe().then_some(contract)
}

fn bounded_scalar_clauses(program: &hir::Program, function: &hir::Function) -> bool {
    use crate::syntax::ast::UnaryOp;
    use crate::types::Ty;

    let mut pending: Vec<_> = function
        .clauses
        .iter()
        .map(|clause| clause.predicate)
        .collect();
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id.0) {
            continue;
        }
        let expression = &function.expressions[id];
        if !matches!(
            program.types.get(expression.ty),
            Ty::Bool | Ty::Char | Ty::Integer { .. } | Ty::Float { .. }
        ) {
            return false;
        }
        match expression.kind {
            H::Local(_) | H::Constant(_) => {}
            H::Group(operand)
            | H::Old(operand)
            | H::IntegerCast(operand)
            | H::Unary {
                op: UnaryOp::Positive | UnaryOp::Negate | UnaryOp::Not | UnaryOp::BitNot,
                operand,
            } => pending.push(operand),
            H::Binary { left, right, .. } => pending.extend([left, right]),
            _ => return false,
        }
    }
    true
}

fn summarize_source(
    function: &hir::Function,
    scan: Scan,
    indices: &[Option<usize>],
    properties: &Properties,
    program: &hir::Program,
) -> (FunctionEffects, Vec<EffectCall>) {
    let mut summary = FunctionEffects::empty(function.definition);
    summary.include(&scan.indirect);
    // Scalar clauses can branch to a fatal trap but cannot poll or call.
    if scan.problem.is_some() || !bounded_scalar_clauses(program, function) {
        summary.bounded = Boundedness::Unknown;
        summary.unknown.insert(Unknown::IndirectCall);
    }
    if scan.cyclic {
        summary.bounded = Boundedness::MayDiverge;
    }
    if function
        .locals
        .iter()
        .any(|local| properties.get(local.ty).may_drop)
    {
        if let Some(contract) = checked_drop_envelope(program) {
            for local in &function.locals {
                if !properties.get(local.ty).may_drop {
                    continue;
                }
                let row = if let crate::types::Ty::Parameter { owner, index } =
                    program.types.get(local.ty)
                {
                    program.types.parameter_drop_row(*owner, *index)
                } else {
                    None
                };
                summary
                    .effects
                    .include_bound(row, &contract.upper, &program.types);
            }
        } else {
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
            summary.unknown.insert(Unknown::DropGlue);
        }
    }
    let mut calls = Vec::with_capacity(scan.calls.len());
    for definition in scan.calls {
        if let Some(&role) = program.contracts.intrinsics.get(&definition) {
            super::intrinsic_effects(role, &mut summary);
            continue;
        }
        if crate::modular::usable(program, definition)
            && let Some(contract) = program.modular.functions.get(&definition)
        {
            summary.effects.extend(&contract.upper);
            if !contract.bounded {
                summary.bounded = summary.bounded.max(Boundedness::Unknown);
            }
            // Callers use the public upper bound, but the source cleanup gate
            // must still reject an invalid/recursive implementation behind it.
            if let Some(index) = indices[definition.0 as usize] {
                calls.push(EffectCall::function(index));
            }
            continue;
        }
        if let Some(index) = indices[definition.0 as usize] {
            calls.push(EffectCall::function(index));
        } else {
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
            summary.unknown.insert(Unknown::ExternalCall);
        }
    }
    (summary, calls)
}

/// `function` and `body` must belong to the unchanged validated program used to
/// construct `candidates`. Actual lowered MIR receives independent analysis.
pub fn validate_cleanup_body(
    program: &hir::Program,
    function: &hir::Function,
    body: &hir::Block,
    candidates: &CleanupCandidates,
) -> Result<(), CleanupError> {
    let scan = Scan::run(
        program,
        function,
        body,
        &candidates.properties,
        Mode::Cleanup,
    );
    finish_cleanup(scan, body.span, candidates)
}

fn finish_cleanup(
    scan: Scan,
    span: Span,
    candidates: &CleanupCandidates,
) -> Result<(), CleanupError> {
    if let Some(problem) = scan.problem {
        return Err(problem);
    }
    if scan.cyclic {
        return Err(problem(
            span,
            "defer requires bounded cleanup; loops are not yet proven bounded",
        ));
    }
    if scan.calls.iter().any(|&callee| !candidates.allows(callee)) {
        return Err(problem(
            span,
            "defer calls must have established bounded nosuspend, nocancel, nopanic and noalloc effects",
        ));
    }
    Ok(())
}

pub(crate) fn validate_defers(
    program: &mut hir::Program,
    diagnostics: &mut Vec<Diagnostic>,
    candidates: Option<CleanupCandidates>,
) {
    let has_defer = program.functions.iter().any(|function| {
        function
            .statements
            .iter()
            .any(|statement| matches!(statement.kind, S::Defer { .. }))
    });
    if !has_defer {
        return;
    }
    let candidates = match candidates.map_or_else(|| cleanup_candidates(program), Ok) {
        Ok(candidates) => candidates,
        Err(error) => {
            if let Some(function) = program.functions.first() {
                report(
                    diagnostics,
                    Diagnostic::error("E-DEFER-EFFECT", error.to_string(), function.body.span),
                );
            }
            return;
        }
    };
    for error in defer_errors(program, &candidates) {
        report(
            diagnostics,
            Diagnostic::error("E-DEFER-EFFECT", error.message, error.span),
        );
    }
}

pub(in crate::mir) fn defer_errors<'a>(
    program: &'a hir::Program,
    candidates: &'a CleanupCandidates,
) -> impl Iterator<Item = CleanupError> + 'a {
    program.functions.iter().flat_map(move |function| {
        function.statements.iter().filter_map(move |statement| {
            let S::Defer { body, .. } = &statement.kind else {
                return None;
            };
            validate_cleanup_body(program, function, body, candidates).err()
        })
    })
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Function(&'a BoundedDrops),
    Cleanup,
}
enum Work {
    Statement(hir::StmtId),
    Expression(hir::ExprId),
    Place(hir::ExprId),
}

struct Scan {
    calls: BTreeSet<hir::DefId>,
    indirect: FunctionEffects,
    cyclic: bool,
    problem: Option<CleanupError>,
}

struct Walker<'a> {
    program: &'a hir::Program,
    function: &'a hir::Function,
    mode: Mode<'a>,
    pending: Vec<Work>,
    seen_statements: Vec<bool>,
    seen_expressions: Vec<bool>,
    seen_places: Vec<bool>,
    facts: &'a Properties,
    scan: Scan,
}

impl Scan {
    fn run(
        program: &hir::Program,
        function: &hir::Function,
        body: &hir::Block,
        facts: &Properties,
        mode: Mode<'_>,
    ) -> Self {
        Walker::new(program, function, body, mode, facts).run()
    }
}

impl<'a> Walker<'a> {
    fn new(
        program: &'a hir::Program,
        function: &'a hir::Function,
        body: &hir::Block,
        mode: Mode<'a>,
        facts: &'a Properties,
    ) -> Self {
        let calls = match mode {
            Mode::Function(drops) => function
                .locals
                .iter()
                .filter_map(|local| drops.get(&local.ty))
                .flatten()
                .copied()
                .collect(),
            Mode::Cleanup => BTreeSet::new(),
        };
        Self {
            program,
            function,
            mode,
            facts,
            pending: body
                .statements
                .iter()
                .copied()
                .map(Work::Statement)
                .collect(),
            seen_statements: vec![false; function.statements.len()],
            seen_expressions: vec![false; function.expressions.len()],
            seen_places: vec![false; function.expressions.len()],
            scan: Scan {
                calls,
                indirect: FunctionEffects::empty(function.definition),
                cyclic: false,
                problem: None,
            },
        }
    }

    fn run(mut self) -> Scan {
        let mut remaining = 200_000usize;
        while let Some(work) = self.pending.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                self.scan.problem = Some(problem(
                    self.function.body.span,
                    "cleanup effect analysis exceeds its work limit",
                ));
                break;
            };
            remaining = next;
            let outcome = match work {
                Work::Statement(id) => self.statement(id),
                Work::Expression(id) => self.expression(id),
                Work::Place(id) => self.place(id),
            };
            if let Err(error) = outcome {
                self.scan.problem = Some(error);
                break;
            }
        }
        self.scan
    }

    fn block(&mut self, body: &hir::Block) {
        self.pending
            .extend(body.statements.iter().copied().map(Work::Statement));
    }
    fn expression_work(&mut self, id: hir::ExprId) {
        self.pending.push(Work::Expression(id));
    }

    fn statement(&mut self, id: hir::StmtId) -> Result<(), CleanupError> {
        let statement = &self.function.statements[id];
        if std::mem::replace(&mut self.seen_statements[id.0 as usize], true) {
            return Ok(());
        }
        match &statement.kind {
            S::Declare { local, initializer } => {
                self.check_drop_type(self.function.locals[local].ty, statement.span)?;
                if let Some(value) = initializer {
                    self.expression_work(*value);
                }
            }
            S::Expression(value) | S::Discard(value) => self.expression_work(*value),
            S::TryExit { value, .. } => self.expression_work(*value),
            S::Assign { target, value, .. } => {
                self.pending.push(Work::Place(*target));
                self.expression_work(*value);
            }
            S::Return(value) if matches!(self.mode, Mode::Function(_)) => {
                if let Some(value) = value {
                    self.expression_work(*value);
                }
            }
            S::Block(body) => self.block(body),
            S::If {
                condition,
                then_block,
                otherwise,
            } => {
                self.expression_work(*condition);
                self.block(then_block);
                if let Some(otherwise) = otherwise {
                    self.pending.push(Work::Statement(*otherwise));
                }
            }
            S::Defer { captures, body, .. } => {
                for (_, initializer) in captures {
                    self.expression_work(*initializer);
                }
                self.block(body);
            }
            S::While { .. } | S::For { .. } | S::ForIn { .. } => self.scan.cyclic = true,
            S::Assume(assumption) => self.expression_work(assumption.predicate),
            S::Empty => {}
            S::Break | S::Continue if matches!(self.mode, Mode::Function(_)) => {}
            _ => {
                return Err(problem(
                    statement.span,
                    "defer cannot return or transfer control outside its cleanup",
                ));
            }
        }
        Ok(())
    }

    fn expression(&mut self, id: hir::ExprId) -> Result<(), CleanupError> {
        if std::mem::replace(&mut self.seen_expressions[id.0 as usize], true) {
            return Ok(());
        }
        let expression = &self.function.expressions[id];
        // Moving a place hands its Drop obligation to the destination. The
        // source precheck still visits rvalue bases and accounts for local glue.
        if matches!(self.mode, Mode::Function(_))
            && let H::Unary {
                op: crate::syntax::ast::UnaryOp::Move,
                operand,
            } = expression.kind
        {
            self.pending.push(Work::Place(operand));
            return Ok(());
        }
        self.check_drop_type(expression.ty, expression.span)?;
        self.expression_effects(&expression.kind, expression.span)
    }

    fn expression_effects(&mut self, kind: &H, span: Span) -> Result<(), CleanupError> {
        match kind {
            H::Spawn { .. } => {
                return Err(problem(
                    span,
                    "task admission cannot execute in bounded cleanup",
                ));
            }
            H::Call {
                callee,
                arguments,
                type_arguments,
                ..
            } => {
                self.call(*callee, type_arguments, span)?;
                self.pending
                    .extend(arguments.iter().copied().map(Work::Expression));
            }
            H::Unary {
                op: crate::syntax::ast::UnaryOp::Borrow | crate::syntax::ast::UnaryOp::BorrowMut,
                operand,
            } => {
                self.pending.push(Work::Place(*operand));
            }
            H::Unary { operand, .. }
            | H::Group(operand)
            | H::TryScope { body: operand, .. }
            | H::CoerceArrayToSlice(operand)
            | H::CoercePointerConst(operand)
            | H::PackBits { value: operand, .. }
            | H::IntegerCast(operand) => self.expression_work(*operand),
            H::Binary { left, right, .. } => {
                self.expression_work(*left);
                self.expression_work(*right);
            }
            H::Index { base, index } => {
                self.pending.push(Work::Place(*base));
                self.expression_work(*index);
            }
            H::Field { base, .. } | H::VariantField { base, .. } | H::IsVariant { base, .. } => {
                self.pending.push(Work::Place(*base));
            }
            H::PackedField { storage, .. } => self.pending.push(Work::Place(*storage)),
            H::Array(values) => self
                .pending
                .extend(values.iter().copied().map(Work::Expression)),
            H::Repeat { value, .. } | H::RepeatConst { value, .. } | H::DynCoerce { value, .. } => {
                self.expression_work(*value)
            }
            H::Record { fields, .. } => self
                .pending
                .extend(fields.iter().map(|(_, value)| Work::Expression(*value))),
            H::Match { .. } | H::BlockValue { .. } => self.control_expression(kind),
            H::DynCall { .. } => {
                return Err(problem(
                    span,
                    "source cleanup requires an established dynamic dispatch witness",
                ));
            }
            H::Constant(_) | H::ConstTerm(_) | H::Local(_) | H::Definition(_) => {}
            H::Old(_) | H::Error => {
                return Err(problem(
                    span,
                    "defer contains an unverified expression effect",
                ));
            }
        }
        Ok(())
    }

    fn place(&mut self, id: hir::ExprId) -> Result<(), CleanupError> {
        if std::mem::replace(&mut self.seen_places[id.0 as usize], true) {
            return Ok(());
        }
        // Projecting/borrowing existing storage does not create an owned value.
        // Rvalue bases still materialize and must retain their Drop obligations.
        match &self.function.expressions[id].kind {
            H::Local(_) => {}
            H::Field { base, .. } | H::VariantField { base, .. } | H::Group(base) => {
                self.pending.push(Work::Place(*base))
            }
            H::Unary {
                op: crate::syntax::ast::UnaryOp::Dereference,
                operand,
            } => self.expression_work(*operand),
            H::Index { base, index } => {
                self.pending.push(Work::Place(*base));
                self.expression_work(*index);
            }
            _ => self.expression_work(id),
        }
        Ok(())
    }

    fn control_expression(&mut self, expression: &H) {
        match expression {
            H::Match { subject, arms, .. } => {
                self.expression_work(*subject);
                for arm in arms {
                    if let Some(guard) = arm.guard {
                        self.expression_work(guard);
                    }
                    self.expression_work(arm.value);
                }
            }
            H::BlockValue { body, value } => {
                self.block(body);
                if let Some(value) = value {
                    self.expression_work(*value);
                }
            }
            _ => unreachable!("structured expression"),
        }
    }

    fn call(
        &mut self,
        mut callee: hir::ExprId,
        arguments: &[crate::types::GenericArg],
        span: Span,
    ) -> Result<(), CleanupError> {
        while let H::Group(inner) = self.function.expressions[callee].kind {
            callee = inner;
        }
        let H::Definition(definition) = self.function.expressions[callee].kind else {
            return self.indirect_call(callee, span);
        };
        if self.program.definitions[definition].kind == hir::DefinitionKind::Contract {
            // Logical predicates are compiler proof terms, not runtime calls.
            // Their argument expressions are still visited by the caller.
            return Ok(());
        }
        if matches!(
            self.program.definitions[definition].kind,
            hir::DefinitionKind::Variant { .. }
        ) {
            return Ok(());
        }
        if let Some(contract) = self.program.modular.functions.get(&definition)
            && let Some(template) = contract.row
        {
            let row = self
                .program
                .types
                .effect_row_instance(template, definition, arguments)
                .ok_or_else(|| problem(span, "call effect row has no validated substitution"))?;
            let mut bound = FunctionEffects::empty(self.function.definition);
            bound
                .effects
                .include_bound(Some(row), &contract.upper, &self.program.types);
            if !contract.bounded {
                bound.bounded = Boundedness::Unknown;
            }
            if matches!(self.mode, Mode::Cleanup) && !bound.cleanup_safe() {
                return Err(problem(
                    span,
                    "defer requires a bounded cleanup-safe effect instance",
                ));
            }
            self.scan.indirect.include(&bound);
        } else {
            self.scan.calls.insert(definition);
        }
        Ok(())
    }

    fn indirect_call(&mut self, callee: hir::ExprId, span: Span) -> Result<(), CleanupError> {
        let ty = self
            .program
            .types
            .callable(self.function.expressions[callee].ty);
        let mut bound = FunctionEffects::empty(self.function.definition);
        if let Some(ty) = ty
            && let crate::types::Ty::Function { effects, .. } = self.program.types.get(ty)
        {
            bound
                .effects
                .include_bound(effects.row, &effects.upper, &self.program.types);
            if !effects.bounded {
                bound.bounded = Boundedness::Unknown;
            }
        } else {
            super::dispatch::open_effects(&mut bound);
        }
        if matches!(self.mode, Mode::Cleanup) && !bound.cleanup_safe() {
            return Err(problem(
                span,
                "defer requires a callable with a bounded cleanup-safe effect row",
            ));
        }
        self.scan.indirect.include(&bound);
        Ok(())
    }

    fn check_drop_type(&mut self, ty: TyId, span: Span) -> Result<(), CleanupError> {
        if !self.facts.get(ty).may_drop {
            return Ok(());
        }
        if let Mode::Function(bounded) = self.mode
            && let Some(destructors) = bounded.get(&ty)
        {
            self.scan.calls.extend(destructors.iter().copied());
            return Ok(());
        }
        Err(problem(
            span,
            "cleanup requires established bounded Drop effects for every temporary and local",
        ))
    }
}

fn problem(span: Span, message: &str) -> CleanupError {
    CleanupError {
        span,
        message: message.into(),
    }
}
