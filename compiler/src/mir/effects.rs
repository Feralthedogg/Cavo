//! Effects of current MIR, including explicit cancellation and cleanup edges.
//! Native preemption and runtime internals require independent qualification.

mod conflicts;
mod contracts;
mod dispatch;
pub(super) mod memo;
mod source;

pub(crate) use contracts::validate_contract_calls;
pub(super) use dispatch::Witnesses;

pub use source::{CleanupCandidates, CleanupError, cleanup_candidates, validate_cleanup_body};
pub(super) use source::{cleanup_candidates_validated, defer_errors};
pub(crate) use source::{drop_effect_row, prepare_drop_descriptors, validate_defers};

use super::drop::{self, Glue, GlueId, editor::EffectInputs};
use super::{Body, ExitKind, InvariantError, Operand, Program, Terminator};
use crate::{
    external::{AssumptionId, SummaryReport, SummaryStatus},
    graph, hir,
    source::Span,
    symbol::Interner,
    syntax::token::TokenKind,
    types::TyId,
};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Effect {
    MemoryWrite,
    MemoryFree,
    Poll,
    AsyncPreempt,
    Park,
    Cancel,
    Panic,
    Allocate,
    Ffi,
    Block,
    Thread,
}

impl Effect {
    const ALL: [Self; 11] = [
        Self::MemoryWrite,
        Self::MemoryFree,
        Self::Poll,
        Self::AsyncPreempt,
        Self::Park,
        Self::Cancel,
        Self::Panic,
        Self::Allocate,
        Self::Ffi,
        Self::Block,
        Self::Thread,
    ];
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::MemoryWrite => "write_memory",
            Self::MemoryFree => "free_memory",
            Self::Poll => "poll",
            Self::AsyncPreempt => "async_preempt",
            Self::Park => "park",
            Self::Cancel => "cancel",
            Self::Panic => "panic",
            Self::Allocate => "alloc",
            Self::Ffi => "ffi",
            Self::Block => "block",
            Self::Thread => "thread",
        }
    }

    pub(crate) fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|effect| effect.name() == name)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Unknown {
    ExternalCall,
    IndirectCall,
    DropGlue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Boundedness {
    Established,
    Unknown,
    MayDiverge,
}
mod values;
pub use values::Effects;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionEffects {
    pub definition: hir::DefId,
    pub effects: Effects,
    pub unknown: BTreeSet<Unknown>,
    pub assumptions: BTreeSet<AssumptionId>,
    pub bounded: Boundedness,
    /// Fatal traps do not become catchable panic effects.
    pub may_abort: bool,
}

impl FunctionEffects {
    fn empty(definition: hir::DefId) -> Self {
        Self {
            definition,
            effects: Effects::default(),
            unknown: BTreeSet::new(),
            assumptions: BTreeSet::new(),
            bounded: Boundedness::Established,
            may_abort: false,
        }
    }

    fn include(&mut self, other: &Self) {
        self.effects.include(&other.effects);
        self.include_qualification(other);
    }

    fn include_call(&mut self, other: &Self, call: EffectCall) {
        if let Some(row) = call.opaque_drop {
            self.effects.include_row(row, &other.effects);
            self.include_qualification(other);
        } else {
            self.include(other);
        }
    }

    fn include_qualification(&mut self, other: &Self) {
        self.unknown.extend(&other.unknown);
        self.assumptions.extend(&other.assumptions);
        self.bounded = self.bounded.max(other.bounded);
        self.may_abort |= other.may_abort;
    }

    pub fn cleanup_safe(&self) -> bool {
        self.unknown.is_empty()
            && cleanup_safe_bound(self.bounded == Boundedness::Established, &self.effects)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct EffectCall {
    target: usize,
    opaque_drop: Option<crate::types::EffectRowId>,
}

impl EffectCall {
    fn function(target: usize) -> Self {
        Self {
            target,
            opaque_drop: None,
        }
    }
}

#[derive(Debug)]
pub struct EffectViolation {
    pub definition: hir::DefId,
    pub span: Span,
    pub message: String,
    kind: ViolationKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ViolationKind {
    Declaration,
    Operation,
}

#[derive(Debug)]
pub struct Report {
    pub functions: Vec<FunctionEffects>,
    pub violations: Vec<EffectViolation>,
    indices: Vec<Option<usize>>,
    pub(crate) alias_conflicts:
        std::collections::BTreeMap<hir::DefId, crate::diagnostic::Diagnostic>,
    /// These later transformations must invalidate/recompute this report.
    pub not_analyzed: Vec<&'static str>,
}

impl Report {
    pub fn get(&self, definition: hir::DefId) -> Option<&FunctionEffects> {
        let index = self.indices.get(definition.0 as usize).copied().flatten()?;
        self.functions.get(index)
    }

    pub(crate) fn violations_without_alias_detail(&self) -> impl Iterator<Item = &EffectViolation> {
        // Keep the standalone analysis complete. The aggregate diagnostic
        // report already renders the detailed modular declaration finding.
        self.violations.iter().filter(|violation| {
            violation.kind != ViolationKind::Declaration
                || !self.alias_conflicts.contains_key(&violation.definition)
        })
    }
}

/// The caller must validate MIR first. Invalid graph references still return an
/// error here rather than indexing arbitrary input. The report is not a proof of
/// heap validity, alias permissions, machine-PC preemption, or external honesty.
pub fn analyze(
    mir: &Program,
    hir: &hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
) -> Result<Report, InvariantError> {
    analyze_inner(mir, hir, symbols, external, None, None)
}

/// The caller owns the canonical elaborated plan for this exact MIR snapshot.
/// An absent plan remains opaque; no user annotation can manufacture one.
pub(crate) fn analyze_with_cleanup(
    mir: &Program,
    hir: &hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    cleanup: &super::drop::Program,
) -> Result<Report, InvariantError> {
    analyze_inner(
        mir,
        hir,
        symbols,
        external,
        Some(Cleanup::Full(cleanup)),
        None,
    )
}

/// Effects need canonical glue and its invocations. The editor keeps those
/// inputs after the temporary flag CFG has served its validation purpose.
#[derive(Clone, Copy)]
pub(super) enum Cleanup<'a> {
    Full(&'a drop::Program),
    Editor(&'a EffectInputs),
}

impl<'a> Cleanup<'a> {
    fn glue(self) -> &'a [Glue] {
        match self {
            Self::Full(plan) => &plan.glue,
            Self::Editor(inputs) => &inputs.glue,
        }
    }

    fn value_glue(self, ty: TyId) -> Option<GlueId> {
        match self {
            Self::Full(plan) => plan.value_glue(ty),
            Self::Editor(inputs) => inputs.value_glue(ty),
        }
    }

    fn invocations(self, index: usize, definition: hir::DefId) -> Option<Vec<GlueId>> {
        match self {
            Self::Full(plan) => plan
                .functions
                .get(index)
                .filter(|body| body.definition == definition)
                .map(|body| body.invoked_glues().collect()),
            Self::Editor(inputs) => inputs.invocations(index, definition).map(<[_]>::to_vec),
        }
    }
}

pub(super) fn analyze_inner(
    mir: &Program,
    hir: &hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    cleanup: Option<Cleanup<'_>>,
    mut memo: Option<&mut memo::Memo<'_>>,
) -> Result<Report, InvariantError> {
    let targets = Targets {
        hir,
        cleanup,
        value_reads: memo.is_some().then(RefCell::default),
        declared: hir
            .modular
            .functions
            .iter()
            .filter(|(definition, _)| crate::modular::usable(hir, **definition))
            .map(|(&definition, contract)| (definition, contract))
            .collect(),
        intrinsics: &hir.contracts.intrinsics,
        bodies: body_indices(mir, hir)?,
        external: external_index(external, hir.definitions.len())?,
        foreign: hir
            .definitions
            .iter()
            .map(|definition| definition.foreign_abi.is_some())
            .collect(),
    };
    let direct = direct_effects(mir, &targets, memo.as_deref_mut())?;
    let summaries = if let Some(memo) = memo {
        memo.finish(direct)?
    } else {
        let (calls, mut summaries) = effect_graph(&direct);
        propagate(&calls, &mut summaries)?;
        summaries
    };
    let alias_conflicts = conflicts::collect(mir, &targets, &summaries)?;
    let mut violations = check_bounds(hir, symbols, &summaries, &alias_conflicts);
    violations.extend(check_cleanup_calls(mir, hir, &targets, &summaries));
    if let Some(cleanup) = cleanup {
        violations.extend(check_drop_bodies(cleanup.glue(), &targets, &summaries));
    }
    Ok(Report {
        functions: summaries,
        violations,
        indices: targets.bodies,
        alias_conflicts,
        not_analyzed: vec![
            "native machine-PC asynchronous preemption and runtime scheduler internals",
            "external boundedness and cancellation absent from legacy summary schemas 1/2",
            "heap/alias validity and unresolved generic or opaque Drop effects",
        ],
    })
}

fn effect_graph(direct: &[memo::Direct]) -> (Vec<Vec<EffectCall>>, Vec<FunctionEffects>) {
    let mut summaries: Vec<_> = direct.iter().map(|local| local.effects.clone()).collect();
    let calls = direct.iter().map(|local| local.calls.clone()).collect();
    mark_recursive_bodies(direct, &mut summaries);
    (calls, summaries)
}

fn direct_effects(
    mir: &Program,
    targets: &Targets<'_>,
    mut memo: Option<&mut memo::Memo<'_>>,
) -> Result<Vec<memo::Direct>, InvariantError> {
    let matching = match (memo.as_deref(), targets.cleanup) {
        (Some(memo), Some(Cleanup::Editor(inputs))) => memo.matching_drops(inputs),
        _ => None,
    };
    mir.functions
        .iter()
        .enumerate()
        .map(|(index, body)| {
            if let Some(memo) = memo.as_deref_mut()
                && let Some(old) = matching
                    .as_ref()
                    .and_then(|drops| memo.direct(index, drops))
            {
                return Ok(old);
            }
            let direct = scan_direct(body, targets)?;
            if let Some(memo) = memo.as_deref_mut() {
                let reads = targets
                    .value_reads
                    .as_ref()
                    .map_or_else(Vec::new, RefCell::take);
                memo.record_scan(reads);
            }
            Ok(direct)
        })
        .collect()
}

fn scan_direct(body: &Body, targets: &Targets<'_>) -> Result<memo::Direct, InvariantError> {
    let (mut effects, mut calls) = scan_body(body, targets, targets.cleanup.is_some())?;
    if let Some(cleanup) = targets.cleanup {
        scan_cleanup(body, cleanup, targets, &mut effects, &mut calls)?;
    }
    let mut recursion: BTreeSet<_> = calls.iter().map(|call| call.target).collect();
    recursion.extend(
        dispatch::recursion_targets(body, targets.hir)
            .into_iter()
            .filter_map(|id| targets.bodies.get(id.0 as usize).copied().flatten()),
    );
    Ok(memo::Direct {
        effects,
        calls: calls.into_iter().collect(),
        recursion: recursion.into_iter().collect(),
    })
}

fn body_indices(mir: &Program, hir: &hir::Program) -> Result<Vec<Option<usize>>, InvariantError> {
    let mut indices = vec![None; hir.definitions.len()];
    for (index, body) in mir.functions.iter().enumerate() {
        let entry = indices
            .get_mut(body.definition.0 as usize)
            .ok_or_else(|| error("effect analysis found an invalid function ID"))?;
        if entry.replace(index).is_some() {
            return Err(error("effect analysis found duplicate function bodies"));
        }
    }
    Ok(indices)
}

fn mark_recursive_bodies(direct: &[memo::Direct], summaries: &mut [FunctionEffects]) {
    // A bounded declaration is a call-site promise, never evidence that its own
    // recursive implementation terminates. Keep recursion independent of it.
    let edges: Vec<_> = direct.iter().map(|local| local.recursion.clone()).collect();
    for component in graph::components(&edges) {
        if component.len() > 1 || edges[component[0]].contains(&component[0]) {
            for node in component {
                summaries[node].bounded = Boundedness::MayDiverge;
            }
        }
    }
}

fn external_index(
    reports: &[SummaryReport],
    count: usize,
) -> Result<Vec<Option<&SummaryReport>>, InvariantError> {
    let mut index = vec![None; count];
    for report in reports {
        if report.status != SummaryStatus::Assumed {
            continue;
        }
        let slot = index
            .get_mut(report.function.0 as usize)
            .ok_or_else(|| error("effect assumption has an invalid function ID"))?;
        if slot.replace(report).is_some() {
            return Err(error("duplicate external effect assumptions"));
        }
    }
    Ok(index)
}

struct Targets<'a> {
    hir: &'a hir::Program,
    cleanup: Option<Cleanup<'a>>,
    value_reads: Option<RefCell<Vec<TyId>>>,
    declared: std::collections::BTreeMap<hir::DefId, &'a crate::modular::Contract>,
    intrinsics: &'a std::collections::BTreeMap<hir::DefId, crate::contracts::Intrinsic>,
    bodies: Vec<Option<usize>>,
    external: Vec<Option<&'a SummaryReport>>,
    foreign: Vec<bool>,
}

impl Targets<'_> {
    fn value_glue(&self, ty: TyId) -> Option<GlueId> {
        let cleanup = self.cleanup?;
        if let Some(reads) = &self.value_reads {
            // A missing value glue can change the result of an effect scan.
            reads.borrow_mut().push(ty);
        }
        cleanup.value_glue(ty)
    }
}

fn scan_body(
    body: &Body,
    targets: &Targets<'_>,
    has_cleanup: bool,
) -> Result<(FunctionEffects, BTreeSet<EffectCall>), InvariantError> {
    let (visits, cyclic) = visit_cfg(body)?;
    let mut summary = FunctionEffects::empty(body.definition);
    let mut dependencies = BTreeSet::new();
    let witnesses = dispatch::Witnesses::compute(body);
    for (block, visit) in body.blocks.iter().zip(visits) {
        if visit == Visit::Unseen {
            continue;
        }
        scan_statements(block, &mut summary);
        match &block.terminator {
            Terminator::Spawn { .. } => {
                summary.effects.extend([
                    Effect::Allocate,
                    Effect::AsyncPreempt,
                    Effect::Cancel,
                    Effect::Poll,
                ]);
            }
            Terminator::Poll { reason, .. } => {
                summary.effects.insert(Effect::Cancel);
                if !matches!(
                    reason,
                    super::PollReason::BeforeSpawn | super::PollReason::AfterSpawn
                ) {
                    summary.effects.insert(Effect::Poll);
                }
            }
            Terminator::TaskDrain { .. } => {
                summary.effects.insert(Effect::Park);
            }
            Terminator::Call { .. } | Terminator::DynCall { .. } => {
                scan_invocation(
                    body,
                    &block.terminator,
                    &witnesses,
                    targets,
                    &mut summary,
                    &mut dependencies,
                )?;
            }
            Terminator::Drop { .. } if !has_cleanup => {
                summary.unknown.insert(Unknown::DropGlue);
                summary.bounded = summary.bounded.max(Boundedness::Unknown);
            }
            Terminator::Checked { .. } | Terminator::Bounds { .. } | Terminator::Abort => {
                summary.may_abort = true;
            }
            _ => {}
        }
    }
    if cyclic {
        summary.bounded = Boundedness::MayDiverge;
    }
    record_direct_resumes(body, &mut summary);
    Ok((summary, dependencies))
}

fn scan_invocation(
    body: &Body,
    terminator: &Terminator,
    witnesses: &dispatch::Witnesses,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    match terminator {
        Terminator::Call {
            callee,
            type_arguments,
            ..
        } => {
            if matches!(callee, Operand::Function { .. }) {
                scan_instantiated_call(callee, type_arguments, targets, summary, dependencies)
            } else {
                dispatch::scan_indirect(callee, body, witnesses, targets, summary, dependencies)
            }
        }
        Terminator::DynCall {
            receiver,
            trait_method,
            ..
        } => scan_dynamic(
            receiver,
            *trait_method,
            Some(witnesses),
            targets.hir,
            targets,
            summary,
            dependencies,
        ),
        _ => Ok(()),
    }
}

fn scan_statements(block: &super::Block, summary: &mut FunctionEffects) {
    use super::{Projection, StatementKind};
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::RegistryStart(_) => {
                // Even an empty scope allocates a runtime group. Failure is
                // fatal because scope entry has no admission-error value.
                summary.effects.insert(Effect::Allocate);
                summary.may_abort = true;
            }
            StatementKind::Assign { destination, .. }
                if destination.projection.contains(&Projection::Deref) =>
            {
                summary.effects.insert(Effect::MemoryWrite);
            }
            _ => {}
        }
    }
}

fn scan_cleanup(
    core: &Body,
    cleanup: Cleanup<'_>,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    // Canonical drop elaboration emits bodies in MIR function order.
    let mut pending = targets
        .bodies
        .get(core.definition.0 as usize)
        .copied()
        .flatten()
        .and_then(|index| cleanup.invocations(index, core.definition))
        .ok_or_else(|| error("effect analysis has no matching cleanup body"))?;
    // The registry, not the observation handle, owns every pending result.
    // Include possible unobserved-result destructors in this scope's effects.
    for block in &core.blocks {
        if let Terminator::Spawn { child_result, .. } = block.terminator {
            let value = targets
                .value_glue(child_result)
                .ok_or_else(|| error("scope result has no verified drop glue"))?;
            pending.push(value);
        }
    }
    scan_glue_worklist(pending, cleanup.glue(), targets, summary, dependencies)
}

fn scan_glue_worklist(
    mut pending: Vec<super::drop::GlueId>,
    glues: &[Glue],
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    let mut seen = HashSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if seen.len() > 200_000 {
            return Err(error("cleanup effect graph exceeds its work budget"));
        }
        let glue = glues
            .get(id.0 as usize)
            .ok_or_else(|| error("invalid effect glue ID"))?;
        scan_cleanup_glue(glue, &mut pending, targets, summary, dependencies)?;
    }
    Ok(())
}

fn scan_cleanup_glue(
    glue: &Glue,
    pending: &mut Vec<super::drop::GlueId>,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    use super::drop::GlueKind as G;
    match &glue.kind {
        G::Trivial => {}
        G::Channel { element, .. } => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree]);
            pending.push(*element);
        }
        G::Mutex { element } => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree]);
            pending.push(*element);
        }
        G::MutexGuard => {
            summary.effects.insert(Effect::MemoryWrite);
        }
        G::Condvar => {
            summary.effects.insert(Effect::MemoryFree);
        }
        G::Shared { element } => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree]);
            pending.push(*element);
        }
        G::Weak => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree]);
        }
        G::Owned { element } | G::Vector { element } => {
            summary.effects.insert(Effect::MemoryFree);
            pending.push(*element);
        }
        G::ErasedOwned => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree, Effect::Ffi]);
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
        G::Record(fields) => pending.extend(fields.iter().map(|field| field.glue)),
        G::Enum(variants) => pending.extend(
            variants
                .iter()
                .flat_map(|variant| variant.fields.iter().copied()),
        ),
        G::Array { element, .. }
        | G::SymbolicArray { element, .. }
        | G::ArrayTail { element, .. } => pending.push(*element),
        G::User {
            destructor, fields, ..
        } => {
            scan_destructor(
                glue.ty,
                destructor.definition,
                targets,
                summary,
                dependencies,
            )?;
            pending.push(*fields);
        }
        G::Destructor { destructor, .. } => scan_destructor(
            glue.ty,
            destructor.definition,
            targets,
            summary,
            dependencies,
        )?,
        G::Parameter { owner, index } => {
            // A type parameter can run any valid user Drop, whose language
            // contract is bounded, nosuspend/nocancel/nopanic/noalloc. Concrete
            // specialization still checks its actual glue; opaque/manual and
            // runtime handle cleanup do not acquire this guarantee.
            let row = targets
                .hir
                .types
                .parameter_drop_row(*owner, *index)
                .ok_or_else(|| error("generic drop has no typed effect descriptor"))?;
            summary.effects.include_bound(
                Some(row),
                &BTreeSet::from([Effect::MemoryWrite, Effect::MemoryFree, Effect::Ffi]),
                &targets.hir.types,
            );
        }
        // The handle drop is a no-op; result cleanup runs in the scope drain.
        G::TaskHandle => {}
        G::Supervisor | G::Observation => {
            summary
                .effects
                .extend([Effect::MemoryWrite, Effect::MemoryFree, Effect::Ffi]);
        }
        G::Manual => {
            summary.unknown.insert(Unknown::DropGlue);
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
    }
    Ok(())
}

fn scan_destructor(
    ty: TyId,
    definition: hir::DefId,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    // Drop's fixed declaration bound is a caller promise, not a termination
    // proof of its implementation. Keep actual cleanup edges in the SCC graph
    // even when ordinary effect dispatch can use the published upper bound.
    let body = targets.bodies.get(definition.0 as usize).copied().flatten();
    if let Some(contract) = targets.declared.get(&definition)
        && contract.inherited_effects
        && let Some(row) = targets.hir.types.drop_type_row(ty)
    {
        summary.effects.include_row(row, &contract.upper);
        if !contract.bounded {
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
        dependencies.extend(body.map(|target| EffectCall {
            target,
            opaque_drop: Some(row),
        }));
        return Ok(());
    }
    dependencies.extend(body.map(EffectCall::function));
    scan_call(
        &Operand::Function {
            definition,
            ty: targets.hir.definitions[definition].ty,
        },
        targets,
        summary,
        dependencies,
    )
}

fn check_drop_bodies(
    glues: &[Glue],
    targets: &Targets<'_>,
    summaries: &[FunctionEffects],
) -> Vec<EffectViolation> {
    use super::drop::GlueKind;
    let mut seen = HashSet::new();
    let mut failures = Vec::new();
    for glue in glues {
        let definition = match &glue.kind {
            GlueKind::User { destructor, .. } | GlueKind::Destructor { destructor, .. } => {
                destructor.definition
            }
            _ => continue,
        };
        if !seen.insert(definition) {
            continue;
        }
        let summary = targets
            .bodies
            .get(definition.0 as usize)
            .copied()
            .flatten()
            .and_then(|index| summaries.get(index));
        let safe = if let Some(summary) = summary {
            summary.cleanup_safe()
        } else {
            targets.hir.modular.imported.contains_key(&definition)
                && targets
                    .hir
                    .modular
                    .functions
                    .get(&definition)
                    .is_some_and(|contract| {
                        contract.explicit && contract.row.is_none() && contract.cleanup_safe()
                    })
        };
        if !safe {
            failures.push(EffectViolation {
                definition,
                span: targets.hir.definitions[definition].span,
                message: "transformed destructor must retain bounded nosuspend, nocancel, nopanic and noalloc effects".into(),
                kind: ViolationKind::Operation,
            });
        }
    }
    failures
}

fn scan_call(
    callee: &Operand,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    scan_instantiated_call(callee, &[], targets, summary, dependencies)
}

fn scan_instantiated_call(
    callee: &Operand,
    arguments: &[crate::types::GenericArg],
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    let Operand::Function { definition, .. } = callee else {
        summary.unknown.insert(Unknown::IndirectCall);
        summary.bounded = summary.bounded.max(Boundedness::Unknown);
        return Ok(());
    };
    let index = definition.0 as usize;
    if let Some(&role) = targets.intrinsics.get(definition) {
        intrinsic_effects(role, summary);
        if crate::vector::drops_elements(role) {
            scan_vector_drop(*definition, arguments, targets, summary, dependencies)?;
        }
        return Ok(());
    }
    if let Some(contract) = targets.declared.get(definition) {
        let row = match contract.row {
            Some(row) => Some(
                targets
                    .hir
                    .types
                    .effect_row_instance(row, *definition, arguments)
                    .ok_or_else(|| {
                        error("call effect row has no validated generic substitution")
                    })?,
            ),
            None => None,
        };
        summary
            .effects
            .include_bound(row, &contract.upper, &targets.hir.types);
        if !contract.bounded {
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
        return Ok(());
    }
    let target = targets
        .bodies
        .get(index)
        .ok_or_else(|| error("effect call has an invalid definition ID"))?;
    if let Some(target) = target {
        dependencies.insert(EffectCall::function(*target));
    } else {
        if targets.foreign[index] {
            summary.effects.insert(Effect::Ffi);
        }
        if let Some(report) = targets.external[index] {
            summary.assumptions.insert(report.assumption);
            external_effects(report, summary);
            if crate::external::native::blocking_c_import(targets.hir, report) {
                summary.effects.extend([Effect::Park, Effect::Cancel]);
                summary.bounded = Boundedness::MayDiverge;
            }
            if !complete_external_effects(report) {
                summary.unknown.insert(Unknown::ExternalCall);
            }
            if report.effects.bounded != Some(true) {
                summary.bounded = summary.bounded.max(Boundedness::Unknown);
            }
        } else {
            summary.unknown.insert(Unknown::ExternalCall);
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
    }
    Ok(())
}

fn scan_vector_drop(
    definition: hir::DefId,
    arguments: &[crate::types::GenericArg],
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    let Some(element) = crate::vector::call_element(targets.hir, definition, arguments) else {
        summary.effects.insert(Effect::Ffi);
        return Ok(());
    };
    if let crate::types::Ty::Parameter { owner, index } = targets.hir.types.get(element) {
        let row = targets
            .hir
            .types
            .parameter_drop_row(*owner, *index)
            .ok_or_else(|| error("generic vector drop has no typed effect descriptor"))?;
        summary.effects.include_bound(
            Some(row),
            &BTreeSet::from([Effect::MemoryWrite, Effect::MemoryFree, Effect::Ffi]),
            &targets.hir.types,
        );
        return Ok(());
    }
    if let Some(cleanup) = targets.cleanup
        && let Some(glue) = targets.value_glue(element)
    {
        return scan_glue_worklist(vec![glue], cleanup.glue(), targets, summary, dependencies);
    }
    summary.effects.insert(Effect::Ffi);
    Ok(())
}

fn intrinsic_effects(role: crate::contracts::Intrinsic, summary: &mut FunctionEffects) {
    use crate::contracts::Intrinsic as I;
    if role.parks() {
        summary.effects.extend([Effect::Park, Effect::Cancel]);
    }
    if let Some(effects) = crate::vector::effects(role) {
        summary.effects.extend(effects);
        summary.may_abort |= crate::vector::drops_elements(role);
        return;
    }
    if crate::task_local::intrinsic(role) {
        match role {
            I::LocalKeyNew => {
                summary
                    .effects
                    .extend([Effect::MemoryWrite, Effect::Poll, Effect::Cancel]);
                summary.bounded = Boundedness::MayDiverge;
            }
            I::LocalSet => {
                summary.effects.extend([
                    Effect::Allocate,
                    Effect::MemoryWrite,
                    Effect::MemoryFree,
                    Effect::Ffi,
                ]);
            }
            I::LocalTake => {
                summary
                    .effects
                    .extend([Effect::MemoryWrite, Effect::MemoryFree]);
            }
            _ => {
                summary.effects.insert(Effect::Ffi);
            }
        }
        return;
    }
    if crate::supervised::intrinsic(role) {
        summary.effects.insert(Effect::MemoryWrite);
        if matches!(
            role,
            I::SupervisorNew
                | I::ExecutorNew
                | I::SupervisorSpawn
                | I::ExecutorSpawn
                | I::LocalSpawn
        ) {
            summary
                .effects
                .extend([Effect::Allocate, Effect::MemoryFree, Effect::Ffi]);
        }
        if matches!(role, I::SupervisorSpawn | I::ExecutorSpawn | I::LocalSpawn) {
            summary.effects.extend([Effect::Poll, Effect::Cancel]);
            summary.bounded = Boundedness::MayDiverge;
        }
        if matches!(
            role,
            I::ExecutorNew | I::SupervisorWait | I::ObservationJoin
        ) {
            summary.bounded = Boundedness::MayDiverge;
        }
        if role == I::ObservationJoin {
            summary.effects.extend([Effect::MemoryFree, Effect::Ffi]);
        }
        return;
    }
    if matches!(role, I::TimeNow | I::TimeSleep | I::RwPause) {
        if role != I::TimeNow {
            summary.bounded = Boundedness::MayDiverge;
        } else {
            // An external clock read is not a pure, stable fact. Preserve an
            // observable environment effect even though it writes no Cavo T.
            summary.effects.insert(Effect::Ffi);
        }
        return;
    }
    if role == I::SelectWait {
        summary
            .effects
            .extend([Effect::Allocate, Effect::MemoryWrite, Effect::MemoryFree]);
        summary.bounded = Boundedness::MayDiverge;
        return;
    }
    if crate::channel::intrinsic(role) {
        summary.effects.insert(Effect::MemoryWrite);
        match role {
            I::ChannelNew => {
                summary.effects.insert(Effect::Allocate);
            }
            I::ChannelSend => {
                summary
                    .effects
                    .extend([Effect::Allocate, Effect::MemoryFree, Effect::Ffi]);
                summary.bounded = Boundedness::MayDiverge;
            }
            I::ChannelRecv => {
                summary.effects.insert(Effect::MemoryFree);
                summary.bounded = Boundedness::MayDiverge;
            }
            I::ChannelClone => {
                summary
                    .effects
                    .extend([Effect::MemoryWrite, Effect::Poll, Effect::Cancel]);
                summary.bounded = Boundedness::MayDiverge;
            }
            _ => {
                summary.effects.insert(Effect::MemoryWrite);
            }
        }
        return;
    }
    if crate::locks::intrinsic(role) {
        match role {
            I::MutexNew | I::CondvarNew => {
                summary.effects.insert(Effect::Allocate);
            }
            I::MutexLock | I::CondvarWait => {
                summary.bounded = Boundedness::MayDiverge;
            }
            I::MutexLockUntil => {
                summary.effects.extend([Effect::MemoryWrite, Effect::Ffi]);
                summary.bounded = Boundedness::MayDiverge;
            }
            I::CondvarNotifyOne | I::CondvarNotifyAll => {
                summary.effects.insert(Effect::MemoryWrite);
            }
            _ => {}
        }
        return;
    }
    if crate::shared::intrinsic(role) {
        match role {
            I::SharedNew => {
                summary.effects.insert(Effect::Allocate);
            }
            I::SharedGet | I::SharedPtrEq => {}
            _ => {
                summary
                    .effects
                    .extend([Effect::MemoryWrite, Effect::Poll, Effect::Cancel]);
                summary.bounded = Boundedness::MayDiverge;
            }
        }
        return;
    }
    if crate::cell::intrinsic(role) {
        if !matches!(role, I::CellNew | I::CellIntoInner) {
            summary.effects.insert(Effect::MemoryWrite);
        }
        return;
    }
    if crate::sys_io::intrinsic(role) {
        crate::sys_io::effects(role, summary);
        return;
    }
    if crate::atomic::intrinsic(role) {
        if role != I::AtomicNew {
            summary.effects.insert(Effect::MemoryWrite);
        }
        return;
    }
    match role {
        I::Simd(operation) => summary.may_abort |= operation.checked(),
        I::Scalar(crate::std_scalar::ScalarOp::ParseFloat) => {
            summary.effects.extend([Effect::Ffi, Effect::MemoryWrite]);
        }
        I::Scalar(crate::std_scalar::ScalarOp::Float(operation)) if operation.may_use_libm() => {
            summary.effects.insert(Effect::Ffi);
        }
        I::Panic | I::Assert => {
            summary.effects.insert(Effect::Panic);
        }
        I::OwnedNew => {
            summary.effects.insert(Effect::Allocate);
        }
        I::OwnedTake => {
            summary.effects.insert(Effect::MemoryFree);
        }
        I::Allocate => {
            summary.effects.insert(Effect::Allocate);
            summary.may_abort = true;
        }
        I::StrFromUtf8 => {
            summary.effects.extend([Effect::Poll, Effect::Cancel]);
        }
        I::StringAsStr => {}
        I::TaskJoin => {}
        I::IoWrite | I::IoWriteInteger | I::IoWriteBytes | I::IoWriteFormat | I::IoWriteStyled => {
            summary.effects.insert(Effect::MemoryWrite);
            summary.may_abort = true;
        }
        I::TaskCancel => {
            summary.effects.insert(Effect::MemoryWrite);
        }
        I::Deallocate => {
            summary.effects.insert(Effect::MemoryFree);
            summary.may_abort = true;
        }
        I::Take
        | I::FormatInteger
        | I::FormatPrepare
        | I::Initialize
        | I::Replace
        | I::Exchange
        | I::MemReplace
        | I::MemSwap
        | I::SliceSwap
        | I::WriteUnaligned => {
            summary.effects.insert(Effect::MemoryWrite);
            summary.may_abort = true;
        }
        I::Read | I::ReadUnaligned => {
            summary.may_abort = true;
        }
        _ => {}
    }
}

fn scan_dynamic(
    receiver: &Operand,
    method: hir::DefId,
    witnesses: Option<&dispatch::Witnesses>,
    hir: &hir::Program,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    if targets.declared.contains_key(&method) {
        let callee = Operand::Function {
            definition: method,
            ty: hir.definitions[method].ty,
        };
        return scan_call(&callee, targets, summary, dependencies);
    }
    let Some(implementations) =
        witnesses.and_then(|witnesses| witnesses.targets(receiver, method, hir))
    else {
        dispatch::open_effects(summary);
        return Ok(());
    };
    for definition in implementations {
        let operand = Operand::Function {
            definition,
            ty: hir.definitions[definition].ty,
        };
        scan_call(&operand, targets, summary, dependencies)?;
    }
    Ok(())
}

fn external_effects(report: &SummaryReport, summary: &mut FunctionEffects) {
    // False explicitly permits an effect. True is only an assumed absence;
    // missing cancellation/boundedness facts keep this call cleanup-ineligible.
    for (absence, effect) in [
        (report.effects.no_unwind, Effect::Panic),
        (report.effects.no_suspend, Effect::Park),
        (report.effects.no_block, Effect::Block),
        (report.effects.no_allocate, Effect::Allocate),
    ] {
        if absence == Some(false) {
            summary.effects.insert(effect);
        }
    }
    if report.effects.no_cancel != Some(true) {
        summary.effects.insert(Effect::Cancel);
    }
}

fn complete_external_effects(report: &SummaryReport) -> bool {
    report.schema >= 3
        && [
            report.effects.no_unwind,
            report.effects.no_suspend,
            report.effects.no_block,
            report.effects.no_allocate,
            report.effects.no_cancel,
            report.effects.bounded,
        ]
        .iter()
        .all(Option::is_some)
}

fn propagate(
    edges: &[Vec<EffectCall>],
    summaries: &mut [FunctionEffects],
) -> Result<(), InvariantError> {
    propagate_cached(edges, summaries, None)
}

fn propagate_cached(
    edges: &[Vec<EffectCall>],
    summaries: &mut [FunctionEffects],
    cached: Option<(&[FunctionEffects], &[bool])>,
) -> Result<(), InvariantError> {
    let mut retained_assumptions = 0usize;
    let targets: Vec<Vec<_>> = edges
        .iter()
        .map(|calls| calls.iter().map(|call| call.target).collect())
        .collect();
    for component in graph::components(&targets) {
        let mut combined = cached
            .filter(|(_, dirty)| component.iter().all(|&id| !dirty[id]))
            .map_or_else(
                || combine_component(&component, edges, summaries),
                |(previous, _)| previous[component[0]].clone(),
            );
        retained_assumptions = retained_assumptions
            .checked_add(combined.assumptions.len().saturating_mul(component.len()))
            .ok_or_else(|| error("effect assumption closure exceeds its resource limit"))?;
        if retained_assumptions > 200_000 {
            return Err(error(
                "effect assumption closure exceeds its resource limit",
            ));
        }
        // Union effects are identical throughout an SCC. This computes its
        // least fixed point once after dependency components, without rescans.
        for node in component {
            combined.definition = summaries[node].definition;
            summaries[node] = combined.clone();
        }
    }
    Ok(())
}

fn combine_component(
    component: &[usize],
    edges: &[Vec<EffectCall>],
    summaries: &[FunctionEffects],
) -> FunctionEffects {
    let mut result = FunctionEffects::empty(summaries[component[0]].definition);
    let members: HashSet<_> = component.iter().copied().collect();
    for &node in component {
        result.include(&summaries[node]);
        for &call in &edges[node] {
            if !members.contains(&call.target) {
                result.include_call(&summaries[call.target], call);
            }
        }
    }
    if component.len() > 1
        || edges[component[0]]
            .iter()
            .any(|call| call.target == component[0])
    {
        result.bounded = Boundedness::MayDiverge;
    }
    result
}
fn validate_cfg(body: &Body) -> Result<(), InvariantError> {
    let blocks = body.blocks.len();
    if blocks > 200_000 {
        return Err(error("effect CFG exceeds its resource limit"));
    }
    for block in &body.blocks {
        if block
            .terminator
            .successors()
            .any(|target| target.0 as usize >= blocks)
        {
            return Err(error("effect CFG has an invalid successor"));
        }
    }
    if body.entry.0 as usize >= blocks {
        return Err(error("effect CFG has an invalid entry"));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Visit {
    Unseen,
    Active,
    Complete,
}

fn visit_cfg(body: &Body) -> Result<(Vec<Visit>, bool), InvariantError> {
    validate_cfg(body)?;
    let mut visits = vec![Visit::Unseen; body.blocks.len()];
    visits[body.entry.0 as usize] = Visit::Active;
    let mut pending = vec![(body.entry, body.block(body.entry).terminator.successors())];
    let mut cyclic = false;
    while let Some((block, targets)) = pending.last_mut() {
        let Some(target) = targets.next() else {
            visits[block.0 as usize] = Visit::Complete;
            pending.pop();
            continue;
        };
        let visit = &mut visits[target.0 as usize];
        match *visit {
            Visit::Unseen => {
                *visit = Visit::Active;
                pending.push((target, body.block(target).terminator.successors()));
            }
            Visit::Active => cyclic = true,
            Visit::Complete => {}
        }
    }
    Ok((visits, cyclic))
}

fn record_direct_resumes(body: &Body, summary: &mut FunctionEffects) {
    let mut seen = vec![false; body.blocks.len()];
    let mut pending = vec![body.entry];
    while let Some(block) = pending.pop() {
        if std::mem::replace(&mut seen[block.0 as usize], true) {
            continue;
        }
        // Call effects are accounted for by the callee. Spawn admission
        // returns its failure on the normal edge, and child panic is joined.
        let exit = &body.block(block).terminator;
        match *exit {
            Terminator::Call { normal, .. }
            | Terminator::DynCall { normal, .. }
            | Terminator::Spawn { normal, .. } => pending.push(normal),
            Terminator::Resume(ExitKind::Panic) => {
                summary.effects.insert(Effect::Panic);
            }
            Terminator::Resume(ExitKind::Cancel) => {
                summary.effects.insert(Effect::Cancel);
            }
            _ => pending.extend(exit.successors()),
        }
    }
}

fn check_bounds(
    hir: &hir::Program,
    symbols: &Interner,
    summaries: &[FunctionEffects],
    alias_conflicts: &std::collections::BTreeMap<hir::DefId, crate::diagnostic::Diagnostic>,
) -> Vec<EffectViolation> {
    let mut violations = Vec::new();
    for summary in summaries {
        let definition = &hir.definitions[summary.definition];
        if let Some(contract) = hir.modular.functions.get(&summary.definition) {
            let detail = alias_conflicts.get(&summary.definition);
            if detail.is_some()
                || !summary.effects.is_subset(&contract.upper)
                || contract.bounded && summary.bounded != Boundedness::Established
                || !summary.unknown.is_empty() && contract.upper != all_effects()
            {
                violations.push(EffectViolation {
                    definition: summary.definition,
                    span: detail.map_or(definition.span, |diagnostic| diagnostic.primary),
                    message: "implementation effects do not refine the declaration contract".into(),
                    kind: ViolationKind::Declaration,
                });
            }
            continue;
        }
        violations.extend(check_callable_signature(hir, summary));
        for attribute in &definition.attributes {
            let name = symbols.get(attribute.name);
            let forbidden = match attribute_bound(name, attribute, symbols) {
                Ok(Some(forbidden)) => forbidden,
                Ok(None) => continue,
                Err(message) => {
                    violations.push(violation(summary.definition, definition.span, message));
                    continue;
                }
            };
            let exceeds = !summary.effects.is_disjoint(&forbidden);
            if exceeds || (!summary.unknown.is_empty() && !forbidden.is_empty()) {
                violations.push(violation(
                    summary.definition,
                    definition.span,
                    format!(
                        "cannot establish @{name}: body effects exceed its bound or remain unknown"
                    ),
                ));
            }
        }
    }
    violations
}

fn check_callable_signature(
    hir: &hir::Program,
    summary: &FunctionEffects,
) -> Option<EffectViolation> {
    let definition = &hir.definitions[summary.definition];
    let ty = hir.types.callable(definition.ty)?;
    let crate::types::Ty::Function { effects, .. } = hir.types.get(ty) else {
        return None;
    };
    let exceeds = !summary.effects.is_subset(&effects.upper)
        || effects.bounded && summary.bounded != Boundedness::Established
        || !summary.unknown.is_empty() && effects.upper != all_effects();
    exceeds.then(|| {
        violation(
            summary.definition,
            definition.span,
            "generated callable implementation exceeds its typed effect or termination bound"
                .into(),
        )
    })
}

fn check_cleanup_calls(
    mir: &Program,
    hir: &hir::Program,
    targets: &Targets<'_>,
    summaries: &[FunctionEffects],
) -> Vec<EffectViolation> {
    let mut violations = Vec::new();
    for body in &mir.functions {
        let witnesses = body
            .blocks
            .iter()
            .any(|block| matches!(block.terminator, Terminator::DynCall { .. }))
            .then(|| dispatch::Witnesses::compute(body));
        for block in &body.blocks {
            if block.cleanup.is_none() {
                continue;
            }
            let methods = match &block.terminator {
                Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    ..
                } => Some(BTreeSet::from([*definition])),
                Terminator::Call { callee, .. } => {
                    let mut bound = FunctionEffects::empty(body.definition);
                    dispatch::callable_effects(callee, body, hir, &mut bound);
                    if bound.cleanup_safe() {
                        continue;
                    }
                    None
                }
                Terminator::DynCall {
                    receiver,
                    trait_method,
                    ..
                } => witnesses
                    .as_ref()
                    .and_then(|witnesses| witnesses.targets(receiver, *trait_method, hir)),
                _ => continue,
            };
            let established = methods.is_some_and(|methods| {
                methods
                    .into_iter()
                    .all(|definition| cleanup_target(definition, targets, summaries))
            });
            // Redirecting failures to Abort enforces fatal cleanup failure, but
            // does not prove boundedness or the absence of forbidden effects.
            if !established {
                violations.push(violation(
                    body.definition,
                    block.span,
                    "cleanup call lacks established bounded nosuspend, nocancel, nopanic and noalloc effects".into(),
                ));
            }
        }
    }
    violations
}

fn cleanup_target(
    definition: hir::DefId,
    targets: &Targets<'_>,
    summaries: &[FunctionEffects],
) -> bool {
    if let Some(&role) = targets.intrinsics.get(&definition) {
        return intrinsic_cleanup_safe(definition, role);
    }
    if let Some(contract) = targets.declared.get(&definition) {
        return contract.cleanup_safe();
    }
    targets
        .bodies
        .get(definition.0 as usize)
        .copied()
        .flatten()
        .is_some_and(|index| summaries[index].cleanup_safe())
}

fn intrinsic_cleanup_safe(definition: hir::DefId, role: crate::contracts::Intrinsic) -> bool {
    // A validated compiler role owns its effect summary. A declaration alone
    // cannot make a parking, allocating or unbounded intrinsic cleanup-safe.
    let mut effects = FunctionEffects::empty(definition);
    intrinsic_effects(role, &mut effects);
    effects.cleanup_safe()
}

fn attribute_bound(
    name: &str,
    attribute: &hir::Attribute,
    symbols: &Interner,
) -> Result<Option<BTreeSet<Effect>>, String> {
    let one = match name {
        "nosuspend" => Some(Effect::Park),
        "nocancel" => Some(Effect::Cancel),
        "nopanic" => Some(Effect::Panic),
        "noalloc" => Some(Effect::Allocate),
        _ => None,
    };
    if let Some(effect) = one {
        return Ok(Some(BTreeSet::from([effect])));
    }
    if name != "effects" {
        return Ok(None);
    }
    let mut permitted = BTreeSet::new();
    for token in &attribute.arguments {
        match token.kind {
            TokenKind::Ident(symbol) => {
                let name = symbols.get(symbol);
                permitted
                    .insert(Effect::named(name).ok_or_else(|| format!("unknown effect `{name}`"))?);
            }
            TokenKind::Comma | TokenKind::Pipe => {}
            _ => return Err("effect bounds contain only effect names and separators".into()),
        }
    }
    Ok(Some(
        all_effects().difference(&permitted).copied().collect(),
    ))
}

pub(crate) fn all_effects() -> BTreeSet<Effect> {
    Effect::ALL.into_iter().collect()
}

pub(crate) fn cleanup_safe_bound(bounded: bool, upper: &BTreeSet<Effect>) -> bool {
    use Effect::*;
    bounded
        && [
            Poll,
            AsyncPreempt,
            Park,
            Cancel,
            Panic,
            Allocate,
            Block,
            Thread,
        ]
        .iter()
        .all(|effect| !upper.contains(effect))
}

fn violation(definition: hir::DefId, span: Span, message: String) -> EffectViolation {
    EffectViolation {
        definition,
        span,
        message,
        kind: ViolationKind::Operation,
    }
}
fn error(message: &str) -> InvariantError {
    InvariantError::new(message.into())
}
