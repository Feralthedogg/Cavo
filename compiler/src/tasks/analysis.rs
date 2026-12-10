use super::*;
use crate::{
    diagnostic::Diagnostic,
    hir::properties::Structural,
    mir::{
        self, Terminator,
        effects::{Effect, FunctionEffects},
    },
    symbol::Interner,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write,
};

pub(crate) mod editor;

pub(crate) type FramePermissions = BTreeSet<(hir::DefId, mir::LocalId, transfer::Property)>;

#[derive(Debug, Default)]
pub struct Report {
    pub assumptions: BTreeSet<hir::DefId>,
    pub protocols: Vec<(hir::DefId, mir::tasks::ScopeProtocol)>,
    pub diagnostics: Vec<Diagnostic>,
    pub deferred: Vec<(hir::DefId, TyId)>,
}

pub(crate) struct AnalysisError {
    pub message: String,
    pub span: Option<Span>,
}

pub(crate) fn analyze(
    contracts: crate::contracts::BoundReport<'_>,
    symbols: &Interner,
    effects: &[FunctionEffects],
) -> Result<(Report, crate::contracts::Report), AnalysisError> {
    let (mir, hir, contracts) = contracts
        .into_task_input()
        .map_err(|message| AnalysisError {
            message,
            span: None,
        })?;
    let mut report = Report::default();
    if hir.tasks.scopes.is_empty() {
        return Ok((report, contracts));
    }
    let properties = Structural::compute(hir);
    let context = Frames::new(
        hir,
        &properties,
        symbols,
        effects,
        &contracts.frame_permissions,
    );
    for body in &mir.functions {
        context
            .check(body, &context.input(body), &mut report)
            .map_err(|message| AnalysisError {
                message,
                span: Some(hir.definitions[body.definition].span),
            })?;
    }
    Ok((report, contracts))
}

/// A hidden body must also establish its own frame obligations without relying
/// on the exporting package having happened to contain a `spawn` expression.
pub(crate) struct FrameEvidence {
    pub established: BTreeSet<hir::DefId>,
    pub assumptions: BTreeSet<hir::DefId>,
    pub problems: BTreeMap<hir::DefId, Diagnostic>,
}

pub(crate) fn independent_frames(
    mir: &mir::Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    effects: &[FunctionEffects],
    contracts: &crate::contracts::Report,
) -> Result<FrameEvidence, String> {
    contracts.validate_for(mir, hir)?;
    collect_independent_frames(mir, hir, symbols, effects, &contracts.frame_permissions)
}

pub(crate) fn collect_independent_frames(
    mir: &mir::Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    effects: &[FunctionEffects],
    permissions: &FramePermissions,
) -> Result<FrameEvidence, String> {
    let properties = Structural::compute(hir);
    let context = Frames::new(hir, &properties, symbols, effects, permissions);
    let mut established = BTreeSet::new();
    let mut assumptions = BTreeSet::new();
    let mut problems = BTreeMap::new();
    for body in &mir.functions {
        let mut report = Report::default();
        context.frame(body, &context.input(body), &mut report)?;
        if report.diagnostics.is_empty() && report.deferred.is_empty() {
            established.insert(body.definition);
            assumptions.extend(report.assumptions);
        } else if let Some(problem) = first_frame_problem(report.diagnostics) {
            problems.insert(body.definition, problem);
        }
    }
    Ok(FrameEvidence {
        established,
        assumptions,
        problems,
    })
}

fn first_frame_problem(diagnostics: Vec<Diagnostic>) -> Option<Diagnostic> {
    let mut diagnostics = diagnostics.into_iter();
    let mut first = diagnostics.next()?;
    let primary = first.primary;
    for problem in diagnostics.filter(|problem| problem.primary == primary) {
        if problem.message != first.message && !first.notes.contains(&problem.message) {
            first.notes.push(problem.message);
        }
        for help in problem.helps {
            if !first.helps.contains(&help) {
                first.helps.push(help);
            }
        }
    }
    Some(first)
}

fn protocols(body: &mir::Body, report: &mut Report) -> Result<(), String> {
    let mut seen = HashSet::new();
    for block in &body.blocks {
        if let Terminator::TaskDrain { scope, exit, .. } = block.terminator
            && seen.insert((scope, exit))
        {
            let protocol = mir::tasks::lower_scope(body, scope, exit).map_err(|e| e.to_string())?;
            report.protocols.push((body.definition, protocol));
        }
    }
    Ok(())
}

struct Frames<'a> {
    hir: &'a hir::Program,
    properties: &'a Structural,
    symbols: &'a Interner,
    effects: BTreeMap<hir::DefId, &'a FunctionEffects>,
    permissions: &'a FramePermissions,
}

#[derive(PartialEq, Eq)]
struct FrameInput {
    protected: bool,
    parks: Vec<bool>,
    permissions: Vec<(mir::LocalId, transfer::Property)>,
}

impl<'a> Frames<'a> {
    fn new(
        hir: &'a hir::Program,
        properties: &'a Structural,
        symbols: &'a Interner,
        effects: &'a [FunctionEffects],
        permissions: &'a FramePermissions,
    ) -> Self {
        let effects = effects
            .iter()
            .map(|effect| (effect.definition, effect))
            .collect();
        Self {
            hir,
            properties,
            symbols,
            effects,
            permissions,
        }
    }

    fn input(&self, body: &mir::Body) -> FrameInput {
        let permissions = self
            .permissions
            .range(
                (body.definition, mir::LocalId(0), transfer::Property::Send)
                    ..=(
                        body.definition,
                        mir::LocalId(u32::MAX),
                        transfer::Property::SuspendSafe,
                    ),
            )
            .map(|&(_, local, property)| (local, property))
            .collect();
        let parks = body
            .blocks
            .iter()
            .map(|block| is_park(&block.terminator, self.hir, &self.effects))
            .collect();
        FrameInput {
            protected: self.protected(body.definition),
            parks,
            permissions,
        }
    }

    fn protected(&self, definition: hir::DefId) -> bool {
        let no_preempt = self.hir.definitions[definition]
            .attributes
            .iter()
            .any(|a| self.symbols.get(a.name) == "nopreempt");
        let summary = self.effects.get(&definition);
        let thread_bound = self
            .hir
            .modular
            .functions
            .get(&definition)
            .is_some_and(|contract| contract.affinity);
        thread_bound
            || no_preempt
                && summary.is_some_and(|summary| {
                    summary.unknown.is_empty()
                        && !summary.effects.iter().any(|effect| {
                            matches!(effect, Effect::Poll | Effect::AsyncPreempt | Effect::Park)
                        })
                })
    }

    fn check(
        &self,
        body: &mir::Body,
        input: &FrameInput,
        report: &mut Report,
    ) -> Result<(), String> {
        protocols(body, report)?;
        self.frame(body, input, report)
    }

    fn frame(
        &self,
        body: &mir::Body,
        input: &FrameInput,
        report: &mut Report,
    ) -> Result<(), String> {
        spawn_transfer_evidence(body, self.hir, self.properties, report)?;
        let required = frame_requirements(body, self.hir, self.properties, input)?;
        for (local, property) in required {
            let id = mir::LocalId(local as u32);
            if input.permissions.binary_search(&(id, property)).is_ok() {
                continue;
            }
            let binding = body.local(id);
            match transfer::establish(self.hir, self.properties, binding.ty, property) {
                Ok(trust) => report.assumptions.extend(trust),
                Err(reason) if reason.kind == transfer::FailureKind::MissingBound => {
                    report.deferred.push((body.definition, binding.ty))
                }
                Err(reason) => report.diagnostics.push(frame_problem(
                    binding,
                    property,
                    reason,
                    self.hir,
                    self.symbols,
                )),
            }
        }
        Ok(())
    }
}

fn spawn_transfer_evidence(
    body: &mir::Body,
    hir: &hir::Program,
    properties: &Structural,
    report: &mut Report,
) -> Result<(), String> {
    for block in &body.blocks {
        let mir::Terminator::Spawn {
            callee,
            parameter_types,
            child_result,
            ..
        } = &block.terminator
        else {
            continue;
        };
        let ty = spawn_callable_type(callee, body, hir, properties)?;
        let mode = super::TransferMode::for_spawn(hir, body.definition, ty);
        for &ty in parameter_types.iter().chain([child_result]) {
            for &property in mode.requirements() {
                match transfer::establish(hir, properties, ty, property) {
                    Ok(trust) => report.assumptions.extend(trust),
                    Err(reason) if reason.kind == transfer::FailureKind::MissingBound => {
                        report.deferred.push((body.definition, ty))
                    }
                    Err(reason) => return Err(format!("task transfer invariant failed: {reason}")),
                }
            }
        }
    }
    Ok(())
}

fn spawn_callable_type(
    callee: &mir::Operand,
    body: &mir::Body,
    hir: &hir::Program,
    properties: &Structural,
) -> Result<TyId, String> {
    use mir::Projection::*;
    let place = match callee {
        mir::Operand::Function { ty, .. } => return Ok(*ty),
        mir::Operand::Copy(place) | mir::Operand::Move(place) => place,
        _ => return Err("task callable has no transfer class".into()),
    };
    let local = body.local(place.local);
    let mut ty = local.ty;
    let mut variant = None;
    for (i, projection) in place.projection.iter().enumerate() {
        ty = match projection {
            Deref if i == 0 && local.kind == mir::LocalKind::Address => ty,
            Deref => match hir.types.get(ty) {
                crate::types::Ty::Reference { inner, .. } => *inner,
                _ => return Err("task callable has invalid dereference".into()),
            },
            Downcast(v) => {
                variant = Some(*v);
                ty
            }
            Field(index) => variant
                .take()
                .map_or_else(
                    || properties.fields(ty),
                    |v| properties.variant_fields(ty, v),
                )
                .and_then(|f| f.get(*index as usize))
                .copied()
                .ok_or("task callable has invalid field")?,
            Index(_) => match hir.types.get(ty) {
                crate::types::Ty::Array { inner, .. }
                | crate::types::Ty::SymbolicArray { inner, .. }
                | crate::types::Ty::Slice(inner) => *inner,
                _ => return Err("task callable has invalid index".into()),
            },
        };
    }
    Ok(ty)
}

fn frame_problem(
    binding: &mir::Local,
    property: transfer::Property,
    reason: transfer::Failure,
    hir: &hir::Program,
    symbols: &Interner,
) -> Diagnostic {
    let mut diagnostic = Diagnostic::error(
        "E-TASK-LIVE",
        format!("live value does not satisfy {property:?}: {reason}"),
        binding.span,
    );
    if let Some((definition, property)) = reason.missing_supertrait {
        let name = symbols.get(hir.definitions[definition].name);
        diagnostic.helps.push(format!(
            "add `{}` to the supertraits of `{name}` if every implementation satisfies this bound",
            property.name(),
        ));
    }
    diagnostic
}

fn frame_requirements(
    body: &mir::Body,
    hir: &hir::Program,
    properties: &Structural,
    input: &FrameInput,
) -> Result<BTreeSet<(usize, transfer::Property)>, String> {
    let mut candidates = frame_candidates(
        body,
        hir,
        properties,
        input.parks.contains(&true),
        input.protected,
    );
    let tracked = || {
        candidates
            .iter()
            .enumerate()
            .filter_map(|(index, needs)| needs.any().then_some(index))
    };
    if tracked().next().is_none() {
        return Ok(BTreeSet::new());
    }
    let live = mir::borrow::live::Liveness::compute(body, properties)
        .ok_or("task liveness budget exceeded")?;
    let available = super::availability::Availability::compute(body, tracked())?;
    let mut available = available.replay();
    let mut required = BTreeSet::new();
    for (index, block) in body.blocks.iter().enumerate() {
        if !available.enter(index) {
            continue;
        }
        let parks = input.parks[index];
        for (point, values) in live.before[index].iter().enumerate() {
            let park = parks && point == block.statements.len();
            for (local, _) in values.iter() {
                let needs = &mut candidates[local];
                if !needs.any() || !available.contains(local) {
                    continue;
                }
                if needs.send {
                    required.insert((local, transfer::Property::Send));
                    needs.send = false;
                }
                if needs.suspend
                    && park
                    && !consumed_condvar_guard(&block.terminator, local, body, hir)
                {
                    required.insert((local, transfer::Property::SuspendSafe));
                    needs.suspend = false;
                }
            }
            if let Some(statement) = block.statements.get(point) {
                available.advance(&statement.kind);
            }
        }
    }
    Ok(required)
}

fn consumed_condvar_guard(
    exit: &Terminator,
    local: usize,
    body: &mir::Body,
    hir: &hir::Program,
) -> bool {
    let Terminator::Call {
        callee: mir::Operand::Function { definition, .. },
        arguments,
        ..
    } = exit
    else {
        return false;
    };
    if hir.contracts.intrinsics.get(definition) != Some(&crate::contracts::Intrinsic::CondvarWait) {
        return false;
    }
    let Some(mir::Operand::Move(place)) = arguments.get(1) else {
        return false;
    };
    // The runtime releases/reacquires this single consumed capability itself.
    // A separate guard or reference into it remains an ordinary live value.
    place.projection.is_empty()
        && place.local.0 as usize == local
        && crate::locks::guard(hir, body.locals[local].ty).is_some()
}

#[derive(Clone, Copy, Default)]
struct FrameNeeds {
    send: bool,
    suspend: bool,
}

impl FrameNeeds {
    fn any(self) -> bool {
        self.send || self.suspend
    }
}

fn frame_candidates(
    body: &mir::Body,
    hir: &hir::Program,
    properties: &Structural,
    park: bool,
    protected: bool,
) -> Vec<FrameNeeds> {
    if protected && !park {
        return Vec::new();
    }
    let mut by_type = HashMap::new();
    body.locals
        .iter()
        .map(|local| {
            if matches!(
                local.kind,
                mir::LocalKind::Address | mir::LocalKind::TaskRegistry
            ) {
                return FrameNeeds::default();
            }
            *by_type.entry(local.ty).or_insert_with(|| {
                // Only independent, assumption-free proofs cover every point of the frame.
                let unresolved = |property| {
                    !transfer::establish(hir, properties, local.ty, property)
                        .is_ok_and(|trust| trust.is_empty())
                };
                FrameNeeds {
                    send: !protected && unresolved(transfer::Property::Send),
                    suspend: park && unresolved(transfer::Property::SuspendSafe),
                }
            })
        })
        .collect()
}

fn is_park(
    exit: &Terminator,
    hir: &hir::Program,
    effects: &BTreeMap<hir::DefId, &FunctionEffects>,
) -> bool {
    match exit {
        Terminator::TaskDrain { .. } => true,
        Terminator::Call {
            callee: mir::Operand::Function { definition, .. },
            ..
        } => {
            if let Some(role) = hir.contracts.intrinsics.get(definition) {
                return role.parks();
            }
            effects.get(definition).map_or_else(
                || imported_may_park(hir, *definition),
                |e| !e.unknown.is_empty() || e.effects.contains(&Effect::Park),
            )
        }
        Terminator::DynCall { trait_method, .. } => hir
            .modular
            .functions
            .get(trait_method)
            .filter(|_| crate::modular::usable(hir, *trait_method))
            .is_none_or(|contract| contract.upper.contains(&Effect::Park)),
        Terminator::Call { .. } => true,
        _ => false,
    }
}

fn imported_may_park(hir: &hir::Program, definition: hir::DefId) -> bool {
    // Verified headers keep the effect upper bound even when MIR has no body.
    !hir.modular.imported.contains_key(&definition)
        || hir
            .modular
            .functions
            .get(&definition)
            .is_none_or(|contract| !contract.explicit || contract.upper.contains(&Effect::Park))
}

impl Report {
    pub fn dump(&self) -> String {
        let mut output = String::from("Task typing / scoped transfer and cancellation barriers\n");
        for (definition, protocol) in &self.protocols {
            let _ = writeln!(
                output,
                "  function #{} scope s{} {:?}: checked admission and masked drain; backend={:?}",
                definition.0,
                protocol.scope.0,
                protocol.exit,
                protocol.pinned_runtime_requirement()
            );
        }
        for (definition, ty) in &self.deferred {
            let _ = writeln!(
                output,
                "  pending concrete transfer: function #{} ty{}",
                definition.0, ty.0
            );
        }
        for definition in &self.assumptions {
            let _ = writeln!(
                output,
                "  assumed trusted impl #{} (source justification retained)",
                definition.0
            );
        }
        output
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compilation;

    #[test]
    fn task_analysis_failure_reports_the_owning_function_span() {
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(
                "frame.cavo",
                "void first() {}\nvoid owner() { scope {} }".into(),
            )
            .unwrap();
        compilation.parse(file);
        let (mut hir, mut mir) = compilation.check_mir().expect("checked scoped function");
        let body = mir
            .functions
            .iter_mut()
            .find(|body| {
                compilation
                    .symbols
                    .get(hir.definitions[body.definition].name)
                    == "owner"
            })
            .expect("owner MIR");
        let owner = hir.definitions[body.definition].span;
        let scope = body
            .blocks
            .iter_mut()
            .find_map(|block| match &mut block.terminator {
                Terminator::TaskDrain { scope, .. } => Some(scope),
                _ => None,
            })
            .expect("scope drain");
        *scope = mir::ScopeId(u32::MAX);
        let analysis = compilation.mir_analysis.take().unwrap();
        let contracts = crate::contracts::analyze(
            &mir,
            &mut hir,
            &compilation.symbols,
            &compilation.sources,
            &[],
        )
        .expect("scope numbering is checked by task analysis");
        let error =
            analyze(contracts, &compilation.symbols, &analysis.effects.functions).unwrap_err();
        assert_eq!(error.span, Some(owner));
        assert_eq!(compilation.sources.file(file).location(owner.start).0, 2);
    }
}
