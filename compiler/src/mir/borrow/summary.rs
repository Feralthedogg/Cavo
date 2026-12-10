//! Entry-relative memory transformers inferred from the execution CFG. Each
//! outcome has its own post-state: a cancelled call never initializes its out.

mod callable;
mod declarations;
pub(super) use callable::Callable;
pub(crate) mod drops;
mod external;
pub(crate) use declarations::footprint;
mod recursive;
pub(in crate::mir::borrow) mod signature;

use super::*;
use crate::external::{AssumptionId, SummaryReport};
use crate::mir::references::{self, BodyReferences, DispatchTargets, ProgramReferences};
pub(super) use signature::children;
pub(crate) use signature::{Frame, Input, Requirement, RequirementKind, Storage};
use std::{cell::RefCell, collections::BTreeMap, rc::Rc, sync::Arc};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Step {
    /// Logical owned allocation payload, independent of its pointer-only layout.
    Owned,
    /// Analysis-only projection of a task's future result, not a handle field.
    TaskResult,
    Field(u32),
    Variant(hir::DefId),
    Index(u64),
    Element,
    /// A sibling view created by a checked slice split. Its indices are relative.
    Split {
        body: hir::DefId,
        block: BlockId,
        right: bool,
    },
    /// An arbitrary shared window with indices relative to its own start.
    Window,
    Deref,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Footprint {
    pub input: u32,
    pub path: Vec<Step>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    Input(u32),
    Fresh(u32),
    Static,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Value {
    /// Must-empty initialized prefixes, independent of may-reference origins.
    pub empty_sequences: BTreeSet<Vec<Step>>,
    pub parameters: BTreeMap<Vec<Step>, BTreeSet<ParameterOrigin>>,
    pub fields: BTreeMap<Vec<Step>, BTreeSet<Origin>>,
    pub functions: BTreeSet<hir::DefId>,
    pub vtables: BTreeSet<u32>,
    pub unknown: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ParameterOrigin {
    pub parameter: u32,
    pub path: Vec<Step>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FreshLoan {
    pub targets: Vec<Footprint>,
    pub parents: BTreeSet<Origin>,
    pub mutable: bool,
    pub unknown: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Write {
    pub target: Footprint,
    pub value: Value,
    pub definite: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outcome {
    /// Tasks synchronously observed on every path reaching this exit.
    pub observed_tasks: BTreeSet<ParameterOrigin>,
    pub returned: Value,
    pub writes: Vec<Write>,
    pub loans: Vec<FreshLoan>,
    pub unmodeled: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Access {
    pub target: Footprint,
    pub write: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSummary {
    pub definition: hir::DefId,
    pub normal: Option<Outcome>,
    pub panic: Option<Outcome>,
    pub cancel: Option<Outcome>,
    pub accesses: BTreeSet<Access>,
    pub assumptions: BTreeSet<AssumptionId>,
    pub complete: bool,
    pub limited: bool,
    // All missing checks still need to run on the concrete instantiation.
    pub(super) deferred_to_specialization: bool,
    // Capturing an exit can fail without exhausting an analysis budget.
    unrepresentable: bool,
}
impl FunctionSummary {
    fn bottom(definition: hir::DefId) -> Self {
        Self {
            definition,
            normal: None,
            panic: None,
            cancel: None,
            accesses: BTreeSet::new(),
            assumptions: BTreeSet::new(),
            complete: true,
            limited: false,
            deferred_to_specialization: false,
            unrepresentable: false,
        }
    }

    fn record_incomplete(&mut self, deferred: bool) {
        self.deferred_to_specialization =
            deferred && (self.complete || self.deferred_to_specialization);
        self.complete = false;
    }

    pub(super) fn coverage_gap(&self) -> Option<GapKind> {
        if self.limited {
            Some(GapKind::ResourceLimit)
        } else if self.unrepresentable {
            Some(GapKind::UnrepresentableSummary)
        } else {
            None
        }
    }
}

enum BodyOutcomes {
    Required,
    GenericReturn,
}

pub(super) struct Summaries {
    pub declared: Vec<Option<FunctionSummary>>,
    pub functions: Vec<Option<Arc<FunctionSummary>>>,
    pub frames: Vec<Option<Frame>>,
    pub static_origin: bool,
    conditional_inputs: Vec<bool>,
    body_outcomes: BTreeMap<hir::DefId, BodyOutcomes>,
    reads: Option<RefCell<BTreeSet<hir::DefId>>>,
}

impl Summaries {
    pub(super) fn uses_body_outcomes(&self, definition: hir::DefId) -> bool {
        self.body_outcomes.contains_key(&definition)
    }

    pub(super) fn requires_body_outcomes(&self, definition: hir::DefId) -> bool {
        matches!(
            self.body_outcomes.get(&definition),
            Some(BodyOutcomes::Required)
        )
    }

    pub(super) fn supports_conditional_inputs(&self, definition: hir::DefId) -> bool {
        self.conditional_inputs[definition.0 as usize]
    }

    pub fn for_call(&self, definition: hir::DefId, hir: &hir::Program) -> Option<&FunctionSummary> {
        let index = definition.0 as usize;
        if !self.uses_body_outcomes(definition)
            && hir.modular.functions.contains_key(&definition)
            && crate::modular::usable(hir, definition)
        {
            self.declared[index].as_ref()
        } else {
            self.inferred(definition)
        }
    }

    pub(super) fn inferred(&self, definition: hir::DefId) -> Option<&FunctionSummary> {
        if let Some(reads) = &self.reads {
            reads.borrow_mut().insert(definition);
        }
        self.functions[definition.0 as usize].as_deref()
    }

    pub(super) fn take_reads(&self) -> super::memo::Reads {
        self.snapshot(self.take_read_ids())
    }

    fn snapshot(&self, ids: impl IntoIterator<Item = hir::DefId>) -> super::memo::Reads {
        ids.into_iter()
            .map(|id| (id, self.functions[id.0 as usize].clone()))
            .collect()
    }

    fn take_read_ids(&self) -> BTreeSet<hir::DefId> {
        self.reads.as_ref().map_or_else(BTreeSet::new, |reads| {
            std::mem::take(&mut *reads.borrow_mut())
        })
    }

    pub(super) fn clear_reads(&self) {
        if let Some(reads) = &self.reads {
            reads.borrow_mut().clear();
        }
    }
}

pub(super) fn infer(
    mir: &Program,
    hir: &hir::Program,
    properties: &Structural,
    external: &[SummaryReport],
    mut memo: Option<&mut super::memo::Memo<'_>>,
    references: Option<&ProgramReferences>,
) -> Summaries {
    let mut summaries = initial(mir, hir, properties, external, memo.is_some());
    if let Some(memo) = memo.as_deref_mut() {
        memo.set_static_origin(summaries.static_origin);
    }
    let indices: BTreeMap<_, _> = mir
        .functions
        .iter()
        .enumerate()
        .map(|(i, body)| (body.definition, i))
        .collect();
    let calls = dependencies(mir, hir, properties, &indices, references);
    for component in crate::graph::components(&calls) {
        let recursive = component.len() > 1 || calls[component[0]].contains(&component[0]);
        if let Some(memo) = memo.as_deref_mut() {
            infer_memoized_component(
                mir,
                hir,
                properties,
                &mut summaries,
                &component,
                recursive,
                memo,
            );
        } else if recursive {
            infer_recursive(mir, hir, properties, &mut summaries, &component, None);
        } else {
            let body = &mir.functions[component[0]];
            let (summary, _) = infer_body(body, hir, properties, &summaries, Output::Summary, None);
            update_summary(&mut summaries, summary);
        }
    }
    summaries
}

fn infer_memoized_component(
    mir: &Program,
    hir: &hir::Program,
    properties: &Structural,
    summaries: &mut Summaries,
    component: &[usize],
    recursive: bool,
    memo: &mut super::memo::Memo<'_>,
) {
    let members = memo.next.as_ref().map_or_else(Vec::new, |_| {
        component
            .iter()
            .map(|&i| mir.functions[i].definition)
            .collect()
    });
    if memo.reuse_component(component, &members, summaries) {
        return;
    }
    let (reads, report) = if recursive {
        infer_recursive(mir, hir, properties, summaries, component, Some(memo));
        if memo.next.is_none() {
            summaries.clear_reads();
            return;
        }
        (summaries.take_reads(), None)
    } else {
        let body = &mir.functions[component[0]];
        let (summary, report) =
            infer_body(body, hir, properties, summaries, Output::Diagnostics, None);
        // Capture the summaries actually read before replacing this body's
        // bottom value. Indirect calls may read outside the static call graph.
        let reads = summaries.take_reads();
        summaries.functions[body.definition.0 as usize] = Some(Arc::new(summary));
        (reads, report)
    };
    memo.save_component(members, summaries, reads, report);
}

fn initial(
    mir: &Program,
    hir: &hir::Program,
    properties: &Structural,
    external: &[SummaryReport],
    record_reads: bool,
) -> Summaries {
    let mut frames = vec![None; hir.definitions.len()];
    for (index, definition) in hir.definitions.iter().enumerate() {
        if matches!(definition.kind, hir::DefinitionKind::Function) {
            frames[index] = Some(Frame::declaration(
                hir::DefId(index as u32),
                hir,
                properties,
            ));
        }
    }
    let mut functions = vec![None; hir.definitions.len()];
    let mut declared = vec![None; hir.definitions.len()];
    for (&definition, contract) in &hir.modular.functions {
        if crate::modular::usable(hir, definition)
            && let Some(frame) = &frames[definition.0 as usize]
        {
            declared[definition.0 as usize] =
                declarations::declared(definition, contract, frame, hir, properties);
        }
    }
    for body in &mir.functions {
        functions[body.definition.0 as usize] =
            Some(Arc::new(FunctionSummary::bottom(body.definition)));
    }
    for record in external {
        let index = record.function.0 as usize;
        if index < functions.len()
            && functions[index].is_none()
            && let Some(frame) = &frames[index]
        {
            functions[index] = external::adapt(record, frame, hir).map(Arc::new);
        }
    }
    let static_origin = mir.functions.iter().any(|body| {
        body.blocks.iter().any(|block| {
            matches!(
                block.terminator,
                Terminator::Call {
                    callee: Operand::Copy(_) | Operand::Move(_),
                    ..
                } | Terminator::DynCall { .. }
            )
        })
    }) || mir
        .functions
        .iter()
        .any(|body| body.blocks.iter().any(static_block))
        || hir.contracts.intrinsics.values().any(
            |role| matches!(role, crate::contracts::Intrinsic::Scalar(op) if op.static_text()),
        )
        || declared.iter().flatten().any(has_static_origin)
        || external
            .iter()
            .any(|record| record.returns.iter().any(|origin| origin == "static"));
    let body_outcomes = local_body_outcomes(mir, hir, &frames);
    Summaries {
        declared,
        functions,
        frames,
        static_origin,
        conditional_inputs: conditional_inputs(hir),
        reads: record_reads.then(RefCell::default),
        body_outcomes,
    }
}

fn local_body_outcomes(
    mir: &Program,
    hir: &hir::Program,
    frames: &[Option<Frame>],
) -> BTreeMap<hir::DefId, BodyOutcomes> {
    mir.functions
        .iter()
        .filter_map(|body| {
            let definition = body.definition;
            let item = &hir.definitions[definition];
            if item.foreign_abi.is_some() || hir.modular.imported.contains_key(&definition) {
                return None;
            }
            let mode = if item.visibility == crate::syntax::ast::Visibility::Private
                || task_adapter(hir, item.ty)
            {
                BodyOutcomes::Required
            } else if frames[definition.0 as usize].as_ref().is_some_and(|frame| {
                frame.result.coverage == signature::ShapeCoverage::GenericValue
            }) {
                // Input projections preserve fields hidden by a by-value type
                // parameter. A complete instantiated frame can still be used.
                BodyOutcomes::GenericReturn
            } else {
                return None;
            };
            Some((definition, mode))
        })
        .collect()
}

pub(crate) fn task_adapter(hir: &hir::Program, ty: TyId) -> bool {
    let Ty::Function { parameters, .. } = hir.types.get(ty) else {
        return false;
    };
    let [parameter] = parameters.as_slice() else {
        return false;
    };
    // Use the body's observation and payload projections for adapters whose
    // only input is an owned scoped task. The declared row still bounds effects.
    crate::tasks::task_arguments(hir, *parameter).is_some()
}

fn conditional_inputs(hir: &hir::Program) -> Vec<bool> {
    // Source bodies and certified modular imports can exclude an inactive
    // payload. Foreign and external declarations supply no such control proof.
    let mut supported = vec![false; hir.definitions.len()];
    let bodies = hir.functions.iter().map(|body| body.definition);
    for definition in bodies.chain(hir.modular.imported.keys().copied()) {
        let index = definition.0 as usize;
        if let Some(support) = supported.get_mut(index) {
            *support = hir.definitions[definition].foreign_abi.is_none();
        }
    }
    supported
}

pub(super) fn has_static_origin(summary: &FunctionSummary) -> bool {
    [&summary.normal, &summary.panic, &summary.cancel]
        .into_iter()
        .flatten()
        .any(|outcome| {
            std::iter::once(&outcome.returned)
                .chain(outcome.writes.iter().map(|write| &write.value))
                .any(|value| {
                    value
                        .fields
                        .values()
                        .any(|origins| origins.contains(&Origin::Static))
                })
        })
}

fn static_operand(operand: &Operand) -> bool {
    matches!(
        operand,
        Operand::Constant { value, .. } if value.has_static_origin()
    )
}
fn static_value(value: &Rvalue) -> bool {
    match value {
        Rvalue::Use(value)
        | Rvalue::Unary { operand: value, .. }
        | Rvalue::Repeat { value, .. }
        | Rvalue::ArrayToSlice(value)
        | Rvalue::PointerToConst(value)
        | Rvalue::IntegerCast { operand: value, .. } => static_operand(value),
        Rvalue::Binary { left, right, .. } => static_operand(left) || static_operand(right),
        Rvalue::Array(values) | Rvalue::Variant { fields: values, .. } => {
            values.iter().any(static_operand)
        }
        Rvalue::Record { fields, .. } => fields.iter().any(|(_, value)| static_operand(value)),
        _ => false,
    }
}
fn static_block(block: &Block) -> bool {
    block.statements.iter().any(|statement| matches!(&statement.kind, StatementKind::Assign { value, .. } if static_value(value)))
        || matches!(&block.terminator, Terminator::Call { arguments, .. } | Terminator::Spawn { arguments, .. } if arguments.iter().any(static_operand))
}

pub(super) fn indirect_targets(
    body: &Body,
    hir: &hir::Program,
    summaries: &Summaries,
) -> Option<BTreeSet<hir::DefId>> {
    let mut targets = references::calls(body, hir);
    if targets.len() > ORIGIN_LIMIT {
        return None;
    }
    // A returned factory or a callable stored through a reference can itself
    // introduce more call targets. Visit each reachable summary once.
    let mut pending: Vec<_> = targets.iter().copied().collect();
    while let Some(definition) = pending.pop() {
        let Some(summary) = summaries.inferred(definition) else {
            continue;
        };
        for target in outcome_functions(summary) {
            if !targets.insert(target) {
                continue;
            }
            if targets.len() > ORIGIN_LIMIT {
                return None;
            }
            pending.push(target);
        }
    }
    Some(targets)
}

fn outcome_functions(summary: &FunctionSummary) -> impl Iterator<Item = hir::DefId> + '_ {
    [&summary.normal, &summary.panic, &summary.cancel]
        .into_iter()
        .flatten()
        .flat_map(|outcome| {
            std::iter::once(&outcome.returned)
                .chain(outcome.writes.iter().map(|write| &write.value))
                .flat_map(|value| value.functions.iter().copied())
        })
}

fn dependencies(
    mir: &Program,
    hir: &hir::Program,
    properties: &Structural,
    indices: &BTreeMap<hir::DefId, usize>,
    references: Option<&ProgramReferences>,
) -> Vec<Vec<usize>> {
    let mut drops = drops::Dependencies::new(hir, properties);
    let scanned_dispatch;
    let dispatch = match references {
        Some(references) => &references.dispatch,
        None => {
            scanned_dispatch = DispatchTargets::collect(hir);
            &scanned_dispatch
        }
    };
    mir.functions
        .iter()
        .enumerate()
        .map(|(index, body)| {
            let scanned;
            let references = match references {
                Some(references) => &references.bodies[index],
                None => {
                    scanned = BodyReferences::collect(body);
                    &scanned
                }
            };
            let mut additional = drops.for_places(body, references.drop_places(body));
            dispatch.add_targets(&references.dynamic_declarations, &mut additional);
            references
                .functions
                .union(&additional)
                .filter_map(|target| indices.get(target).copied())
                .collect()
        })
        .collect()
}

fn infer_recursive(
    mir: &Program,
    hir: &hir::Program,
    properties: &Structural,
    summaries: &mut Summaries,
    component: &[usize],
    mut memo: Option<&mut super::memo::Memo<'_>>,
) {
    let mut work = recursive::Work::new(
        component
            .iter()
            .map(|&index| mir.functions[index].definition),
    );
    let budget = 4096usize.saturating_mul(component.len());
    let handoff = memo.as_mut().and_then(|memo| memo.liveness.take());
    let mut liveness = recursive::LivenessCache::new(component.len(), handoff);
    let mut evaluations = 0;
    let mut outside_reads = summaries.reads.replace(RefCell::default());
    let output = if memo.is_some() {
        Output::Complete
    } else {
        Output::Summary
    };
    while let Some(member) = work.next() {
        if evaluations == budget {
            limit_component(mir, summaries, component);
            break;
        }
        evaluations += 1;
        let body = &mir.functions[component[member]];
        let (next, report) = infer_body(
            body,
            hir,
            properties,
            summaries,
            output,
            Some((&mut liveness, member)),
        );
        let reads = summaries.take_read_ids();
        if let (Some(memo), Some(report)) = (memo.as_deref_mut(), report) {
            // A self-call may have read the summary we are about to replace.
            memo.save_provisional(report, summaries.snapshot(reads.iter().copied()));
        }
        for definition in reads {
            if !work.record_read(member, definition)
                && let Some(outside) = &mut outside_reads
            {
                outside.get_mut().insert(definition);
            }
        }
        if update_summary(summaries, next) {
            work.changed(member);
        }
    }
    summaries.reads = outside_reads;
    if (component.len() > 1 || evaluations > 16) && crate::build_cache::trace() {
        eprintln!(
            "cavo cache: MIR borrow cycle bodies={} evaluations={evaluations} liveness-hits={} template-liveness={}",
            component.len(),
            liveness.hits,
            liveness.reused,
        );
    }
    if let Some(memo) = memo {
        memo.liveness = liveness.handoff;
    }
}

fn update_summary(summaries: &mut Summaries, next: FunctionSummary) -> bool {
    let slot = &mut summaries.functions[next.definition.0 as usize];
    match slot.as_deref() {
        Some(previous) if previous == &next => false,
        _ => {
            *slot = Some(Arc::new(next));
            true
        }
    }
}

fn limit_component(mir: &Program, summaries: &mut Summaries, component: &[usize]) {
    for &member in component {
        let slot = summaries.functions[mir.functions[member].definition.0 as usize]
            .as_mut()
            .expect("recursive summary");
        let value = Arc::make_mut(slot);
        value.record_incomplete(false);
        value.limited = true;
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Output {
    Summary,
    Complete,
    Diagnostics,
}

fn infer_body(
    body: &Body,
    hir: &hir::Program,
    properties: &Structural,
    summaries: &Summaries,
    output: Output,
    cached: Option<(&mut recursive::LivenessCache<'_>, usize)>,
) -> (FunctionSummary, Option<FunctionReport>) {
    let mut loans = Vec::new();
    let sites = Sites::build(body, hir, properties, summaries, &mut loans);
    let context = Context {
        body,
        hir,
        properties,
        summaries,
        sites,
        loans: &loans,
    };
    let mut collector = Collector::new(body.definition);
    let analysis = context
        .sites
        .complete
        .then(|| match cached {
            Some((cache, member)) => cache.compute(member, body, properties),
            None => live::Liveness::compute(body, properties).map(Rc::new),
        })
        .flatten()
        .and_then(|live| solve(&context, &live).map(|inputs| (live, inputs)));
    let Some((live, inputs)) = analysis else {
        collector.summary.record_incomplete(false);
        collector.summary.limited = true;
        return (collector.summary, None);
    };
    if output != Output::Diagnostics {
        replay(&context, &live, inputs, &mut collector);
        // Any finding or gap clears `complete`. A complete body needs no
        // diagnostic witnesses, even if it depends on external assumptions.
        let report = (output == Output::Complete && collector.summary.complete).then(|| {
            Recorder {
                assumptions: collector.summary.assumptions.clone(),
                ..Recorder::default()
            }
            .into_report(body.definition, loans)
        });
        return (collector.summary, report);
    }
    let mut combined = Combined {
        collector,
        recorder: Recorder::default(),
    };
    replay(&context, &live, inputs, &mut combined);
    let summary = combined.collector.summary;
    if summary.coverage_gap().is_some() {
        return (summary, None);
    }
    combined.recorder.attach_witnesses(&context);
    (
        summary,
        Some(combined.recorder.into_report(body.definition, loans)),
    )
}

struct Combined {
    collector: Collector,
    recorder: Recorder,
}

impl Reporter for Combined {
    fn finding(&mut self, point: Point, kind: FindingKind, loan: Option<LoanId>) {
        self.collector.finding(point, kind, loan);
        self.recorder.finding(point, kind, loan);
    }

    fn gap(&mut self, gap: Gap) {
        self.collector.gap(gap);
        self.recorder.gap(gap);
    }

    fn local_escape(&mut self, point: Point, loan: LoanId, owner: LocalId) {
        self.collector.local_escape(point, loan, owner);
        self.recorder.local_escape(point, loan, owner);
    }

    fn storage_expired(&mut self, point: Point, loan: Option<LoanId>, owner: LocalId) {
        self.collector.storage_expired(point, loan, owner);
        self.recorder.storage_expired(point, loan, owner);
    }

    fn assumption(&mut self, assumption: AssumptionId) {
        self.collector.assumption(assumption);
        self.recorder.assumption(assumption);
    }

    fn access(&mut self, access: Access) {
        self.collector.access(access);
    }

    fn used(&mut self, point: Point, loans: impl Iterator<Item = LoanId>) {
        self.recorder.used(point, loans);
    }

    fn dropped(&mut self, point: Point, kind: DropKind, loans: impl Iterator<Item = LoanId>) {
        self.recorder.dropped(point, kind, loans);
    }

    fn exit(&mut self, reason: ExitKind, context: &Context<'_>, state: flow::State) {
        self.collector.exit(reason, context, state);
    }
}

struct Collector {
    summary: FunctionSummary,
    exits: [Option<flow::State>; 3],
}
impl Collector {
    fn new(definition: hir::DefId) -> Self {
        Self {
            summary: FunctionSummary::bottom(definition),
            exits: [None, None, None],
        }
    }
}
impl Reporter for Collector {
    fn finding(&mut self, _: Point, _: FindingKind, _: Option<LoanId>) {
        self.summary.record_incomplete(false);
    }
    fn gap(&mut self, gap: Gap) {
        self.summary
            .record_incomplete(gap.deferred_to_specialization);
    }
    fn assumption(&mut self, assumption: AssumptionId) {
        self.summary.assumptions.insert(assumption);
    }
    fn access(&mut self, access: Access) {
        if self.summary.accesses.len() >= 4096 && !self.summary.accesses.contains(&access)
            || access.target.path.len() >= 128
        {
            self.summary.record_incomplete(false);
            self.summary.limited = true;
        } else {
            self.summary.accesses.insert(access);
        }
    }
    fn exit(&mut self, reason: ExitKind, context: &Context<'_>, state: flow::State) {
        let index = match reason {
            ExitKind::Normal => 0,
            ExitKind::Panic => 1,
            ExitKind::Cancel => 2,
        };
        match &mut self.exits[index] {
            Some(previous) => {
                previous.merge(state);
            }
            slot => *slot = Some(state),
        }
        let captured = self.exits[index].as_ref().unwrap().capture(context);
        match captured {
            Ok(value) => match reason {
                ExitKind::Normal => self.summary.normal = Some(value),
                ExitKind::Panic => self.summary.panic = Some(value),
                ExitKind::Cancel => self.summary.cancel = Some(value),
            },
            Err(error) => {
                self.summary.record_incomplete(false);
                match error {
                    flow::CaptureError::ResourceLimit => self.summary.limited = true,
                    flow::CaptureError::Unrepresentable => self.summary.unrepresentable = true,
                }
            }
        }
    }
}
