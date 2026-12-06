//! Borrow obligations checked on execution MIR, including its cleanup edges.
//! An established result covers this pass's local domain, never native codegen.

mod diagnostics;
mod flow;
pub(crate) mod live;
pub(super) mod memo;
pub mod summary;
mod uses;

use super::*;
use crate::{hir::properties::Structural, types::Ty};
use std::{
    collections::{BTreeSet, BinaryHeap, HashSet, VecDeque},
    fmt::Write,
};

type Loans = BTreeSet<LoanId>;
type CallSites = Vec<std::collections::BTreeMap<hir::DefId, [Vec<LoanId>; 3]>>;
const WORK_LIMIT: usize = 16_000_000;
const STATE_LIMIT: usize = 2_000_000;
const ORIGIN_LIMIT: usize = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LoanId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Established,
    Assumed,
    Unknown,
    Rejected,
}

#[derive(Debug)]
pub struct Report {
    pub functions: Vec<FunctionReport>,
    pub summaries: Vec<summary::FunctionSummary>,
    pub(crate) declared_complete: BTreeSet<hir::DefId>,
}

#[derive(Clone, Debug)]
pub struct FunctionReport {
    pub definition: hir::DefId,
    pub verdict: Verdict,
    pub findings: Vec<Finding>,
    pub gaps: Vec<Gap>,
    pub loans: Vec<Loan>,
    pub assumptions: BTreeSet<crate::external::AssumptionId>,
}

#[derive(Clone, Debug)]
pub struct Loan {
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FindingKind {
    UntrackedOwner,
    UnknownRegion,
    TaskEscape,
    Conflict,
    LoopConflict,
    SharedWrite,
    LocalEscape,
    DanglingReference,
    RegionMismatch,
    CallRegionBound,
}
impl FindingKind {
    pub fn message(self) -> &'static str {
        match self {
            Self::UntrackedOwner => {
                "cannot establish a tracked owner region for a reference derived from raw memory"
            }
            Self::UnknownRegion => {
                "cannot establish that the reference origin satisfies its required region"
            }
            Self::TaskEscape => "a scoped task capability may outlive its owning registry",
            Self::Conflict => "access may conflict with a live MIR loan",
            Self::LoopConflict => "a borrow from an earlier loop iteration may still be active",
            Self::SharedWrite => "write requires an exclusive reference capability",
            Self::LocalEscape => "a reference to local storage may escape the function",
            Self::DanglingReference => "a reference may access storage after its lifetime ended",
            Self::RegionMismatch => {
                "reference origin does not outlive its declared destination region"
            }
            Self::CallRegionBound => {
                "argument origins do not establish the callable's lifetime precondition"
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Finding {
    pub kind: FindingKind,
    pub span: Span,
    pub block: BlockId,
    pub statement: Option<u32>,
    pub loan: Option<LoanId>,
    /// Concrete storage responsible for an escape or lifetime failure.
    pub owner: Option<LocalId>,
    /// Optional diagnostic evidence; never an input to the safety verdict.
    pub later_use: Option<Span>,
    pub drop_use: Option<DropUse>,
}

#[derive(Clone, Copy, Debug)]
pub enum DropKind {
    Capture,
    Value,
}

#[derive(Clone, Copy, Debug)]
pub struct DropUse {
    /// Lexical owner scope; rendering narrows this to its closing brace.
    pub scope: Span,
    pub kind: DropKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GapKind {
    CallReferenceEffects,
    UnknownOrigin,
    ExternalReferenceStore,
    ReturnRegion,
    OpaqueDrop,
    RawPointer,
    BorrowGeneration,
    ResourceLimit,
    UnrepresentableSummary,
}
impl GapKind {
    pub fn message(self) -> &'static str {
        match self {
            Self::CallReferenceEffects => "MIR call reference effects require a validated summary",
            Self::UnknownOrigin => "reference provenance is not established in this MIR domain",
            Self::ExternalReferenceStore => {
                "external reference storage requires interprocedural region checking"
            }
            Self::ReturnRegion => "returned input references require signature region refinement",
            Self::OpaqueDrop => "opaque Drop borrow/effect behavior is not established",
            Self::RawPointer => "raw pointer permissions are outside the local MIR borrow domain",
            Self::BorrowGeneration => "a loop may retain more than one generation of a borrow site",
            Self::ResourceLimit => "MIR borrow analysis exceeded its per-function resource budget",
            Self::UnrepresentableSummary => {
                "MIR reference summary cannot represent the function's exit state"
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Gap {
    pub kind: GapKind,
    pub span: Span,
}

impl Report {
    pub(crate) fn checked_image_destructors(
        &self,
        hir: &mut hir::Program,
        candidates: &BTreeSet<hir::DefId>,
    ) -> BTreeSet<hir::DefId> {
        if candidates.is_empty() {
            return BTreeSet::new();
        }
        let properties = Structural::compute(hir);
        self.summaries
            .iter()
            .filter(|summary| {
                candidates.contains(&summary.definition)
                    && summary.assumptions.is_empty()
                    && summary::drops::preserves_origins(
                        summary,
                        &summary::Frame::declaration(summary.definition, hir, &properties),
                        hir,
                        &properties,
                    )
            })
            .map(|summary| summary.definition)
            .collect()
    }

    pub fn dump(&self) -> String {
        let mut text = String::from(
            "MIR borrow analysis / local domain and call summaries; not a native certificate\n",
        );
        for function in &self.functions {
            let _ = writeln!(
                text,
                "  function #{}: {:?}, {} loan(s)",
                function.definition.0,
                function.verdict,
                function.loans.len()
            );
            for finding in &function.findings {
                let _ = writeln!(
                    text,
                    "    rejected bb{}: {} @file{}:{}..{}",
                    finding.block.0,
                    finding.kind.message(),
                    finding.span.file.0,
                    finding.span.start,
                    finding.span.end
                );
            }
            for gap in &function.gaps {
                let _ = writeln!(text, "    unknown: {}", gap.kind.message());
            }
            let _ = writeln!(text, "    assumed: {:?}", function.assumptions);
        }
        for summary in &self.summaries {
            let _ = writeln!(
                text,
                "  call summary #{}: complete={}, normal={}, panic={}, cancel={}, accesses={}",
                summary.definition.0,
                summary.complete,
                summary.normal.is_some(),
                summary.panic.is_some(),
                summary.cancel.is_some(),
                summary.accesses.len()
            );
        }
        text
    }
}

/// Validate the artifact before following IDs. HIR-local success is deliberately
/// not an input: these obligations are recomputed over the actual MIR edges.
pub fn analyze(mir: &Program, hir: &mut hir::Program) -> Result<Report, InvariantError> {
    analyze_with_summaries(mir, hir, &[])
}

pub fn analyze_with_summaries(
    mir: &Program,
    hir: &mut hir::Program,
    external: &[crate::external::SummaryReport],
) -> Result<Report, InvariantError> {
    mir.validate(hir)?;
    Ok(analyze_validated(mir, hir, external))
}

pub(crate) fn analyze_validated(
    mir: &Program,
    hir: &mut hir::Program,
    external: &[crate::external::SummaryReport],
) -> Report {
    // A compiler invocation shares reports within this run without keeping
    // copies or dependency snapshots for a future editor revision.
    analyze_memoized(mir, hir, external, Some(&mut memo::Memo::default()))
}

pub(super) fn analyze_memoized(
    mir: &Program,
    hir: &mut hir::Program,
    external: &[crate::external::SummaryReport],
    mut memo: Option<&mut memo::Memo<'_>>,
) -> Report {
    let properties = Structural::compute(hir);
    let start = memo
        .as_ref()
        .filter(|memo| memo.next.is_some())
        .map(|_| std::time::Instant::now());
    let summaries = summary::infer(mir, hir, &properties, external, memo.as_deref_mut());
    if let (Some(memo), Some(start)) = (memo.as_deref_mut(), start) {
        memo.inference = start.elapsed();
    }
    let functions = mir
        .functions
        .iter()
        .enumerate()
        .map(|(index, body)| {
            if let Some(memo) = memo.as_deref_mut() {
                if let Some(result) = memo.body_report(index, mir, &summaries) {
                    return result;
                }
                let result = analyze_body(body, hir, &properties, &summaries);
                memo.save_body(&result, &summaries);
                result
            } else {
                analyze_body(body, hir, &properties, &summaries)
            }
        })
        .collect();
    let declared_complete = declared_complete(hir, &summaries);
    Report {
        functions,
        summaries: summaries
            .functions
            .into_iter()
            .flatten()
            .map(std::sync::Arc::unwrap_or_clone)
            .collect(),
        declared_complete,
    }
}

fn declared_complete(hir: &hir::Program, summaries: &summary::Summaries) -> BTreeSet<hir::DefId> {
    summaries
        .declared
        .iter()
        .flatten()
        .filter(|summary| {
            summary.complete
                && !summary.limited
                // Private callers use inferred return and store facts. A
                // declaration may bound more reads or unwinds, but must
                // preserve those facts when the implementation is hidden.
                && (hir.definitions[summary.definition].visibility
                    != crate::syntax::ast::Visibility::Private
                    || summaries.functions[summary.definition.0 as usize].as_ref()
                        .is_some_and(|body| {
                            body.normal == summary.normal
                                && [(&body.panic, &summary.panic), (&body.cancel, &summary.cancel)]
                                    .into_iter().all(|(actual, declared)| match (actual, declared) {
                                        (None, Some(outcome)) => *outcome == summary::Outcome::default(),
                                        _ => actual == declared,
                                    })
                        }))
                && [&summary.normal, &summary.panic, &summary.cancel]
                    .into_iter()
                    .flatten()
                    .all(|outcome| !outcome.unmodeled)
        })
        .map(|summary| summary.definition)
        .collect()
}

fn analyze_body(
    body: &Body,
    hir: &hir::Program,
    properties: &Structural,
    summaries: &summary::Summaries,
) -> FunctionReport {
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
    let mut recorder = Recorder::default();
    if let Some(gap) = summaries
        .inferred(body.definition)
        .and_then(summary::FunctionSummary::coverage_gap)
    {
        recorder.gap(Point::entry(body), gap);
    }
    if !context.sites.complete {
        recorder.gap(Point::entry(body), GapKind::ResourceLimit);
        return recorder.into_report(body.definition, loans);
    }
    match live::Liveness::compute(body, properties) {
        Some(liveness) => match solve(&context, &liveness) {
            Some(inputs) => replay(&context, &liveness, inputs, &mut recorder),
            None => recorder.gap(Point::entry(body), GapKind::ResourceLimit),
        },
        None => recorder.gap(Point::entry(body), GapKind::ResourceLimit),
    }
    recorder.attach_witnesses(&context);
    recorder.into_report(body.definition, loans)
}

fn verdict(report: &FunctionReport) -> Verdict {
    if !report.findings.is_empty() {
        Verdict::Rejected
    } else if !report.gaps.is_empty() {
        Verdict::Unknown
    } else if !report.assumptions.is_empty() {
        Verdict::Assumed
    } else {
        Verdict::Established
    }
}

struct Sites {
    signatures: Vec<Option<summary::Callable>>,
    inputs: Vec<LoanId>,
    parameter_positions: Vec<Option<u32>>,
    addressed_locals: BTreeSet<LocalId>,
    borrows: Vec<Vec<Option<LoanId>>>,
    spawn_regions: Vec<Option<LoanId>>,
    owned_borrows: Vec<Option<LoanId>>,
    split_borrows: Vec<Option<[LoanId; 2]>>,
    calls: Vec<std::collections::BTreeMap<hir::DefId, [Vec<LoanId>; 3]>>,
    static_loan: Option<LoanId>,
    iterations: Vec<std::collections::BTreeMap<Vec<summary::Step>, LoanId>>,
    complete: bool,
}
impl Sites {
    fn borrow_at(&self, point: Point) -> Option<LoanId> {
        self.borrows
            .get(point.block.0 as usize)?
            .get(point.statement? as usize)
            .copied()
            .flatten()
    }
    fn build(
        body: &Body,
        hir: &hir::Program,
        properties: &Structural,
        summaries: &summary::Summaries,
        loans: &mut Vec<Loan>,
    ) -> Self {
        let frame = summaries.frames[body.definition.0 as usize]
            .as_ref()
            .expect("function frame");
        let span = body.block(body.entry).span;
        let parameter_spans: Vec<_> = body
            .locals
            .iter()
            .filter(|local| local.kind == LocalKind::Parameter)
            .map(|local| local.span)
            .collect();
        let inputs = frame
            .inputs
            .iter()
            .map(|input| {
                Self::push(
                    loans,
                    input.mutable,
                    parameter_spans
                        .get(input.parameter as usize)
                        .copied()
                        .unwrap_or(span),
                )
            })
            .collect();
        let mut parameter_positions = vec![None; body.locals.len()];
        let mut position = 0;
        for (index, local) in body.locals.iter().enumerate() {
            if local.kind == LocalKind::Parameter {
                parameter_positions[index] = Some(position);
                position += 1;
            }
        }
        let borrows = body
            .blocks
            .iter()
            .map(|block| {
                block
                    .statements
                    .iter()
                    .map(|statement| match statement.kind {
                        StatementKind::Assign {
                            value: Rvalue::Borrow { mutable, .. },
                            ..
                        } => Some(Self::push(loans, mutable, statement.span)),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        let (calls, mut complete) = Self::call_sites(body, hir, summaries, loans);
        let signatures = Self::signature_sites(body, hir, properties, loans, &mut complete);
        let spawn_regions = body
            .blocks
            .iter()
            .map(|block| {
                matches!(block.terminator, Terminator::Spawn { .. })
                    .then(|| Self::push(loans, false, block.span))
            })
            .collect();
        let owned_borrows = Self::owned_sites(body, hir, loans);
        let split_borrows = Self::split_sites(body, hir, loans);
        let iterations = Self::iteration_sites(body, hir, properties, loans, &mut complete);
        let static_loan = summaries
            .static_origin
            .then(|| Self::push(loans, false, span));
        Self {
            signatures,
            inputs,
            parameter_positions,
            addressed_locals: flow::indices::addressed_locals(body),
            borrows,
            spawn_regions,
            owned_borrows,
            split_borrows,
            calls,
            static_loan,
            iterations,
            complete,
        }
    }
    fn split_sites(
        body: &Body,
        hir: &hir::Program,
        loans: &mut Vec<Loan>,
    ) -> Vec<Option<[LoanId; 2]>> {
        body.blocks
            .iter()
            .map(|block| {
                let Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    ..
                } = &block.terminator
                else {
                    return None;
                };
                matches!(
                    hir.contracts.intrinsics.get(definition),
                    Some(
                        crate::contracts::Intrinsic::SliceSplitMut
                            | crate::contracts::Intrinsic::SliceDisjointMut
                    )
                )
                .then(|| {
                    [
                        Self::push(loans, true, block.span),
                        Self::push(loans, true, block.span),
                    ]
                })
            })
            .collect()
    }
    fn owned_sites(body: &Body, hir: &hir::Program, loans: &mut Vec<Loan>) -> Vec<Option<LoanId>> {
        body.blocks
            .iter()
            .map(|block| {
                let Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    ..
                } = &block.terminator
                else {
                    return None;
                };
                let mutable = match hir.contracts.intrinsics.get(definition)? {
                    crate::contracts::Intrinsic::OwnedBorrow
                    | crate::contracts::Intrinsic::SharedGet
                    | crate::contracts::Intrinsic::StringAsStr
                    | crate::contracts::Intrinsic::SliceRange => false,
                    crate::contracts::Intrinsic::GuardGet
                    | crate::contracts::Intrinsic::RwReadView => false,
                    crate::contracts::Intrinsic::GuardGetMut => true,
                    crate::contracts::Intrinsic::OwnedBorrowMut => true,
                    role => crate::vector::borrow_mutability(*role)?,
                };
                Some(Self::push(loans, mutable, block.span))
            })
            .collect()
    }
    fn signature_sites(
        body: &Body,
        hir: &hir::Program,
        properties: &Structural,
        loans: &mut Vec<Loan>,
        complete: &mut bool,
    ) -> Vec<Option<summary::Callable>> {
        body.blocks
            .iter()
            .map(|block| {
                let mut callable =
                    summary::Callable::build(body, &block.terminator, hir, properties)?;
                let outcomes = [
                    &callable.summary.normal,
                    &callable.summary.panic,
                    &callable.summary.cancel,
                ];
                let count: usize = outcomes
                    .iter()
                    .filter_map(|o| o.as_ref())
                    .map(|o| o.loans.len())
                    .sum();
                if loans.len().saturating_add(count) > 200_000 {
                    *complete = false;
                    return None;
                }
                callable.loans = outcomes.map(|outcome| {
                    outcome.as_ref().map_or_else(Vec::new, |o| {
                        o.loans
                            .iter()
                            .map(|loan| Self::push(loans, loan.mutable, block.span))
                            .collect()
                    })
                });
                Some(callable)
            })
            .collect()
    }
    fn call_sites(
        body: &Body,
        hir: &hir::Program,
        summaries: &summary::Summaries,
        loans: &mut Vec<Loan>,
    ) -> (CallSites, bool) {
        let mut indirect = None;
        let mut complete = true;
        let mut calls = Vec::with_capacity(body.blocks.len());
        for block in &body.blocks {
            let mut sites = std::collections::BTreeMap::new();
            let (direct, candidates) = match &block.terminator {
                Terminator::Call {
                    callee: Operand::Function { definition, .. },
                    ..
                }
                | Terminator::Spawn {
                    callee: Operand::Function { definition, .. },
                    ..
                } => (Some(*definition), None),
                Terminator::Call { .. } | Terminator::DynCall { .. } => {
                    let candidates = indirect
                        .get_or_insert_with(|| summary::indirect_targets(body, hir, summaries))
                        .as_ref();
                    complete &= candidates.is_some();
                    (None, candidates)
                }
                _ => (None, None),
            };
            for target in direct
                .into_iter()
                .chain(candidates.into_iter().flatten().copied())
            {
                match Self::allocate_call_loans(target, block.span, hir, summaries, loans) {
                    Ok(Some(ids)) => {
                        sites.insert(target, ids);
                    }
                    Ok(None) => {}
                    Err(()) => {
                        complete = false;
                        break;
                    }
                }
            }
            calls.push(sites);
        }
        (calls, complete)
    }
    fn allocate_call_loans(
        target: hir::DefId,
        span: Span,
        hir: &hir::Program,
        summaries: &summary::Summaries,
        loans: &mut Vec<Loan>,
    ) -> Result<Option<[Vec<LoanId>; 3]>, ()> {
        let Some(summary) = summaries.for_call(target, hir) else {
            return Ok(None);
        };
        let outcomes = [&summary.normal, &summary.panic, &summary.cancel];
        let count: usize = outcomes
            .iter()
            .filter_map(|outcome| outcome.as_ref())
            .map(|outcome| outcome.loans.len())
            .sum();
        if loans.len().saturating_add(count) > 200_000 {
            return Err(());
        }
        Ok((count != 0).then(|| {
            outcomes.map(|outcome| {
                outcome.as_ref().map_or_else(Vec::new, |outcome| {
                    outcome
                        .loans
                        .iter()
                        .map(|loan| Self::push(loans, loan.mutable, span))
                        .collect()
                })
            })
        }))
    }
    fn iteration_sites(
        body: &Body,
        hir: &hir::Program,
        properties: &Structural,
        loans: &mut Vec<Loan>,
        complete: &mut bool,
    ) -> Vec<std::collections::BTreeMap<Vec<summary::Step>, LoanId>> {
        body.blocks
            .iter()
            .map(|block| {
                let mut sites = std::collections::BTreeMap::new();
                let Terminator::IteratorNext { iterator, .. } = &block.terminator else {
                    return sites;
                };
                let inner = match hir.types.get(body.local(*iterator).ty) {
                    Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => *inner,
                    _ => return sites,
                };
                let mut pending = vec![(inner, Vec::new())];
                while let Some((ty, path)) = pending.pop() {
                    if path.len() > 64 || sites.len() >= ORIGIN_LIMIT || loans.len() >= 200_000 {
                        *complete = false;
                        break;
                    }
                    if !properties.get(ty).references {
                        continue;
                    }
                    if let Ty::Reference { mutable, .. } = hir.types.get(ty) {
                        if *mutable {
                            sites.insert(path, Self::push(loans, true, block.span));
                        }
                    } else if let Some(children) = summary::children(ty, hir, properties) {
                        for (suffix, ty) in children {
                            let mut path = path.clone();
                            path.extend(suffix);
                            pending.push((ty, path));
                        }
                    }
                }
                sites
            })
            .collect()
    }
    fn push(loans: &mut Vec<Loan>, mutable: bool, span: Span) -> LoanId {
        let id = LoanId(loans.len() as u32);
        loans.push(Loan { mutable, span });
        id
    }
}

struct Context<'a> {
    body: &'a Body,
    hir: &'a hir::Program,
    properties: &'a Structural,
    summaries: &'a summary::Summaries,
    sites: Sites,
    loans: &'a [Loan],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Point {
    block: BlockId,
    statement: Option<u32>,
    span: Span,
}
impl Point {
    fn entry(body: &Body) -> Self {
        Self {
            block: body.entry,
            statement: None,
            span: body.block(body.entry).span,
        }
    }
    fn statement(block: BlockId, index: usize, statement: &Statement) -> Self {
        Self {
            block,
            statement: Some(index as u32),
            span: statement.span,
        }
    }
}

fn ending_storage(body: &Body, point: Point) -> Option<LocalId> {
    let block = body.block(point.block);
    let local = match point.statement {
        Some(index) => match block.statements[index as usize].kind {
            StatementKind::StorageDead(local) => local,
            _ => return None,
        },
        None => match &block.terminator {
            Terminator::Drop { place, .. }
                if place.projection.is_empty()
                    && (block.cleanup.is_some()
                        || body.local(place.local).kind == LocalKind::Temporary) =>
            {
                place.local
            }
            _ => return None,
        },
    };
    // Replacing a named value drops its old contents without ending its
    // storage lifetime. Only lexical cleanup drops qualify above.
    Some(local)
}

const INITIALIZATION_WITNESS_LIMIT: usize = 65_536;

enum InitializationPrefix {
    Started,
    Predecessors,
}

fn initializing_storage(
    body: &Body,
    point: Point,
    predecessors: &[Vec<usize>],
    remaining: &mut usize,
) -> Option<LocalId> {
    let index = point.statement? as usize;
    let StatementKind::Assign { destination, .. } = &body.block(point.block).statements[index].kind
    else {
        return None;
    };
    let owner = destination.local;
    if !destination.projection.is_empty() || body.local(owner).kind != LocalKind::Source {
        return None;
    }
    let mut queue = VecDeque::from([(point.block.0 as usize, index)]);
    let mut seen = HashSet::new();
    while let Some((block, end)) = queue.pop_front() {
        *remaining = remaining.checked_sub(1)?;
        if !seen.insert((block, end)) {
            continue;
        }
        match initialization_prefix(&body.blocks[block].statements[..end], owner, remaining)? {
            InitializationPrefix::Started => continue,
            InitializationPrefix::Predecessors => {}
        }
        if predecessors[block].is_empty() {
            return None;
        }
        for &previous in &predecessors[block] {
            *remaining = remaining.checked_sub(1)?;
            match &body.blocks[previous].terminator {
                Terminator::Call { destination, .. }
                | Terminator::DynCall { destination, .. }
                | Terminator::Spawn { destination, .. }
                | Terminator::IteratorNext { destination, .. }
                    if destination.local == owner || !destination.projection.is_empty() =>
                {
                    return None;
                }
                _ => {}
            }
            queue.push_back((previous, body.blocks[previous].statements.len()));
        }
    }
    Some(owner)
}

fn initialization_prefix(
    statements: &[Statement],
    owner: LocalId,
    remaining: &mut usize,
) -> Option<InitializationPrefix> {
    for statement in statements.iter().rev() {
        *remaining = remaining.checked_sub(1)?;
        match &statement.kind {
            StatementKind::StorageLive(local) if *local == owner => {
                return Some(InitializationPrefix::Started);
            }
            StatementKind::StorageDead(local) | StatementKind::Argument(local)
                if *local == owner =>
            {
                return None;
            }
            StatementKind::Assign { destination, .. }
                if destination.local == owner || !destination.projection.is_empty() =>
            {
                return None;
            }
            _ => {}
        }
    }
    Some(InitializationPrefix::Predecessors)
}

fn classify_expired_initializations(body: &Body, findings: &mut [Finding]) {
    let expired: HashSet<_> = findings
        .iter()
        .filter_map(|finding| {
            if finding.kind != FindingKind::DanglingReference {
                return None;
            }
            let owner = finding.owner?;
            let loan = finding.loan?;
            let point = Point {
                block: finding.block,
                statement: finding.statement,
                span: finding.span,
            };
            (ending_storage(body, point) == Some(owner)).then_some((owner, loan))
        })
        .collect();
    if expired.is_empty() || body.blocks.len() > INITIALIZATION_WITNESS_LIMIT / 4 {
        return;
    }
    let predecessors = live::predecessors(body);
    let mut remaining = INITIALIZATION_WITNESS_LIMIT - body.blocks.len() * 4;
    let mut cache = std::collections::HashMap::new();
    for finding in findings {
        if finding.kind != FindingKind::Conflict {
            continue;
        }
        let Some(loan) = finding.loan else {
            continue;
        };
        let point = Point {
            block: finding.block,
            statement: finding.statement,
            span: finding.span,
        };
        let owner = *cache
            .entry(point)
            .or_insert_with(|| initializing_storage(body, point, &predecessors, &mut remaining));
        if let Some(owner) = owner
            && expired.contains(&(owner, loan))
        {
            // Verified MIR cannot form a safe reference to uninitialized storage.
            // A loan at its first store, with a matching prior storage end, is
            // from the previous lifetime. Reclassify the cause; retain the fact.
            finding.kind = FindingKind::DanglingReference;
            finding.owner = Some(owner);
        }
    }
}

trait Reporter {
    // Replaying stabilized inputs records findings without propagating state.
    const FOLLOW_EDGES: bool = false;

    fn finding(&mut self, point: Point, kind: FindingKind, loan: Option<LoanId>);
    fn gap(&mut self, point: Point, kind: GapKind);
    fn local_escape(&mut self, point: Point, loan: LoanId, _: LocalId) {
        self.finding(point, FindingKind::LocalEscape, Some(loan));
    }
    fn storage_expired(&mut self, point: Point, loan: Option<LoanId>, _: LocalId) {
        self.finding(point, FindingKind::DanglingReference, loan);
    }
    fn assumption(&mut self, _: crate::external::AssumptionId) {}
    fn access(&mut self, _: summary::Access) {}
    fn used(&mut self, _: Point, _: impl Iterator<Item = LoanId>) {}
    fn dropped(&mut self, _: Point, _: DropKind, _: impl Iterator<Item = LoanId>) {}
    fn exit(&mut self, _: ExitKind, _: &Context<'_>, _: flow::State) {}
}
struct Silent;
impl Reporter for Silent {
    const FOLLOW_EDGES: bool = true;

    fn finding(&mut self, _: Point, _: FindingKind, _: Option<LoanId>) {}
    fn gap(&mut self, _: Point, _: GapKind) {}
}
#[derive(Default)]
struct Recorder {
    findings: Vec<Finding>,
    gaps: Vec<Gap>,
    assumptions: BTreeSet<crate::external::AssumptionId>,
    seen_findings: HashSet<(Point, FindingKind, Option<LoanId>, Option<LocalId>)>,
    seen_gaps: HashSet<(Span, GapKind)>,
    uses: uses::UseSites,
}

impl Recorder {
    fn attach_witnesses(&mut self, context: &Context<'_>) {
        classify_expired_initializations(context.body, &mut self.findings);
        self.uses.annotate(context, &mut self.findings);
    }

    fn into_report(self, definition: hir::DefId, loans: Vec<Loan>) -> FunctionReport {
        let mut report = FunctionReport {
            definition,
            verdict: Verdict::Established,
            findings: self.findings,
            gaps: self.gaps,
            loans,
            assumptions: self.assumptions,
        };
        report.verdict = verdict(&report);
        report
    }

    fn record(
        &mut self,
        point: Point,
        kind: FindingKind,
        loan: Option<LoanId>,
        owner: Option<LocalId>,
    ) {
        if self.seen_findings.insert((point, kind, loan, owner)) {
            self.findings.push(Finding {
                kind,
                span: point.span,
                block: point.block,
                statement: point.statement,
                loan,
                owner,
                later_use: None,
                drop_use: None,
            });
        }
    }
}
impl Reporter for Recorder {
    fn used(&mut self, point: Point, loans: impl Iterator<Item = LoanId>) {
        self.uses.record(point, loans);
    }
    fn dropped(&mut self, point: Point, kind: DropKind, loans: impl Iterator<Item = LoanId>) {
        self.uses.dropped(point, kind, loans);
    }
    fn assumption(&mut self, assumption: crate::external::AssumptionId) {
        self.assumptions.insert(assumption);
    }
    fn finding(&mut self, point: Point, kind: FindingKind, loan: Option<LoanId>) {
        self.record(point, kind, loan, None);
    }
    fn local_escape(&mut self, point: Point, loan: LoanId, owner: LocalId) {
        self.record(point, FindingKind::LocalEscape, Some(loan), Some(owner));
    }
    fn storage_expired(&mut self, point: Point, loan: Option<LoanId>, owner: LocalId) {
        self.record(point, FindingKind::DanglingReference, loan, Some(owner));
    }
    fn gap(&mut self, point: Point, kind: GapKind) {
        if self.seen_gaps.insert((point.span, kind)) {
            self.gaps.push(Gap {
                kind,
                span: point.span,
            });
        }
    }
}

struct BlockInput {
    state: flow::State,
    weight: usize,
}

impl BlockInput {
    fn new(state: flow::State) -> Self {
        let weight = state.weight();
        Self { state, weight }
    }
}

fn solve(context: &Context<'_>, liveness: &live::Liveness) -> Option<Vec<Option<BlockInput>>> {
    let body = context.body;
    if body.blocks.len() > STATE_LIMIT {
        return None;
    }
    let mut inputs = Vec::new();
    inputs.resize_with(body.blocks.len(), || None);
    let initial = BlockInput::new(flow::State::initial(context));
    let mut retained = inputs.len().checked_add(initial.weight)?;
    if retained > STATE_LIMIT {
        return None;
    }
    inputs[body.entry.0 as usize] = Some(initial);
    // Reverse postorder processes forward predecessors before their joins.
    // Changed loop inputs still requeue their blocks until the state settles.
    let priority = |block: BlockId| (liveness.postorder[block.0 as usize], block);
    let mut queue = BinaryHeap::from([priority(body.entry)]);
    let mut queued = vec![false; body.blocks.len()];
    queued[body.entry.0 as usize] = true;
    let mut budget = WORK_LIMIT;
    let mut transfer = Transfer::new(context, liveness);
    while let Some((_, block)) = queue.pop() {
        queued[block.0 as usize] = false;
        let input = inputs[block.0 as usize].as_ref()?;
        budget = budget.checked_sub(input.weight + body.block(block).statements.len() + 1)?;
        let edges = transfer.block(block, input.state.clone(), &mut Silent);
        for (target, mut state) in edges {
            state.canonicalize();
            let incoming = BlockInput::new(state);
            budget = budget.checked_sub(incoming.weight)?;
            if !incoming.state.bounded() {
                return None;
            }
            let slot = &mut inputs[target.0 as usize];
            let before = slot.as_ref().map_or(0, |input| input.weight);
            let changed = merge_input(slot, incoming);
            let after = slot.as_ref()?.weight;
            retained = retained.checked_sub(before)?.checked_add(after)?;
            if retained > STATE_LIMIT {
                return None;
            }
            if changed && !queued[target.0 as usize] {
                queued[target.0 as usize] = true;
                queue.push(priority(target));
            }
        }
    }
    Some(inputs)
}

fn merge_input(input: &mut Option<BlockInput>, incoming: BlockInput) -> bool {
    match input {
        Some(previous) => {
            let changed = previous.state.merge(incoming.state);
            if changed {
                previous.weight = previous.state.weight();
            }
            changed
        }
        None => {
            *input = Some(incoming);
            true
        }
    }
}

fn replay(
    context: &Context<'_>,
    liveness: &live::Liveness,
    inputs: Vec<Option<BlockInput>>,
    recorder: &mut impl Reporter,
) {
    let mut transfer = Transfer::new(context, liveness);
    for (index, input) in inputs.into_iter().enumerate() {
        if let Some(input) = input {
            transfer.block(BlockId(index as u32), input.state, recorder);
        }
    }
}

struct Transfer<'a> {
    context: &'a Context<'a>,
    liveness: &'a live::Liveness,
    active: flow::ActiveLoans,
}

impl<'a> Transfer<'a> {
    fn new(context: &'a Context<'a>, liveness: &'a live::Liveness) -> Self {
        Self {
            context,
            liveness,
            active: flow::ActiveLoans::new(context.loans.len()),
        }
    }

    fn block<R: Reporter>(
        &mut self,
        id: BlockId,
        mut state: flow::State,
        reporter: &mut R,
    ) -> Vec<(BlockId, flow::State)> {
        let Self {
            context,
            liveness,
            active,
        } = self;
        let context = *context;
        let block = context.body.block(id);
        let before = &liveness.before[id.0 as usize];
        for (index, statement) in block.statements.iter().enumerate() {
            let point = Point::statement(id, index, statement);
            let loans = if matches!(
                statement.kind,
                StatementKind::RegistryStart(_)
                    | StatementKind::Argument(_)
                    | StatementKind::StorageLive(_)
                    | StatementKind::EnterScope(_)
                    | StatementKind::ExitScope(_)
            ) {
                None
            } else {
                active.collect(&state, &before[index], context);
                Some(&*active)
            };
            let mut evaluator = flow::Evaluator::new(context, reporter, point, loans);
            evaluator.statement(&statement.kind, &mut state);
        }
        let point = Point {
            block: id,
            statement: None,
            span: block.span,
        };
        let loans = if matches!(
            block.terminator,
            Terminator::Goto(_)
                | Terminator::Poll { .. }
                | Terminator::Return
                | Terminator::Resume(_)
                | Terminator::Abort
                | Terminator::Unreachable
        ) {
            None
        } else {
            active.collect(&state, before.last().expect("terminator liveness"), context);
            Some(&*active)
        };
        let mut evaluator = flow::Evaluator::new(context, reporter, point, loans);
        evaluator.terminator(&block.terminator, state)
    }
}
