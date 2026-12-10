use super::{memory::*, *};
use crate::{
    hir::{self, properties::Properties},
    layout,
    mir::*,
    source::SourceMap,
    symbol::Interner,
    tasks::availability::{Availability, Replay},
    types::{Ty, TyId},
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    sync::Arc,
};

pub(crate) mod editor;
mod flow;
mod frames;
mod numeric;
mod obligations;
mod operations;

#[derive(Debug)]
pub(crate) struct AnalysisError {
    pub message: String,
    pub span: Option<Span>,
}

impl AnalysisError {
    fn in_function(message: String, definition: &hir::Definition, symbols: &Interner) -> Self {
        Self {
            message: format!("{message} in `{}`", symbols.get(definition.name)),
            span: Some(definition.span),
        }
    }
}

impl From<String> for AnalysisError {
    fn from(message: String) -> Self {
        // Whole-program validation can fail outside any particular function.
        Self {
            message,
            span: None,
        }
    }
}

/// Owns the fresh report and keeps its exact inputs borrowed until task
/// analysis consumes it. Neither the report nor the inputs can change first.
pub(crate) struct BoundReport<'a> {
    mir: &'a Program,
    hir: &'a mut hir::Program,
    report: Report,
}

impl<'a> BoundReport<'a> {
    pub(crate) fn with_snapshot(mut self) -> Self {
        self.report.artifact = Some(source::artifact_key(self.mir, self.hir));
        self
    }

    pub(crate) fn into_task_input(
        self,
    ) -> Result<(&'a Program, &'a mut hir::Program, Report), String> {
        if !self.hir.tasks.scopes.is_empty() {
            self.report.verify_guards(self.mir, self.hir)?;
        }
        Ok((self.mir, self.hir, self.report))
    }
}

pub(crate) fn analyze<'a>(
    mir: &'a Program,
    hir: &'a mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    external: &[crate::external::SummaryReport],
) -> Result<BoundReport<'a>, AnalysisError> {
    let mut report = if needs_memory_analysis(hir) {
        memory_findings(mir, hir, symbols, sources, external)?
    } else {
        Report::default()
    };
    super::checks::collect(mir, hir, symbols, &mut report)?;
    report.validate()?;
    Ok(BoundReport { mir, hir, report })
}

fn needs_memory_analysis(hir: &hir::Program) -> bool {
    !(hir.contracts.predicates.is_empty()
        && hir.contracts.intrinsics.is_empty()
        && !hir
            .definitions
            .iter()
            .any(|d| d.kind == hir::DefinitionKind::Union)
        && !hir
            .contracts
            .signatures
            .values()
            .any(|signature| !signature.clauses.is_empty())
        && !hir
            .types
            .values()
            .iter()
            .any(|ty| matches!(ty, Ty::Pointer { .. }))
        && !hir.functions.iter().any(|body| {
            body.statements
                .iter()
                .any(|s| matches!(s.kind, hir::StmtKind::Assume(_)))
        }))
}

fn memory_findings(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    external: &[crate::external::SummaryReport],
) -> Result<Report, AnalysisError> {
    let properties = Properties::compute(hir);
    let dependencies = super::trust_dependencies(mir, hir, external, &properties, None)?;
    let memory = Memory::new(mir, hir, symbols, sources, &properties, dependencies, None);
    let mut report = Report::default();
    for body in &mir.functions {
        memory.check(body, &mut report, None)?;
    }
    report.dependencies = memory.dependencies;
    Ok(report)
}

struct Memory<'a> {
    hir: &'a hir::Program,
    symbols: &'a Interner,
    properties: &'a Properties,
    layouts: Arc<MemoryLayouts>,
    dependencies: BTreeMap<hir::DefId, BTreeSet<Trust>>,
    call_names: HashMap<Span, &'a str>,
    purity: RefCell<HashMap<hir::DefId, bool>>,
    has_unions: bool,
}

impl<'a> Memory<'a> {
    fn new(
        mir: &Program,
        hir: &'a mut hir::Program,
        symbols: &'a Interner,
        sources: &'a SourceMap,
        properties: &'a Properties,
        dependencies: BTreeMap<hir::DefId, BTreeSet<Trust>>,
        previous_layouts: Option<&Arc<MemoryLayouts>>,
    ) -> Self {
        let layouts = memory_layouts(mir, hir, symbols, sources, previous_layouts);
        let call_names = source_call_names(hir, sources);
        let has_unions = hir
            .definitions
            .iter()
            .any(|d| d.kind == hir::DefinitionKind::Union);
        Self {
            hir,
            symbols,
            properties,
            layouts,
            dependencies,
            call_names,
            purity: RefCell::default(),
            has_unions,
        }
    }

    fn pure(&self, id: hir::DefId) -> bool {
        *self
            .purity
            .borrow_mut()
            .entry(id)
            .or_insert_with(|| super::purity::eligible(self.hir, id))
    }

    fn check(
        &self,
        body: &Body,
        report: &mut Report,
        reads: Option<&RefCell<ReadKeys>>,
    ) -> Result<(), AnalysisError> {
        if !body_needs_memory_analysis(body, self.hir, self.properties, self.has_unions) {
            return Ok(());
        }
        let error = |message| body_error(self.hir, self.symbols, body, message);
        if body.locals.len().saturating_mul(body.blocks.len()) > 2_000_000 {
            return Err(error("contract state budget exceeded".into()));
        }
        let liveness = crate::mir::borrow::live::Liveness::compute(body, self.properties)
            .ok_or_else(|| error("contract liveness budget exceeded".into()))?;
        let mut offset = 0u64;
        let events = body
            .blocks
            .iter()
            .map(|block| {
                let start = offset;
                offset += block.statements.len() as u64 + 1;
                start
            })
            .collect::<Vec<_>>();
        let address_taken = numeric::address_taken(body);
        let context = Context {
            address_taken: &address_taken,
            body,
            hir: self.hir,
            symbols: self.symbols,
            properties: self.properties,
            events: &events,
            liveness: &liveness,
            memory: self,
            reads,
        };
        let inputs = solve(&context).map_err(error)?;
        collect(&context, &inputs, report).map_err(error)
    }
}

fn body_error(
    hir: &hir::Program,
    symbols: &Interner,
    body: &Body,
    message: String,
) -> AnalysisError {
    let mut error = AnalysisError::in_function(message, &hir.definitions[body.definition], symbols);
    if error.message.starts_with("contract state budget exceeded") {
        error.message.push_str(&format!(
            " ({} locals x {} blocks exceeds the 2,000,000 state-slot limit)",
            body.locals.len(),
            body.blocks.len()
        ));
    }
    error
}

fn body_needs_memory_analysis(
    body: &Body,
    hir: &hir::Program,
    properties: &Properties,
    has_unions: bool,
) -> bool {
    if has_unions {
        return true;
    }
    if body.locals.iter().any(|local| {
        matches!(hir.types.get(local.ty), Ty::Pointer { .. }) || properties.raw_pointers(local.ty)
    }) {
        return true;
    }
    for block in &body.blocks {
        if block
            .statements
            .iter()
            .any(|stmt| matches!(stmt.kind, StatementKind::Contract(_)))
        {
            return true;
        }
        if let Terminator::Call {
            callee: Operand::Function { definition, .. },
            ..
        } = &block.terminator
            && hir
                .contracts
                .intrinsics
                .get(definition)
                .is_some_and(|role| is_raw_memory_intrinsic(*role))
        {
            return true;
        }
    }
    false
}

fn is_raw_memory_intrinsic(role: Intrinsic) -> bool {
    matches!(
        role,
        Intrinsic::AsPtr
            | Intrinsic::SlicePtr
            | Intrinsic::AsMutPtr
            | Intrinsic::Read
            | Intrinsic::ReadUnaligned
            | Intrinsic::Take
            | Intrinsic::Initialize
            | Intrinsic::Replace
            | Intrinsic::Exchange
            | Intrinsic::WriteUnaligned
            | Intrinsic::Allocate
            | Intrinsic::Deallocate
            | Intrinsic::Offset
    )
}

fn source_call_names<'a>(hir: &hir::Program, sources: &'a SourceMap) -> HashMap<Span, &'a str> {
    let mut names = HashMap::new();
    for function in &hir.functions {
        for expression in &function.expressions {
            let hir::ExprKind::Call { callee, .. } = expression.kind else {
                continue;
            };
            let span = function.expressions[callee].span;
            if let Some(name) = sources
                .files()
                .get(span.file.0 as usize)
                .and_then(|file| file.text().get(span.start as usize..span.end as usize))
                .filter(|name| {
                    // Copy only a written identifier path into the title.
                    // Groups/comments use the declaration name as a safe fallback.
                    !name.is_empty()
                        && name
                            .bytes()
                            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b':'))
                })
            {
                names.insert(expression.span, name);
            }
        }
    }
    names
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Size {
    bytes: u64,
    alignment: u64,
}

struct Context<'a> {
    address_taken: &'a BTreeSet<LocalId>,
    liveness: &'a crate::mir::borrow::live::Liveness,
    body: &'a Body,
    hir: &'a hir::Program,
    symbols: &'a Interner,
    properties: &'a Properties,
    memory: &'a Memory<'a>,
    reads: Option<&'a RefCell<ReadKeys>>,
    events: &'a [u64],
}

#[derive(Default)]
struct ReadKeys {
    trust: BTreeSet<hir::DefId>,
    purity: BTreeSet<hir::DefId>,
    layouts: BTreeSet<TyId>,
    names: HashSet<Span>,
}

impl Context<'_> {
    fn trust(&self, id: hir::DefId) -> BTreeSet<Trust> {
        if let Some(reads) = self.reads {
            reads.borrow_mut().trust.insert(id);
        }
        self.memory
            .dependencies
            .get(&id)
            .cloned()
            .unwrap_or_default()
    }

    fn pure(&self, id: hir::DefId) -> bool {
        if let Some(reads) = self.reads {
            reads.borrow_mut().purity.insert(id);
        }
        self.memory.pure(id)
    }

    fn size(&self, ty: TyId) -> Option<Size> {
        if let Some(reads) = self.reads {
            reads.borrow_mut().layouts.insert(ty);
        }
        self.memory.layouts.sizes.get(&ty).copied()
    }

    fn call_name(&self, span: Span) -> Option<&str> {
        if let Some(reads) = self.reads {
            reads.borrow_mut().names.insert(span);
        }
        self.memory.call_names.get(&span).copied()
    }
}

struct MemoryLayouts {
    roots: Vec<TyId>,
    sizes: HashMap<TyId, Size>,
    reusable: bool,
}

fn memory_layouts(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    previous: Option<&Arc<MemoryLayouts>>,
) -> Arc<MemoryLayouts> {
    let mut types = std::collections::HashSet::new();
    for body in &mir.functions {
        for local in &body.locals {
            types.insert(local.ty);
            if let Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } = hir.types.get(local.ty)
            {
                types.insert(*inner);
            }
        }
    }
    let mut roots: Vec<_> = types.into_iter().collect();
    roots.sort_unstable();
    if let Some(previous) = previous.filter(|old| old.reusable && old.roots == roots) {
        return Arc::clone(previous);
    }
    let before = hir.types.interning_state();
    let mut layouts = MemoryLayouts {
        roots,
        sizes: HashMap::new(),
        reusable: false,
    };
    if let Ok(table) = layout::available(hir, symbols, sources, &layouts.roots) {
        layouts.sizes = layouts
            .roots
            .iter()
            .filter_map(|&ty| {
                let storage = table.get(ty)?;
                Some((
                    ty,
                    Size {
                        bytes: storage.size,
                        alignment: storage.alignment,
                    },
                ))
            })
            .collect();
        // Reusing a result cannot omit types or terms interned by layout/CTFE.
        layouts.reusable = hir.types.interning_state() == before;
    }
    Arc::new(layouts)
}

struct Engine<'a> {
    context: &'a Context<'a>,
    block: usize,
    statement: usize,
}

fn solve(context: &Context<'_>) -> Result<Vec<Option<State>>, String> {
    if context
        .body
        .locals
        .len()
        .saturating_mul(context.body.blocks.len())
        > 2_000_000
    {
        return Err("contract state budget exceeded".into());
    }
    let mut inputs = vec![None; context.body.blocks.len()];
    inputs[context.body.entry.0 as usize] = Some(State::new(context.body.locals.len()));
    let mut queue = VecDeque::from([context.body.entry.0 as usize]);
    let mut queued = vec![false; inputs.len()];
    queued[context.body.entry.0 as usize] = true;
    let mut budget = 2_000_000usize;
    while let Some(block) = queue.pop_front() {
        queued[block] = false;
        let Some(mut state) = inputs[block].clone() else {
            continue;
        };
        let data = &context.body.blocks[block];
        budget = budget
            .checked_sub(data.statements.len() + 1)
            .ok_or("contract analysis work budget exceeded")?;
        let mut engine = Engine {
            context,
            block,
            statement: 0,
        };
        for (index, statement) in data.statements.iter().enumerate() {
            engine.statement = index;
            engine.statement(&statement.kind, statement.span, &mut state);
        }
        engine.statement = data.statements.len();
        for (successor, mut state) in engine.edges(&data.terminator, state) {
            state.canonicalize();
            let target = successor.0 as usize;
            let changed = match &mut inputs[target] {
                Some(input) => input.merge(&state),
                slot => {
                    *slot = Some(state);
                    true
                }
            };
            if changed && !queued[target] {
                queued[target] = true;
                queue.push_back(target);
            }
        }
    }
    Ok(inputs)
}

fn collect(
    context: &Context<'_>,
    inputs: &[Option<State>],
    report: &mut Report,
) -> Result<(), String> {
    let mut frame = frames::Candidates::new(context);
    let availability = if frame.needs_availability() {
        Some(Availability::compute(context.body, frame.locals())?)
    } else {
        None
    };
    let mut available = availability.as_ref().map(Availability::replay);
    for (block, input) in inputs.iter().enumerate() {
        let Some(mut state) = input.clone() else {
            continue;
        };
        if let Some(available) = &mut available {
            available.enter(block);
        }
        let mut engine = Engine {
            context,
            block,
            statement: 0,
        };
        for (index, statement) in context.body.blocks[block].statements.iter().enumerate() {
            engine.statement = index;
            engine.collect_point(&state, report, &mut frame, available.as_ref())?;
            engine.statement(&statement.kind, statement.span, &mut state);
            if let Some(available) = &mut available {
                available.advance(&statement.kind);
            }
        }
        engine.statement = context.body.blocks[block].statements.len();
        engine.collect_point(&state, report, &mut frame, available.as_ref())?;
    }
    frame.finish(context.body.definition, report);
    Ok(())
}

impl Engine<'_> {
    fn collect_point(
        &self,
        state: &State,
        report: &mut Report,
        frame: &mut frames::Candidates,
        available: Option<&Replay<'_>>,
    ) -> Result<(), String> {
        if let Some(available) = available {
            frame.observe(
                &self.context.liveness.before[self.block][self.statement],
                available,
                state,
            );
        }
        let block = &self.context.body.blocks[self.block];
        if let Some(statement) = block.statements.get(self.statement) {
            self.statement_obligations(&statement.kind, statement.span, state, report)
        } else {
            self.exit_obligations(&block.terminator, block.span, state, report)
        }
    }

    fn basis(&self, span: Span) -> Basis {
        Basis {
            event: EventId(
                (u64::from(self.context.body.definition.0) << 32)
                    | (self.context.events[self.block] + self.statement as u64),
            ),
            span,
            trust: BTreeSet::new(),
        }
    }

    fn size(&self, ty: TyId) -> Option<Size> {
        self.context.size(ty)
    }

    fn operand_type(&self, operand: &Operand) -> TyId {
        match operand {
            Operand::Constant { ty, .. }
            | Operand::ConstTerm { ty, .. }
            | Operand::Function { ty, .. } => *ty,
            Operand::Copy(place) | Operand::Move(place) => self.place_type(place),
            Operand::Unit => TyId::VOID,
        }
    }

    fn place_type(&self, place: &Place) -> TyId {
        let local = self.context.body.local(place.local);
        let mut ty = local.ty;
        let mut variant = None;
        for (index, projection) in place.projection.iter().enumerate() {
            ty = match projection {
                Projection::Deref if local.kind == LocalKind::Address && index == 0 => ty,
                Projection::Deref => match self.context.hir.types.get(ty) {
                    Ty::Reference { inner, .. } | Ty::Pointer { inner, .. } => *inner,
                    _ => return TyId::ERROR,
                },
                Projection::Downcast(value) => {
                    variant = Some(*value);
                    ty
                }
                Projection::Field(field) => {
                    let fields = if let Some(variant) = variant.take() {
                        self.context.properties.variant_fields(ty, variant)
                    } else {
                        self.context.properties.fields(ty)
                    };
                    fields
                        .and_then(|fields| fields.get(*field as usize))
                        .copied()
                        .unwrap_or(TyId::ERROR)
                }
                Projection::Index(_) => match self.context.hir.types.get(ty) {
                    Ty::Array { inner, .. }
                    | Ty::SymbolicArray { inner, .. }
                    | Ty::Slice(inner) => *inner,
                    _ => return TyId::ERROR,
                },
            };
        }
        ty
    }
}
