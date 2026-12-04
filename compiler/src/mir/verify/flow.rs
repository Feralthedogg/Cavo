use super::*;
use std::{
    collections::{BTreeMap, VecDeque},
    ops::{Index, IndexMut},
};

mod obligations;
mod paths;
mod sites;
mod transfer;
pub(super) use obligations::check_generic_drops;
use paths::Paths;
use sites::{Site, Sites};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Init {
    No,
    Yes,
    Maybe,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    registries: Slots<Registry>,
    live: Slots<bool>,
    init: Slots<Init>,
    obligation_live: Slots<bool>,
    moves: Slots<Option<MoveCause>>,
    captures: Slots<Option<usize>>,
    predicates: Slots<Option<usize>>,
    scopes: Vec<ScopeId>,
    bounds: HashSet<(Place, LocalId)>,
    variants: HashSet<usize>,
}

/// Absent slots have the column's semantic default, not an unknown fact. Writes
/// may temporarily store that default; inputs are canonicalized before equality
/// or retention accounting so dead temporaries cannot accumulate across blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Slots<T> {
    values: BTreeMap<usize, T>,
    default: T,
}
impl<T: Copy + Eq> Slots<T> {
    fn new(default: T) -> Self {
        Self {
            values: BTreeMap::new(),
            default,
        }
    }
    fn canonicalize(&mut self) {
        self.values.retain(|_, value| *value != self.default);
    }
    fn merge(&mut self, other: Self, join: impl Fn(T, T) -> T) -> bool {
        for &index in other.values.keys() {
            self.values.entry(index).or_insert(self.default);
        }
        let mut changed = false;
        self.values.retain(|index, old| {
            let merged = join(*old, other[*index]);
            changed |= *old != merged;
            *old = merged;
            merged != self.default
        });
        changed
    }
}
impl<T> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        self.values.get(&index).unwrap_or(&self.default)
    }
}
impl<T: Copy> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        self.values.entry(index).or_insert(self.default)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Registry {
    Closed,
    Empty,
    MayOwn,
    Drained,
    Inconsistent,
}

impl MoveCause {
    fn join(left: Option<Self>, right: Option<Self>) -> Option<Self> {
        match (left, right) {
            (Some(left), Some(right)) => Some(Self {
                span: if span_key(left.span) <= span_key(right.span) {
                    left.span
                } else {
                    right.span
                },
                certainty: if left.certainty == MoveCertainty::Definite
                    && right.certainty == MoveCertainty::Definite
                {
                    MoveCertainty::Definite
                } else {
                    MoveCertainty::Possible
                },
            }),
            (Some(cause), None) | (None, Some(cause)) => Some(Self {
                certainty: MoveCertainty::Possible,
                ..cause
            }),
            (None, None) => None,
        }
    }
}

impl Registry {
    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if matches!(
            (self, other),
            (Self::Empty, Self::MayOwn) | (Self::MayOwn, Self::Empty)
        ) {
            Self::MayOwn
        } else {
            Self::Inconsistent
        }
    }
}

impl State {
    fn new() -> Self {
        Self {
            registries: Slots::new(Registry::Closed),
            live: Slots::new(false),
            init: Slots::new(Init::No),
            obligation_live: Slots::new(false),
            moves: Slots::new(None),
            captures: Slots::new(None),
            predicates: Slots::new(None),
            scopes: Vec::new(),
            bounds: HashSet::new(),
            variants: HashSet::new(),
        }
    }
    fn merge(&mut self, other: Self) -> Result<bool, InvariantError> {
        require(
            self.scopes == other.scopes,
            "inconsistent scope stack at CFG join",
        )?;
        require(
            self.live == other.live,
            "inconsistent storage lifetime at CFG join",
        )?;
        let mut changed = false;
        changed |= self.registries.merge(other.registries, Registry::join);
        changed |= self.init.merge(
            other.init,
            |old, new| if old == new { new } else { Init::Maybe },
        );
        changed |= self
            .obligation_live
            .merge(other.obligation_live, |old, new| old || new);
        // A definite cause must hold on both paths, even when both are Init::No:
        // one path can be moved while the other was never initialized. Evidence
        // never changes the initialization lattice; strong writes clear it.
        changed |= self.moves.merge(other.moves, MoveCause::join);
        changed |= self
            .captures
            .merge(other.captures, |a, b| if a == b { a } else { None });
        changed |= self
            .predicates
            .merge(other.predicates, |a, b| if a == b { a } else { None });
        let before = self.bounds.len() + self.variants.len();
        self.bounds.retain(|fact| other.bounds.contains(fact));
        self.variants.retain(|fact| other.variants.contains(fact));
        Ok(changed || before != self.bounds.len() + self.variants.len())
    }
    fn forget_guards(&mut self) {
        self.bounds.clear();
        self.variants.clear();
        self.predicates.values.clear();
    }
    fn canonicalize(&mut self) {
        self.registries.canonicalize();
        self.live.canonicalize();
        self.init.canonicalize();
        self.obligation_live.canonicalize();
        self.moves.canonicalize();
        self.captures.canonicalize();
        self.predicates.canonicalize();
    }
    fn units(&self) -> usize {
        1 + self.scopes.len()
            + self.live.values.len()
            + self.obligation_live.values.len()
            + self.variants.len()
            + 2 * (self.registries.values.len()
                + self.init.values.len()
                + self.moves.values.len()
                + self.captures.values.len()
                + self.predicates.values.len()
                + self.bounds.len())
    }
}

fn span_key(span: Span) -> (crate::source::FileId, u32, u32) {
    (span.file, span.start, span.end)
}

#[derive(Clone, Debug)]
struct Access {
    node: Option<usize>,
    indexed: bool,
    borrowed: bool,
    protected: bool,
    tags: Vec<usize>,
}
impl Access {
    fn owned(node: usize) -> Self {
        Self {
            node: Some(node),
            indexed: false,
            borrowed: false,
            protected: false,
            tags: Vec::new(),
        }
    }
}

type Edges = Vec<(BlockId, State)>;
struct Worklist {
    inputs: Vec<Option<State>>,
    queue: VecDeque<BlockId>,
    queued: Vec<bool>,
    remaining: usize,
    retained: usize,
    joins: Vec<bool>,
}
impl Worklist {
    fn new(body: &Body) -> Self {
        let mut inputs = vec![None; body.blocks.len()];
        inputs[body.entry.0 as usize] = Some(State::new());
        let mut queued = vec![false; body.blocks.len()];
        queued[body.entry.0 as usize] = true;
        Self {
            inputs,
            queue: VecDeque::from([body.entry]),
            queued,
            remaining: WORK_LIMIT,
            retained: 1,
            joins: join_points(body),
        }
    }
    fn charge(&mut self, cost: usize) -> Result<(), InvariantError> {
        self.remaining = self
            .remaining
            .checked_sub(cost)
            .ok_or_else(|| InvariantError::resource_limit("work"))?;
        Ok(())
    }
    fn input(&mut self, id: BlockId) -> Result<State, InvariantError> {
        let index = id.0 as usize;
        self.queued[index] = false;
        if self.joins[index] {
            self.charge(
                self.inputs[index]
                    .as_ref()
                    .expect("queued join state")
                    .units(),
            )?;
            return Ok(self.inputs[index]
                .as_ref()
                .expect("queued join state")
                .clone());
        }
        // A sole predecessor supplies the complete next input. Consuming it
        // avoids retaining every straight-line prefix of a growing function.
        // Joins (including the entry's implicit predecessor) retain the lattice
        // state so loop convergence and all incoming-path checks are unchanged.
        let state = self.inputs[index].take().expect("queued state");
        self.retained -= state.units();
        Ok(state)
    }
    fn push(
        &mut self,
        body: &Body,
        target: BlockId,
        mut state: State,
    ) -> Result<(), InvariantError> {
        let block = body.block(target);
        if matches!(block.terminator, Terminator::Abort) && block.statements.is_empty() {
            return Ok(());
        }
        state.canonicalize();
        let index = target.0 as usize;
        self.charge(1 + self.inputs[index].as_ref().map_or(0, State::units) + state.units())?;
        let changed = if let Some(previous) = &mut self.inputs[index] {
            let before = previous.units();
            let changed = previous.merge(state)?;
            self.retained = self.retained - before + previous.units();
            changed
        } else {
            self.retained = self.retained.saturating_add(state.units());
            self.inputs[index] = Some(state);
            true
        };
        if self.retained > STATE_LIMIT {
            return Err(InvariantError::resource_limit("state"));
        }
        if changed && !self.queued[index] {
            self.queued[index] = true;
            self.queue.push_back(target);
        }
        Ok(())
    }
}

fn join_points(body: &Body) -> Vec<bool> {
    let mut predecessors = vec![0u8; body.blocks.len()];
    predecessors[body.entry.0 as usize] = 1;
    for block in &body.blocks {
        for target in crate::mir::borrow::successors(&block.terminator) {
            let count = &mut predecessors[target.0 as usize];
            *count = count.saturating_add(1);
        }
    }
    predecessors.into_iter().map(|count| count > 1).collect()
}

struct Flow<'a, 'p> {
    verifier: &'a Verifier<'p>,
    paths: Paths,
    sites: Sites<'p>,
    source_span: Span,
    dropped_params: std::collections::BTreeSet<u32>,
}
impl Verifier<'_> {
    pub(super) fn flow(&self) -> Result<std::collections::BTreeSet<u32>, InvariantError> {
        Flow {
            verifier: self,
            paths: Paths::build(
                self.body,
                self.properties,
                !self.program.obligations.required.is_empty(),
            )?,
            sites: Sites::build(self.body),
            source_span: self.source.body.span,
            dropped_params: std::collections::BTreeSet::new(),
        }
        .run()
        .map_err(|error| error.at(self.source.body.span))
    }
}

impl Flow<'_, '_> {
    fn run(mut self) -> Result<std::collections::BTreeSet<u32>, InvariantError> {
        let body = self.verifier.body;
        let mut work = Worklist::new(body);
        let path_cost = self.paths.max_root_width();
        let projection_cost = self
            .sites
            .captures
            .iter()
            .map(|place| place.projection.len())
            .max()
            .unwrap_or(1)
            .max(1);
        let mut rejected = None;
        while let Some(id) = work.queue.pop_front() {
            let block = body.block(id);
            let mut state = work.input(id)?;
            let cost = state
                .units()
                .saturating_add(path_cost)
                .saturating_mul(block.statements.len() + 1)
                .saturating_mul(projection_cost)
                .saturating_add(1);
            work.charge(cost)?;
            let edges = match self.transfer(id, block, &mut state) {
                Ok(edges) => edges,
                Err(error) if error.user_code().is_some() => {
                    // Rejection is sticky and an invalid operation contributes
                    // no successors. Finish other reaching paths so a first
                    // visited path cannot masquerade as a definite move.
                    if rejected.as_ref().is_none_or(|(block, _)| *block == id) {
                        rejected = Some((id, error.context(format!("bb{}", id.0))));
                    }
                    continue;
                }
                Err(error) => return Err(error.context(format!("bb{}", id.0))),
            };
            work.charge(edges.iter().map(|(_, state)| state.units()).sum())?;
            for (target, state) in edges {
                work.push(body, target, state)?;
            }
        }
        match rejected {
            Some((_, error)) => Err(error),
            None => Ok(self.dropped_params),
        }
    }

    fn guards(&self, place: &Place, state: &State) -> Result<(), InvariantError> {
        if !place
            .projection
            .iter()
            .any(|projection| matches!(projection, Projection::Index(_) | Projection::Downcast(_)))
        {
            return Ok(());
        }
        let mut base = Place {
            local: place.local,
            projection: Vec::with_capacity(place.projection.len()),
        };
        for projection in &place.projection {
            match projection {
                Projection::Index(element) => require(
                    state.bounds.contains(&(base.clone(), *element)),
                    "indexed access has no current dominating bounds check",
                )?,
                Projection::Downcast(variant) => {
                    let established = self
                        .sites
                        .test(&base, *variant)
                        .is_some_and(|test| state.variants.contains(&test));
                    require(
                        established,
                        "variant projection has no current dominating discriminant check",
                    )?;
                }
                _ => {}
            }
            base.projection.push(*projection);
        }
        Ok(())
    }

    fn access(&self, place: &Place, state: &State, depth: usize) -> Result<Access, InvariantError> {
        require(depth < 64, "place capture cycle or depth limit exceeded")?;
        if depth == 0 {
            self.guards(place, state)?;
        }
        let root = place.local.0 as usize;
        require(state.live[root], "access to dead local storage")?;
        let mut access = Access::owned(self.paths.roots[root]);
        for (index, projection) in place.projection.iter().enumerate() {
            if *projection == Projection::Deref
                && index == 0
                && self.verifier.body.local(place.local).kind == LocalKind::Address
            {
                require(
                    self.paths.initialized(self.paths.roots[root], state),
                    "uninitialized internal address",
                )?;
                let capture = state.captures[root].ok_or_else(|| {
                    InvariantError::new(
                        "internal address has no current established capture".into(),
                    )
                })?;
                let mut captured = self.sites.captures[capture].clone();
                captured
                    .projection
                    .extend_from_slice(&place.projection[1..]);
                return self.access(&captured, state, depth + 1);
            }
            self.project(&mut access, *projection, state)?;
        }
        Ok(access)
    }

    fn project(
        &self,
        access: &mut Access,
        projection: Projection,
        state: &State,
    ) -> Result<(), InvariantError> {
        match projection {
            Projection::Deref => {
                if let Some(node) = access.node {
                    self.initialized(
                        node,
                        state,
                        "dereference of an uninitialized or moved value",
                    )?;
                }
                access.node = None;
                access.indexed = false;
                access.borrowed = true;
            }
            Projection::Field(field) => {
                if let Some(node) = access.node {
                    access.protected |= self.paths.protected(node);
                    if !access.indexed {
                        access.node = Some(self.paths.field(node, field)?);
                    }
                }
            }
            Projection::Downcast(variant) => {
                if let Some(node) = access.node {
                    require(
                        !access.indexed,
                        "indexed enum projections require a captured reference",
                    )?;
                    self.initialized_tag(node, state)?;
                    access.protected |= self.paths.protected(node);
                    access.tags.push(node);
                    access.node = Some(self.paths.variant(node, variant)?);
                }
            }
            Projection::Index(index) => {
                let index = index.0 as usize;
                require(
                    state.live[index] && self.paths.initialized(self.paths.roots[index], state),
                    "index uses an uninitialized or dead local",
                )?;
                access.indexed = true;
            }
        }
        Ok(())
    }

    fn read(&self, place: &Place, state: &State) -> Result<Access, InvariantError> {
        let access = self.access(place, state, 0)?;
        if let Some(node) = access.node {
            self.initialized(node, state, "read of an uninitialized or moved value")?;
        }
        Ok(access)
    }
    fn read_tag(&self, place: &Place, state: &State) -> Result<(), InvariantError> {
        let access = self.access(place, state, 0)?;
        if let Some(node) = access.node {
            self.initialized_tag(node, state)?;
        }
        Ok(())
    }
    fn initialized(&self, node: usize, state: &State, message: &str) -> Result<(), InvariantError> {
        if self.paths.initialized(node, state) {
            Ok(())
        } else {
            Err(InvariantError::unavailable(
                message,
                self.paths.moved_at(node, state),
            ))
        }
    }
    fn initialized_tag(&self, node: usize, state: &State) -> Result<(), InvariantError> {
        if self.paths.tag_initialized(node, state) {
            Ok(())
        } else {
            Err(InvariantError::unavailable(
                "read of an uninitialized or moved variant tag",
                self.paths.tag_move(node, state),
            ))
        }
    }
    fn consume(&self, operand: &Operand, state: &mut State) -> Result<(), InvariantError> {
        match operand {
            Operand::Copy(place) => {
                self.read(place, state)?;
            }
            Operand::Move(place) => {
                let access = self.read(place, state)?;
                require(
                    !access.protected,
                    "move would partially invalidate a value with user Drop",
                )?;
                if !self
                    .verifier
                    .properties
                    .get(self.verifier.place(place)?)
                    .copy
                {
                    require(
                        !access.borrowed && access.node.is_some() && !access.indexed,
                        "non-Copy move requires direct owned storage",
                    )?;
                }
                self.invalidate_captures(&access, state);
                self.paths.set(&access, state, Init::No);
                self.paths.moved(&access, state, self.source_span);
            }
            Operand::Constant { .. }
            | Operand::ConstTerm { .. }
            | Operand::Function { .. }
            | Operand::Unit => {}
        }
        Ok(())
    }

    fn evaluate(&self, value: &Rvalue, state: &mut State) -> Result<(), InvariantError> {
        match value {
            Rvalue::Use(operand)
            | Rvalue::Unary { operand, .. }
            | Rvalue::Repeat { value: operand, .. }
            | Rvalue::RepeatConst { value: operand, .. }
            | Rvalue::ArrayToSlice(operand)
            | Rvalue::PointerToConst(operand)
            | Rvalue::IntegerCast { operand, .. }
            | Rvalue::DynCoerce { value: operand, .. } => self.consume(operand, state)?,
            Rvalue::Binary { left, right, .. } => {
                self.consume(left, state)?;
                self.consume(right, state)?;
            }
            Rvalue::Borrow {
                place,
                mutable: true,
            } => {
                self.read(place, state)?;
                self.restore_obligation_live(place.local, state);
            }
            Rvalue::Borrow {
                place,
                mutable: false,
            }
            | Rvalue::Length(place) => {
                self.read(place, state)?;
            }
            Rvalue::AddressOf(place) => {
                self.access(place, state, 0)?;
                self.restore_obligation_live(place.local, state);
            }
            Rvalue::IsVariant { place, .. } => self.read_tag(place, state)?,
            Rvalue::Array(values) | Rvalue::Variant { fields: values, .. } => {
                for value in values {
                    self.consume(value, state)?;
                }
            }
            Rvalue::Record { fields, .. } => {
                for (_, value) in fields {
                    self.consume(value, state)?;
                }
            }
        }
        Ok(())
    }

    fn initialize(&self, destination: &Place, state: &mut State) -> Result<(), InvariantError> {
        let access = self.access(destination, state, 0)?;
        if let Some(node) = access.node
            && self
                .verifier
                .properties
                .get(self.verifier.place(destination)?)
                .may_drop
        {
            require(
                !self.paths.may_live(node, state),
                "assignment overwrites an initialized value requiring Drop",
            )?;
        }
        self.paths.set(&access, state, Init::Yes);
        Ok(())
    }

    fn invalidate_captures(&self, written: &Access, state: &mut State) {
        let invalid: Vec<_> = state
            .captures
            .values
            .iter()
            .filter_map(|(&local, capture)| {
                let capture = capture.as_ref()?;
                let access = self.access(self.sites.captures[*capture], state, 1).ok()?;
                let affected = if let Some(written) = written.node.filter(|_| !written.indexed) {
                    access
                        .tags
                        .iter()
                        .any(|&tag| self.paths.contains_tag(written, tag))
                } else {
                    !access.tags.is_empty() || guarded(self.sites.captures[*capture])
                };
                affected.then_some(local)
            })
            .collect();
        for local in invalid {
            state.captures[local] = None;
        }
    }

    fn invalidate_write(&self, destination: &Place, fresh: bool, state: &mut State) {
        state.bounds.clear();
        let indirect = destination.projection.contains(&Projection::Deref);
        let keep = |id: &usize| {
            let place = self.sites.tests[*id].place;
            !indirect
                && place.local != destination.local
                && !place
                    .projection
                    .contains(&Projection::Index(destination.local))
                && (fresh || !place.projection.contains(&Projection::Deref))
        };
        state.variants.retain(keep);
        for predicate in state.predicates.values.values_mut() {
            if predicate.is_some_and(|id| !keep(&id)) {
                *predicate = None;
            }
        }
    }
}

fn guarded(place: &Place) -> bool {
    place
        .projection
        .iter()
        .any(|projection| matches!(projection, Projection::Downcast(_)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absent_initialization_is_no_and_does_not_erase_a_missing_path() {
        let mut left = Slots::new(Init::No);
        let mut right = Slots::new(Init::No);
        right[7] = Init::Yes;
        assert!(left.merge(right, |a, b| if a == b { a } else { Init::Maybe }));
        assert_eq!(left[7], Init::Maybe);
        assert_eq!(left[8], Init::No);
        assert!(!left.merge(Slots::new(Init::No), |a, b| if a == b {
            a
        } else {
            Init::Maybe
        }));
        left[7] = Init::No;
        left.canonicalize();
        assert!(left.values.is_empty());
    }

    #[test]
    fn sparse_move_witnesses_keep_definite_and_possible_paths_distinct() {
        let span = Span::new(crate::source::FileId(0), 4, 8);
        let moved = MoveCause {
            span,
            certainty: MoveCertainty::Definite,
        };
        let mut state = State::new();
        state.moves[2] = Some(moved);
        let same = state.clone();
        assert!(!state.merge(same).unwrap());
        assert_eq!(state.moves[2].unwrap().certainty, MoveCertainty::Definite);
        assert!(state.merge(State::new()).unwrap());
        assert_eq!(state.moves[2].unwrap().certainty, MoveCertainty::Possible);
    }

    #[test]
    fn verifier_limits_are_source_diagnostics_and_do_not_claim_unsafety() {
        let span = Span::new(crate::source::FileId(0), 4, 8);
        let error = InvariantError::resource_limit("state")
            .at(span)
            .context("function #99: bb88".into());
        let diagnostic = error.user_diagnostic(span).unwrap();
        assert_eq!(diagnostic.code, "E-FRONTEND-LIMIT");
        assert!(!diagnostic.message.contains("function #"));
        assert_eq!(diagnostic.primary, span);
        assert!(!diagnostic.helps.is_empty());
    }
}
