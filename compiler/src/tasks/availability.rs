//! May-initialization of the locals a frame check actually needs. Save one
//! packed row per block and replay changes in a reusable row at each use site.
use crate::mir::*;
use std::collections::VecDeque;

const STATE_BYTES: usize = 2_000_000;
const WORK_LIMIT: usize = 2_000_000;

pub(crate) struct Availability {
    slots: Slots,
    inputs: Inputs,
}

impl Availability {
    pub(crate) fn compute(
        body: &Body,
        locals: impl IntoIterator<Item = usize>,
    ) -> Result<Self, String> {
        let slots = Slots::new(body.locals.len(), locals);
        let blocks = body.blocks.len();
        let words = blocks
            .checked_mul(slots.words)
            .filter(|&words| words <= STATE_BYTES / size_of::<u64>())
            .ok_or("task initialization budget exceeded")?;
        let mut inputs = Inputs {
            rows: vec![0; words],
            reachable: vec![false; blocks],
        };
        solve(body, &slots, &mut inputs)?;
        Ok(Self { slots, inputs })
    }

    pub(crate) fn replay(&self) -> Replay<'_> {
        Replay {
            inputs: &self.inputs,
            state: State::new(&self.slots),
            reachable: false,
        }
    }
}

pub(crate) struct Replay<'a> {
    inputs: &'a Inputs,
    state: State<'a>,
    reachable: bool,
}

impl Replay<'_> {
    pub(crate) fn enter(&mut self, block: usize) -> bool {
        self.reachable = self.inputs.reachable[block];
        if self.reachable {
            self.state.load(self.inputs, block);
        }
        self.reachable
    }

    pub(crate) fn contains(&self, local: usize) -> bool {
        self.reachable
            && self
                .state
                .slots
                .bit(local)
                .is_some_and(|(word, mask)| self.state.bits[word] & mask != 0)
    }

    pub(crate) fn advance(&mut self, statement: &StatementKind) {
        if self.reachable {
            self.state.statement(statement);
        }
    }
}

struct Slots {
    by_local: Vec<usize>,
    words: usize,
}

impl Slots {
    fn new(count: usize, locals: impl IntoIterator<Item = usize>) -> Self {
        let mut by_local = vec![usize::MAX; count];
        let mut tracked = 0;
        for local in locals {
            if by_local[local] == usize::MAX {
                by_local[local] = tracked;
                tracked += 1;
            }
        }
        Self {
            by_local,
            words: tracked.div_ceil(64),
        }
    }

    fn bit(&self, local: usize) -> Option<(usize, u64)> {
        let slot = self.by_local[local];
        (slot != usize::MAX).then(|| (slot / 64, 1 << (slot % 64)))
    }
}

struct Inputs {
    rows: Vec<u64>,
    reachable: Vec<bool>,
}

impl Inputs {
    fn join(&mut self, block: usize, incoming: &[u64]) -> bool {
        let width = incoming.len();
        let start = block * width;
        let mut changed = !std::mem::replace(&mut self.reachable[block], true);
        for (word, &other) in self.rows[start..start + width].iter_mut().zip(incoming) {
            changed |= (*word | other) != *word;
            *word |= other;
        }
        changed
    }
}

fn solve(body: &Body, slots: &Slots, inputs: &mut Inputs) -> Result<(), String> {
    let entry = body.entry.0 as usize;
    inputs.reachable[entry] = true;
    let mut queue = VecDeque::from([entry]);
    let mut queued = vec![false; body.blocks.len()];
    queued[entry] = true;
    let mut state = State::new(slots);
    let mut success = State::new(slots);
    let mut budget = WORK_LIMIT;
    while let Some(index) = queue.pop_front() {
        queued[index] = false;
        let block = &body.blocks[index];
        let targets = crate::mir::borrow::successors(&block.terminator);
        let work = (block.statements.len() + targets.len() + 2).saturating_mul(slots.words.max(1));
        budget = budget
            .checked_sub(work)
            .ok_or("task initialization work budget exceeded")?;
        state.load(inputs, index);
        for statement in &block.statements {
            state.statement(&statement.kind);
        }
        let initialized = state.outcome(&block.terminator);
        if let Some((destination, _)) = initialized {
            success.bits.copy_from_slice(&state.bits);
            success.initialize(destination);
        }
        for target in targets {
            let output = if initialized.is_some_and(|(_, normal)| normal == target) {
                &success.bits
            } else {
                &state.bits
            };
            let target = target.0 as usize;
            if inputs.join(target, output) && !queued[target] {
                queued[target] = true;
                queue.push_back(target);
            }
        }
    }
    Ok(())
}

struct State<'a> {
    slots: &'a Slots,
    bits: Vec<u64>,
}

impl<'a> State<'a> {
    fn new(slots: &'a Slots) -> Self {
        Self {
            slots,
            bits: vec![0; slots.words],
        }
    }

    fn load(&mut self, inputs: &Inputs, block: usize) {
        let width = self.bits.len();
        let start = block * width;
        self.bits
            .copy_from_slice(&inputs.rows[start..start + width]);
    }

    fn set(&mut self, local: LocalId, initialized: bool) {
        if let Some((word, mask)) = self.slots.bit(local.0 as usize) {
            if initialized {
                self.bits[word] |= mask;
            } else {
                self.bits[word] &= !mask;
            }
        }
    }

    fn initialize(&mut self, destination: &Place) {
        if destination.projection.contains(&Projection::Deref) {
            // Without an alias proof, any tracked local may be initialized.
            self.bits.fill(u64::MAX);
        } else {
            self.set(destination.local, true);
        }
    }

    fn operand(&mut self, value: &Operand) {
        if let Operand::Move(place) = value
            && place.projection.is_empty()
        {
            self.set(place.local, false);
        }
    }

    fn value(&mut self, value: &Rvalue) {
        match value {
            Rvalue::Use(value)
            | Rvalue::Unary { operand: value, .. }
            | Rvalue::Repeat { value, .. }
            | Rvalue::RepeatConst { value, .. }
            | Rvalue::ArrayToSlice(value)
            | Rvalue::PointerToConst(value)
            | Rvalue::IntegerCast { operand: value, .. }
            | Rvalue::DynCoerce { value, .. } => self.operand(value),
            Rvalue::Binary { left, right, .. } => {
                self.operand(left);
                self.operand(right);
            }
            Rvalue::Array(values) | Rvalue::Variant { fields: values, .. } => {
                for value in values {
                    self.operand(value);
                }
            }
            Rvalue::Record { fields, .. } => {
                for (_, value) in fields {
                    self.operand(value);
                }
            }
            _ => {}
        }
    }

    fn statement(&mut self, statement: &StatementKind) {
        match statement {
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                self.set(*local, false);
            }
            StatementKind::Argument(local) | StatementKind::RegistryStart(local) => {
                self.set(*local, true);
            }
            StatementKind::Assign { destination, value } => {
                self.value(value);
                self.initialize(destination);
            }
            StatementKind::IteratorStart { iterator, value } => {
                self.operand(value);
                self.set(*iterator, true);
            }
            _ => {}
        }
    }

    fn outcome<'b>(&mut self, exit: &'b Terminator) -> Option<(&'b Place, BlockId)> {
        match exit {
            Terminator::Call {
                callee,
                arguments,
                destination,
                normal,
                ..
            }
            | Terminator::Spawn {
                callee,
                arguments,
                destination,
                normal,
                ..
            }
            | Terminator::DynCall {
                receiver: callee,
                arguments,
                destination,
                normal,
                ..
            } => {
                self.operand(callee);
                for arg in arguments {
                    self.operand(arg);
                }
                Some((destination, *normal))
            }
            Terminator::Checked {
                value,
                destination,
                normal,
                ..
            } => {
                self.value(value);
                Some((destination, *normal))
            }
            Terminator::IteratorNext {
                destination, some, ..
            } => Some((destination, *some)),
            Terminator::Drop { place, .. } if place.projection.is_empty() => {
                self.set(place.local, false);
                None
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        hir,
        source::{FileId, Span},
        types::TyId,
    };

    fn span() -> Span {
        Span::new(FileId(0), 0, 0)
    }

    fn block(terminator: Terminator, statements: Vec<StatementKind>) -> Block {
        Block {
            statements: statements
                .into_iter()
                .map(|kind| Statement { kind, span: span() })
                .collect(),
            terminator,
            span: span(),
            cleanup: None,
            scalar_contract_guard: false,
        }
    }

    fn body(locals: usize, blocks: Vec<Block>) -> Body {
        Body {
            definition: hir::DefId(0),
            result: TyId::VOID,
            locals: (0..locals)
                .map(|_| Local {
                    ty: TyId::BOOL,
                    kind: LocalKind::Source,
                    scope: ScopeId(0),
                    name: None,
                    span: span(),
                })
                .collect(),
            scopes: Vec::new(),
            blocks,
            entry: BlockId(0),
            return_local: LocalId(0),
        }
    }

    #[test]
    fn projected_rows_preserve_moves_success_edges_and_joins() {
        let source = LocalId(130);
        let destination = LocalId(262);
        let call = Terminator::Call {
            callee: Operand::Unit,
            type_arguments: Vec::new(),
            arguments: vec![Operand::Move(Place::local(source))],
            parameter_types: Vec::new(),
            destination: Place::local(destination),
            normal: BlockId(1),
            panic: BlockId(2),
            cancel: BlockId(3),
        };
        let body = body(
            300,
            vec![
                block(call, vec![StatementKind::Argument(source)]),
                block(Terminator::Goto(BlockId(4)), Vec::new()),
                block(Terminator::Goto(BlockId(4)), Vec::new()),
                block(Terminator::Goto(BlockId(4)), Vec::new()),
                block(Terminator::Return, Vec::new()),
                block(
                    Terminator::Goto(BlockId(4)),
                    vec![StatementKind::Argument(source)],
                ),
            ],
        );
        let state = Availability::compute(&body, [130, 262]).unwrap();
        assert_eq!(state.inputs.rows.len(), body.blocks.len());
        let mut replay = state.replay();
        for (index, initialized) in [(1, true), (2, false), (3, false), (4, true)] {
            assert!(replay.enter(index));
            assert!(
                !replay.contains(130),
                "move is consumed on every call outcome"
            );
            assert_eq!(replay.contains(262), initialized);
        }
        assert!(!replay.enter(5));
        assert!(!replay.contains(262));
    }

    #[test]
    fn replay_does_not_allocate_for_irrelevant_locals_or_points() {
        let tracked = LocalId(799);
        let mut statements = vec![StatementKind::Argument(tracked)];
        for _ in 0..1_500 {
            statements.push(StatementKind::StorageLive(LocalId(1)));
            statements.push(StatementKind::StorageDead(LocalId(1)));
        }
        let body = body(800, vec![block(Terminator::Return, statements)]);
        assert!(body.locals.len() * body.blocks[0].statements.len() > STATE_BYTES);
        let state = Availability::compute(&body, [799]).unwrap();
        assert_eq!(state.inputs.rows.len(), 1);
        let mut replay = state.replay();
        assert!(replay.enter(0));
        for statement in &body.blocks[0].statements {
            replay.advance(&statement.kind);
        }
        assert!(replay.contains(799));
        assert!(!replay.contains(1));
        replay.advance(&StatementKind::StorageDead(tracked));
        assert!(!replay.contains(799));
    }

    #[test]
    fn indirect_writes_and_partial_moves_keep_initialization_conservative() {
        let body = body(100, vec![block(Terminator::Return, Vec::new())]);
        let state = Availability::compute(&body, 30..100).unwrap();
        assert_eq!(state.inputs.rows.len(), 2);
        let mut replay = state.replay();
        assert!(replay.enter(0));
        let tracked = Place::local(LocalId(99));
        replay.advance(&StatementKind::Assign {
            destination: Place::local(LocalId(0)).project(Projection::Deref),
            value: Rvalue::Use(Operand::Unit),
        });
        assert!(replay.contains(30) && replay.contains(99));
        replay.advance(&StatementKind::Assign {
            destination: Place::local(LocalId(0)),
            value: Rvalue::Use(Operand::Move(tracked.clone().project(Projection::Field(0)))),
        });
        assert!(replay.contains(99));
        replay.advance(&StatementKind::Assign {
            destination: Place::local(LocalId(0)),
            value: Rvalue::Use(Operand::Move(tracked)),
        });
        assert!(!replay.contains(99) && replay.contains(30));
    }
}
