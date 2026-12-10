use super::{BlockId, Context, STATE_LIMIT, Silent, Transfer, WORK_LIMIT, flow, live, retained};
use std::collections::BinaryHeap;

pub(super) struct BlockInput {
    pub state: flow::State,
    weight: usize,
}

impl BlockInput {
    fn new(state: flow::State) -> Self {
        let weight = state.weight();
        Self { state, weight }
    }

    fn update_retention(&self, retained: &mut retained::Retained, keep: bool) {
        self.state.update_retention(self.weight, retained, keep);
    }
}

pub(super) fn solve(
    context: &Context<'_>,
    liveness: &live::Liveness,
) -> Option<Vec<Option<BlockInput>>> {
    let body = context.body;
    let mut inputs = Inputs::new(body.blocks.len())?;
    inputs.join(body.entry, BlockInput::new(flow::State::initial(context)))?;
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
        let input = inputs.blocks[block.0 as usize].as_ref()?;
        budget = spend(
            budget,
            input.weight + body.block(block).statements.len() + 1,
        )?;
        for (target, mut state) in transfer.block(block, input.state.clone(), &mut Silent) {
            state.canonicalize();
            let incoming = BlockInput::new(state);
            budget = spend(budget, inputs.edge_work(target, &incoming))?;
            if !incoming.state.bounded() {
                trace_limit("value complexity", incoming.weight);
                return None;
            }
            if inputs.join(target, incoming)? && !queued[target.0 as usize] {
                queued[target.0 as usize] = true;
                queue.push(priority(target));
            }
        }
    }
    Some(inputs.blocks)
}

fn spend(remaining: usize, units: usize) -> Option<usize> {
    remaining.checked_sub(units).or_else(|| {
        trace_limit("work", WORK_LIMIT - remaining + units);
        None
    })
}

fn trace_limit(kind: &str, units: usize) {
    if crate::build_cache::trace() {
        eprintln!("cavo cache: MIR borrow forward {kind} limit at {units} units");
    }
}

struct Inputs {
    blocks: Vec<Option<BlockInput>>,
    logical: usize,
    shared: Option<retained::Retained>,
}

impl Inputs {
    fn new(count: usize) -> Option<Self> {
        if count > STATE_LIMIT {
            trace_limit("retained state", count);
            return None;
        }
        let mut blocks = Vec::new();
        blocks.resize_with(count, || None);
        Some(Self {
            blocks,
            logical: count,
            shared: None,
        })
    }

    fn edge_work(&self, target: BlockId, incoming: &BlockInput) -> usize {
        if self.blocks[target.0 as usize].is_some() {
            return incoming.weight;
        }
        // A first edge installs its state without merging slots. Weight and
        // complexity checks reuse the unchanged columns' cached results.
        // Transfers still charge the full input and retention tracks storage.
        incoming.weight - incoming.state.validated_slot_weight()
    }

    fn join(&mut self, target: BlockId, incoming: BlockInput) -> Option<bool> {
        let slot = &mut self.blocks[target.0 as usize];
        if let Some(retained) = &mut self.shared {
            if let Some(previous) = slot {
                previous.update_retention(retained, false);
            }
            let changed = merge_input(slot, incoming);
            slot.as_ref()?.update_retention(retained, true);
            if retained.units > STATE_LIMIT {
                trace_limit("retained state", retained.units);
                return None;
            }
            return Some(changed);
        }
        let before = slot.as_ref().map_or(0, |input| input.weight);
        let changed = merge_input(slot, incoming);
        self.logical = self
            .logical
            .checked_sub(before)?
            .checked_add(slot.as_ref()?.weight)?;
        // Logical weight is a cheap upper bound. Inspect shared allocations
        // only for a body that would otherwise reach the memory limit.
        if self.logical > STATE_LIMIT {
            self.shared = Some(self.measure()?);
        }
        Some(changed)
    }

    fn measure(&self) -> Option<retained::Retained> {
        let mut retained = retained::Retained::new(self.blocks.len());
        for input in self.blocks.iter().flatten() {
            input.update_retention(&mut retained, true);
            if retained.units > STATE_LIMIT {
                trace_limit("retained state", retained.units);
                return None;
            }
        }
        Some(retained)
    }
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
