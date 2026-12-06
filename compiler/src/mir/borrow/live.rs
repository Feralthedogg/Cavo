use super::*;
mod locals;
pub(crate) use locals::Live;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Use {
    Access,
    Drop,
}
pub(crate) struct Liveness {
    pub before: Vec<Vec<Live>>,
    pub(super) postorder: Vec<usize>,
}

impl Liveness {
    pub fn compute(body: &Body, properties: &Structural) -> Option<Self> {
        let mut budget = WORK_LIMIT;
        let (queue, postorder) = postorder(body);
        let inputs = solve(body, properties, queue, &mut budget)?;
        let before = snapshots(body, properties, &inputs, &mut budget)?;
        Some(Self { before, postorder })
    }
}

fn solve(
    body: &Body,
    properties: &Structural,
    mut queue: VecDeque<usize>,
    budget: &mut usize,
) -> Option<Vec<Live>> {
    let predecessors = predecessors(body);
    let mut inputs = vec![Live::default(); body.blocks.len()];
    let mut queued = vec![true; body.blocks.len()];
    let mut retained = body.blocks.len();
    while let Some(index) = queue.pop_front() {
        queued[index] = false;
        let incoming: usize = body.blocks[index]
            .terminator
            .successors()
            .map(|target| inputs[target.0 as usize].len() + 1)
            .sum();
        *budget = budget.checked_sub(incoming + 1)?;
        let mut live = terminator(body, index, &inputs, properties);
        for statement in body.blocks[index].statements.iter().rev() {
            *budget = budget.checked_sub(live.len() + 1)?;
            statement_before(&statement.kind, &mut live);
        }
        if live != inputs[index] {
            retained = retained - inputs[index].len() + live.len();
            if retained > STATE_LIMIT {
                return None;
            }
            inputs[index] = live;
            enqueue(&predecessors[index], &mut queue, &mut queued);
        }
    }
    Some(inputs)
}

fn snapshots(
    body: &Body,
    properties: &Structural,
    inputs: &[Live],
    budget: &mut usize,
) -> Option<Vec<Vec<Live>>> {
    // Charge all logical entries per point, including input maps during
    // replay. Sharing a map does not relax the state or work limit.
    let mut retained = inputs.iter().map(|input| input.len() + 1).sum::<usize>();
    let mut before = Vec::with_capacity(body.blocks.len());
    for (index, block) in body.blocks.iter().enumerate() {
        *budget = budget.checked_sub(block.statements.len() + 1)?;
        let mut live = terminator(body, index, inputs, properties);
        retained = retained.checked_add(block.statements.len() + 1 + live.len())?;
        if retained > STATE_LIMIT {
            return None;
        }
        let mut points = vec![Live::default(); block.statements.len() + 1];
        points[block.statements.len()] = live.clone();
        for (index, statement) in block.statements.iter().enumerate().rev() {
            *budget = budget.checked_sub(live.len() + 1)?;
            statement_before(&statement.kind, &mut live);
            retained = retained.checked_add(live.len())?;
            if retained > STATE_LIMIT {
                return None;
            }
            points[index] = live.clone();
        }
        before.push(points);
    }
    Some(before)
}

fn postorder(body: &Body) -> (VecDeque<usize>, Vec<usize>) {
    let mut seen = vec![false; body.blocks.len()];
    let mut order = VecDeque::with_capacity(body.blocks.len());
    let mut positions = vec![0; body.blocks.len()];
    let mut stack = Vec::new();
    for root in std::iter::once(body.entry.0 as usize).chain(0..body.blocks.len()) {
        if seen[root] {
            continue;
        }
        stack.push((root, false));
        while let Some((index, expanded)) = stack.pop() {
            if expanded {
                positions[index] = order.len();
                order.push_back(index);
                continue;
            }
            if seen[index] {
                continue;
            }
            seen[index] = true;
            stack.push((index, true));
            for target in body.blocks[index].terminator.successors().rev() {
                if !seen[target.0 as usize] {
                    stack.push((target.0 as usize, false));
                }
            }
        }
    }
    (order, positions)
}

fn enqueue(predecessors: &[usize], queue: &mut VecDeque<usize>, queued: &mut [bool]) {
    for &predecessor in predecessors {
        if !queued[predecessor] {
            queued[predecessor] = true;
            queue.push_back(predecessor);
        }
    }
}

pub(super) fn predecessors(body: &Body) -> Vec<Vec<usize>> {
    let mut incoming = vec![Vec::new(); body.blocks.len()];
    for (index, block) in body.blocks.iter().enumerate() {
        for successor in block.terminator.successors() {
            incoming[successor.0 as usize].push(index);
        }
    }
    incoming
}

fn terminator(body: &Body, index: usize, inputs: &[Live], properties: &Structural) -> Live {
    let exit = &body.blocks[index].terminator;
    let mut live = Live::default();
    for successor in exit.successors() {
        let mut edge = inputs[successor.0 as usize].clone();
        kill_result(exit, successor, &mut edge);
        live.merge(edge);
    }
    match exit {
        Terminator::Switch { condition, .. } => operand_uses(condition, &mut live),
        Terminator::IteratorNext {
            iterator,
            destination,
            ..
        } => {
            live.include(iterator.0 as usize, Use::Access);
            address_uses(destination, &mut live);
        }
        Terminator::Call {
            callee,
            arguments,
            destination,
            ..
        }
        | Terminator::Spawn {
            callee,
            arguments,
            destination,
            ..
        }
        | Terminator::DynCall {
            receiver: callee,
            arguments,
            destination,
            ..
        } => {
            call_uses(callee, arguments, destination, &mut live);
        }
        Terminator::Checked {
            value, destination, ..
        } => {
            rvalue_uses(value, &mut live);
            address_uses(destination, &mut live);
        }
        Terminator::Bounds { base, index, .. } => {
            address_uses(base, &mut live);
            live.include(index.0 as usize, Use::Access);
        }
        Terminator::Drop { place, .. } => drop_uses(place, body, properties, &mut live),
        Terminator::Return => {
            live.include(body.return_local.0 as usize, Use::Access);
        }
        Terminator::TaskDrain { registry, .. } => {
            live.include(registry.0 as usize, Use::Access);
        }
        _ => {}
    }
    live
}

fn call_uses(callee: &Operand, arguments: &[Operand], destination: &Place, live: &mut Live) {
    operand_uses(callee, live);
    for argument in arguments {
        operand_uses(argument, live);
    }
    address_uses(destination, live);
}

fn drop_uses(place: &Place, body: &Body, properties: &Structural, live: &mut Live) {
    address_uses(place, live);
    if properties.get(body.local(place.local).ty).may_drop {
        live.include(place.local.0 as usize, Use::Drop);
    }
}

fn kill_result(exit: &Terminator, successor: BlockId, live: &mut Live) {
    match exit {
        Terminator::IteratorNext {
            destination,
            some: normal,
            ..
        }
        | Terminator::Call {
            destination,
            normal,
            ..
        }
        | Terminator::Spawn {
            destination,
            normal,
            ..
        }
        | Terminator::DynCall {
            destination,
            normal,
            ..
        }
        | Terminator::Checked {
            destination,
            normal,
            ..
        } if *normal == successor => kill(destination, live),
        _ => {}
    }
}

fn kill(place: &Place, live: &mut Live) {
    if place.projection.is_empty() {
        live.remove(&(place.local.0 as usize));
    }
}

fn statement_before(statement: &StatementKind, live: &mut Live) {
    match statement {
        StatementKind::EndDeferCapture(local) => {
            live.include(local.0 as usize, Use::Access);
        }
        StatementKind::RegistryStart(local) => {
            live.remove(&(local.0 as usize));
        }
        StatementKind::Contract(contract) => {
            for argument in &contract.atom.arguments {
                operand_uses(argument, live);
            }
        }
        StatementKind::StorageLive(local)
        | StatementKind::StorageDead(local)
        | StatementKind::Argument(local) => {
            live.remove(&(local.0 as usize));
        }
        StatementKind::IteratorStart { iterator, value } => {
            live.remove(&(iterator.0 as usize));
            operand_uses(value, live);
        }
        StatementKind::Assign { destination, value } => {
            kill(destination, live);
            address_uses(destination, live);
            rvalue_uses(value, live);
        }
        StatementKind::EnterScope(_) | StatementKind::ExitScope(_) => {}
    }
}

fn operand_uses(operand: &Operand, live: &mut Live) {
    if let Operand::Copy(place) | Operand::Move(place) = operand {
        live.include(place.local.0 as usize, Use::Access);
        address_uses(place, live);
    }
}

fn address_uses(place: &Place, live: &mut Live) {
    for projection in &place.projection {
        match projection {
            Projection::Deref => {
                live.include(place.local.0 as usize, Use::Access);
            }
            Projection::Index(index) => {
                live.include(index.0 as usize, Use::Access);
            }
            Projection::Field(_) | Projection::Downcast(_) => {}
        }
    }
}

fn rvalue_uses(value: &Rvalue, live: &mut Live) {
    match value {
        Rvalue::Use(value)
        | Rvalue::Unary { operand: value, .. }
        | Rvalue::Repeat { value, .. }
        | Rvalue::RepeatConst { value, .. }
        | Rvalue::DynCoerce { value, .. }
        | Rvalue::ArrayToSlice(value)
        | Rvalue::PointerToConst(value)
        | Rvalue::IntegerCast { operand: value, .. } => operand_uses(value, live),
        Rvalue::Binary { left, right, .. } => {
            operand_uses(left, live);
            operand_uses(right, live);
        }
        Rvalue::Borrow { place, .. } => {
            live.include(place.local.0 as usize, Use::Access);
            address_uses(place, live);
        }
        Rvalue::AddressOf(place) | Rvalue::Length(place) | Rvalue::IsVariant { place, .. } => {
            address_uses(place, live)
        }
        Rvalue::Array(values) | Rvalue::Variant { fields: values, .. } => {
            for value in values {
                operand_uses(value, live);
            }
        }
        Rvalue::Record { fields, .. } => {
            for (_, value) in fields {
                operand_uses(value, live);
            }
        }
    }
}
