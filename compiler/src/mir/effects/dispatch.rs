//! Conservative finite witness propagation for effect dispatch. Captured/mutable
//! aliases and unknown call results invalidate the closed witness set.
use super::*;
use crate::mir::{LocalKind, Place, Rvalue, StatementKind};

pub(in crate::mir) struct Witnesses {
    values: Vec<BTreeSet<u32>>,
    functions: Vec<BTreeSet<hir::DefId>>,
    addresses: Vec<Option<usize>>,
    unknown: Vec<bool>,
}

impl Witnesses {
    pub fn compute(body: &Body) -> Self {
        let mut result = Self {
            values: vec![BTreeSet::new(); body.locals.len()],
            functions: vec![BTreeSet::new(); body.locals.len()],
            addresses: address_roots(body),
            unknown: body
                .locals
                .iter()
                .map(|local| local.kind == LocalKind::Parameter)
                .collect(),
        };
        let mut copies = Vec::new();
        for block in &body.blocks {
            for statement in &block.statements {
                if let StatementKind::Assign { destination, value } = &statement.kind {
                    result.assignment(destination, value, &mut copies);
                }
            }
            if let Terminator::Call { destination, .. }
            | Terminator::DynCall { destination, .. }
            | Terminator::Spawn { destination, .. }
            | Terminator::IteratorNext { destination, .. }
            | Terminator::Checked { destination, .. } = &block.terminator
            {
                result.unknown[destination.local.0 as usize] = true;
            }
        }
        result.propagate(&copies);
        result
    }

    fn assignment(
        &mut self,
        destination: &Place,
        value: &Rvalue,
        copies: &mut Vec<(usize, usize)>,
    ) {
        let root = destination.local.0 as usize;
        let local = if destination.projection.is_empty() {
            root
        } else if destination.projection == [crate::mir::Projection::Deref]
            && let Some(local) = self.addresses[root]
        {
            local
        } else {
            self.unknown[root] = true;
            return;
        };
        match value {
            Rvalue::Use(Operand::Function { definition, .. }) => {
                self.functions[local].insert(*definition);
            }
            Rvalue::DynCoerce { vtable, .. } => {
                self.values[local].insert(*vtable);
            }
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place))
                if place.projection.is_empty() =>
            {
                copies.push((local, place.local.0 as usize))
            }
            Rvalue::AddressOf(_) if self.addresses[local].is_some() => {}
            Rvalue::AddressOf(place)
            | Rvalue::Borrow {
                mutable: true,
                place,
            } => {
                let root = place.local.0 as usize;
                self.unknown[self.addresses[root].unwrap_or(root)] = true;
            }
            _ => self.unknown[local] = true,
        }
    }

    fn propagate(&mut self, copies: &[(usize, usize)]) {
        let mut remaining = 200_000usize;
        loop {
            let mut changed = false;
            for &(to, from) in copies {
                if remaining == 0 {
                    self.unknown.fill(true);
                    return;
                }
                remaining -= 1;
                let unknown = self.unknown[from];
                changed |= unknown && !self.unknown[to];
                self.unknown[to] |= unknown;
                let before = self.values[to].len();
                let incoming = self.values[from].clone();
                self.values[to].extend(incoming);
                let before_functions = self.functions[to].len();
                let incoming_functions = self.functions[from].clone();
                self.functions[to].extend(incoming_functions);
                changed |= self.functions[to].len() != before_functions;
                if self.functions[to].len() > 128 {
                    self.unknown[to] = true;
                    self.functions[to].clear();
                }
                if self.values[to].len() > 128 {
                    self.unknown[to] = true;
                    self.values[to].clear();
                }
                changed |= self.values[to].len() != before;
            }
            if !changed {
                return;
            }
        }
    }

    pub fn targets(
        &self,
        receiver: &Operand,
        method: hir::DefId,
        hir: &hir::Program,
    ) -> Option<BTreeSet<hir::DefId>> {
        let (Operand::Copy(place) | Operand::Move(place)) = receiver else {
            return None;
        };
        if !place.projection.is_empty() || self.unknown[place.local.0 as usize] {
            return None;
        }
        let values = &self.values[place.local.0 as usize];
        if values.is_empty() {
            return None;
        }
        let mut targets = BTreeSet::new();
        for &vtable in values {
            let table = hir.vtables.get(vtable as usize)?;
            targets.insert(
                table
                    .slots
                    .iter()
                    .find(|slot| slot.declaration == method)?
                    .implementation,
            );
        }
        Some(targets)
    }

    pub fn function_targets(&self, operand: &Operand) -> Option<BTreeSet<hir::DefId>> {
        match operand {
            Operand::Function { definition, .. } => Some(BTreeSet::from([*definition])),
            Operand::Copy(place) | Operand::Move(place)
                if place.projection.is_empty() && !self.unknown[place.local.0 as usize] =>
            {
                let values = &self.functions[place.local.0 as usize];
                (!values.is_empty()).then(|| values.clone())
            }
            _ => None,
        }
    }
}

fn address_roots(body: &Body) -> Vec<Option<usize>> {
    let mut roots = vec![BTreeSet::new(); body.locals.len()];
    let mut unknown = vec![false; body.locals.len()];
    for block in &body.blocks {
        for statement in &block.statements {
            let StatementKind::Assign { destination, value } = &statement.kind else {
                continue;
            };
            let index = destination.local.0 as usize;
            if body.locals[index].kind != LocalKind::Address {
                continue;
            }
            if destination.projection.is_empty() {
                if let Rvalue::AddressOf(place) = value
                    && place.projection.is_empty()
                {
                    roots[index].insert(place.local.0 as usize);
                } else {
                    unknown[index] = true;
                }
            }
        }
    }
    roots
        .into_iter()
        .zip(unknown)
        .map(|(roots, unknown)| (!unknown && roots.len() == 1).then(|| *roots.first().unwrap()))
        .collect()
}

pub(super) fn scan_indirect(
    callee: &Operand,
    body: &Body,
    witnesses: &Witnesses,
    targets: &Targets<'_>,
    summary: &mut FunctionEffects,
    dependencies: &mut BTreeSet<EffectCall>,
) -> Result<(), InvariantError> {
    let Some(functions) = witnesses.function_targets(callee) else {
        callable_effects(callee, body, targets.hir, summary);
        return Ok(());
    };
    for definition in functions {
        super::scan_call(
            &Operand::Function {
                definition,
                ty: targets.hir.definitions[definition].ty,
            },
            targets,
            summary,
            dependencies,
        )?;
    }
    Ok(())
}

pub(super) fn callable_effects(
    callee: &Operand,
    body: &Body,
    hir: &hir::Program,
    summary: &mut FunctionEffects,
) {
    let ty = match callee {
        Operand::Function { ty, .. } => Some(*ty),
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            Some(body.locals[place.local].ty)
        }
        _ => None,
    };
    if let Some(ty) = ty.and_then(|ty| hir.types.callable(ty))
        && let crate::types::Ty::Function { effects, .. } = hir.types.get(ty)
    {
        summary
            .effects
            .include_bound(effects.row, &effects.upper, &hir.types);
        if !effects.bounded {
            summary.bounded = summary.bounded.max(Boundedness::Unknown);
        }
        // Fatal checks and ABI/runtime qualification are independent of a source
        // row. A row never authorizes removing either kind of check.
        summary.may_abort = true;
    } else {
        open_effects(summary);
    }
}

pub(super) fn open_effects(summary: &mut FunctionEffects) {
    // The callable type is checked, but has no row promise yet. All effects is
    // a sound upper bound; it is not an unknown/missing analysis result.
    summary.effects.extend(super::all_effects());
    summary.bounded = summary.bounded.max(Boundedness::Unknown);
    summary.may_abort = true;
}

pub(super) fn recursion_targets(body: &Body, hir: &hir::Program) -> BTreeSet<hir::DefId> {
    let witnesses = Witnesses::compute(body);
    body.blocks
        .iter()
        .flat_map(|block| match &block.terminator {
            Terminator::Call { callee, .. } => {
                witnesses.function_targets(callee).unwrap_or_default()
            }
            Terminator::DynCall {
                receiver,
                trait_method,
                ..
            } => witnesses
                .targets(receiver, *trait_method, hir)
                .unwrap_or_default(),
            _ => BTreeSet::new(),
        })
        .collect()
}
