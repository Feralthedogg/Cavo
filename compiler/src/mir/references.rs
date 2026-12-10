//! Function and destructor references in one MIR body.

use super::{Body, Operand, Place, Rvalue, StatementKind, Terminator};
use crate::hir::{self, DefId};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct ProgramReferences {
    pub bodies: Vec<BodyReferences>,
    pub dispatch: DispatchTargets,
}

pub(crate) struct BodyReferences {
    pub functions: BTreeSet<DefId>,
    pub dynamic_declarations: BTreeSet<DefId>,
    drop_blocks: Vec<usize>,
}

impl BodyReferences {
    pub(crate) fn collect(body: &Body) -> Self {
        let mut drop_blocks = Vec::new();
        let (functions, dynamic_declarations) = scan(body, |index| drop_blocks.push(index));
        Self {
            functions,
            dynamic_declarations,
            drop_blocks,
        }
    }

    pub(crate) fn drop_places<'a>(
        &'a self,
        body: &'a Body,
    ) -> impl Iterator<Item = &'a Place> + 'a {
        self.drop_blocks.iter().map(|&index| {
            let Terminator::Drop { place, .. } = &body.blocks[index].terminator else {
                unreachable!("references must come from the current MIR body");
            };
            place
        })
    }
}

/// Keep each virtual implementation once, even when many bodies call it.
#[derive(Default)]
pub(crate) struct DispatchTargets(BTreeMap<DefId, Vec<DefId>>);

impl DispatchTargets {
    pub(crate) fn collect(hir: &hir::Program) -> Self {
        let mut methods = BTreeMap::<DefId, Vec<DefId>>::new();
        for slot in hir.vtables.iter().flat_map(|table| &table.slots) {
            methods
                .entry(slot.declaration)
                .or_default()
                .push(slot.implementation);
        }
        for targets in methods.values_mut() {
            targets.sort_unstable();
            targets.dedup();
        }
        Self(methods)
    }

    pub(crate) fn add_targets(
        &self,
        declarations: &BTreeSet<DefId>,
        targets: &mut BTreeSet<DefId>,
    ) {
        for declaration in declarations {
            if let Some(implementations) = self.0.get(declaration) {
                targets.extend(implementations);
            }
        }
    }
}

pub(super) fn calls(body: &Body, hir: &hir::Program) -> BTreeSet<DefId> {
    let (mut targets, dynamic) = scan(body, |_| {});
    if !dynamic.is_empty() {
        targets.extend(hir.vtables.iter().flat_map(|table| {
            table
                .slots
                .iter()
                .filter(|slot| dynamic.contains(&slot.declaration))
                .map(|slot| slot.implementation)
        }));
    }
    targets
}

fn scan(body: &Body, mut record_drop: impl FnMut(usize)) -> (BTreeSet<DefId>, BTreeSet<DefId>) {
    let mut targets = BTreeSet::new();
    let mut dynamic = BTreeSet::new();
    for (index, block) in body.blocks.iter().enumerate() {
        for statement in &block.statements {
            if let StatementKind::Assign { value, .. } = &statement.kind {
                value_targets(value, &mut targets);
            }
        }
        let arguments = match &block.terminator {
            Terminator::Call {
                callee, arguments, ..
            }
            | Terminator::Spawn {
                callee, arguments, ..
            } => {
                operand_target(callee, &mut targets);
                arguments
            }
            Terminator::DynCall {
                trait_method,
                arguments,
                ..
            } => {
                dynamic.insert(*trait_method);
                arguments
            }
            Terminator::Drop { .. } => {
                record_drop(index);
                continue;
            }
            _ => continue,
        };
        for argument in arguments {
            operand_target(argument, &mut targets);
        }
    }
    (targets, dynamic)
}

fn operand_target(operand: &Operand, targets: &mut BTreeSet<DefId>) {
    if let Operand::Function { definition, .. } = operand {
        targets.insert(*definition);
    }
}

fn value_targets(value: &Rvalue, targets: &mut BTreeSet<DefId>) {
    match value {
        Rvalue::Use(value)
        | Rvalue::Unary { operand: value, .. }
        | Rvalue::Repeat { value, .. }
        | Rvalue::RepeatConst { value, .. }
        | Rvalue::ArrayToSlice(value)
        | Rvalue::PointerToConst(value)
        | Rvalue::IntegerCast { operand: value, .. }
        | Rvalue::DynCoerce { value, .. } => operand_target(value, targets),
        Rvalue::Binary { left, right, .. } => {
            operand_target(left, targets);
            operand_target(right, targets);
        }
        Rvalue::Array(values) | Rvalue::Variant { fields: values, .. } => {
            for value in values {
                operand_target(value, targets);
            }
        }
        Rvalue::Record { fields, .. } => {
            for (_, value) in fields {
                operand_target(value, targets);
            }
        }
        _ => {}
    }
}
