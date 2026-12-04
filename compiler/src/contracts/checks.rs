//! Retained guards use the actual success and failure edges of executable checks.
//! Certificates are invalidated whenever their MIR/declaration snapshot changes.

use super::*;
use crate::arena::Access as _;
use crate::{
    hir,
    mir::{self, BlockId, LocalId, Operand, Place, Projection, Rvalue, Terminator},
    symbol::Interner,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn collect(
    mir: &mir::Program,
    hir: &hir::Program,
    symbols: &Interner,
    report: &mut Report,
) -> Result<(), String> {
    for body in &mir.functions {
        collect_body(body, hir, symbols, report)?;
    }
    Ok(())
}

pub(super) fn collect_body(
    body: &mir::Body,
    hir: &hir::Program,
    symbols: &Interner,
    report: &mut Report,
) -> Result<(), String> {
    let incoming = incoming(body)?;
    for (index, block) in body.blocks.iter().enumerate() {
        let Some(retained) = retained(block, hir) else {
            continue;
        };
        let check = BlockId(index as u32);
        immediate_edge(body, check, &retained, &incoming)?;
        let id = record_plan(body, check, &retained, report)?;
        let name = crate::external::interface::qualified(hir, symbols, body.definition);
        let operation = retained.operation;
        report.obligations.push(Obligation {
            key: source::obligation_key(&name, index, operation),
            span: block.span,
            operation: operation.into(),
            components: vec![Component {
                name: if retained.unwind {
                    "safe guard and panic edge"
                } else {
                    "safe guard and fatal failure edge"
                }
                .into(),
                assessment: Assessment::Guarded(id),
            }],
        });
    }
    Ok(())
}
fn record_plan(
    body: &mir::Body,
    check: BlockId,
    retained: &Retained,
    report: &mut Report,
) -> Result<GuardPlanId, String> {
    let Retained {
        success, failure, ..
    } = *retained;
    let dependencies = dependencies(check, &retained.locals);
    let plan = GuardPlan {
        definition: body.definition,
        checks: vec![GuardCheck {
            block: check,
            success,
            failure,
            dependencies: dependencies.clone(),
        }],
        pure: true,
        nosuspend: true,
        noalloc: true,
    };
    let id = GuardPlanId(report.guards.len() as u32);
    let certificate = plan.certify(
        id,
        success,
        &BTreeSet::from([check, success]),
        &dependencies,
    )?;
    report.guards.push(plan);
    report.certificates.push(certificate);
    Ok(id)
}

struct Retained {
    success: BlockId,
    failure: BlockId,
    locals: BTreeSet<LocalId>,
    operation: &'static str,
    unwind: bool,
}

fn retained(block: &mir::Block, hir: &hir::Program) -> Option<Retained> {
    let mut locals = BTreeSet::new();
    let (success, failure, operation, unwind) = match &block.terminator {
        Terminator::Checked {
            value,
            normal,
            trap,
            ..
        } => {
            let (operands, operation) = match value {
                Rvalue::Unary { operand, .. } => (vec![operand], "checked arithmetic"),
                Rvalue::Binary { left, right, .. } => (vec![left, right], "checked arithmetic"),
                Rvalue::IntegerCast { operand, .. } => {
                    (vec![operand], "checked integer conversion")
                }
                _ => return None,
            };
            for operand in operands {
                operand_dependencies(operand, &mut locals);
            }
            (*normal, *trap, operation, false)
        }
        Terminator::Bounds {
            base,
            index,
            normal,
            trap,
        } => {
            place_dependencies(base, &mut locals);
            locals.insert(*index);
            (*normal, *trap, "checked index bounds", false)
        }
        Terminator::Switch { condition, yes, no } if block.scalar_contract_guard => {
            operand_dependencies(condition, &mut locals);
            (*yes, *no, "scalar contract guard", false)
        }
        Terminator::Call {
            callee: Operand::Function { definition, .. },
            arguments,
            normal,
            panic,
            ..
        } => return retained_raw_call(hir, *definition, arguments, *normal, *panic),
        _ => return None,
    };
    Some(Retained {
        success,
        failure,
        locals,
        operation,
        unwind,
    })
}

fn retained_raw_call(
    hir: &hir::Program,
    definition: hir::DefId,
    arguments: &[Operand],
    success: BlockId,
    failure: BlockId,
) -> Option<Retained> {
    let (operation, unwind) = match hir.contracts.intrinsics.get(&definition)? {
        Intrinsic::SlicePtr => ("checked raw slice bounds", false),
        Intrinsic::Offset => ("checked raw offset multiplication", true),
        _ => return None,
    };
    let mut locals = BTreeSet::new();
    for operand in arguments {
        operand_dependencies(operand, &mut locals);
    }
    Some(Retained {
        success,
        failure,
        locals,
        operation,
        unwind,
    })
}

fn operand_dependencies(operand: &Operand, locals: &mut BTreeSet<LocalId>) {
    if let Operand::Copy(place) | Operand::Move(place) = operand {
        place_dependencies(place, locals);
    }
}

fn place_dependencies(place: &Place, locals: &mut BTreeSet<LocalId>) {
    locals.insert(place.local);
    locals.extend(place.projection.iter().filter_map(|step| match step {
        Projection::Index(index) => Some(*index),
        _ => None,
    }));
}

pub(super) fn verify(
    mir: &mir::Program,
    hir: &hir::Program,
    plans: &[GuardPlan],
    certificates: &[GuardUseCertificate],
) -> Result<(), String> {
    if plans.len() != certificates.len() {
        return Err("guard plan/certificate count mismatch".into());
    }
    let incoming: BTreeMap<_, _> = mir
        .functions
        .iter()
        .map(|body| Ok((body.definition, (body, incoming(body)?))))
        .collect::<Result<_, String>>()?;
    let mut verified = BTreeSet::new();
    for (index, certificate) in certificates.iter().enumerate() {
        if certificate.plan.0 as usize != index {
            return Err("guard certificates are duplicated or out of order".into());
        }
        let plan = plans
            .get_id(certificate.plan)
            .ok_or("invalid guard plan ID")?;
        let (body, predecessors) = incoming
            .get(&plan.definition)
            .ok_or("guard definition no longer has a MIR body")?;
        let check = verify_use(body, hir, predecessors, plan, certificate)?;
        if !verified.insert((body.definition, check)) {
            return Err("multiple guard plans describe the same MIR check".into());
        }
    }
    let expected = mir
        .functions
        .iter()
        .flat_map(|body| &body.blocks)
        .filter(|block| retained(block, hir).is_some())
        .count();
    if verified.len() != expected {
        return Err("a retained MIR check is missing its guard plan".into());
    }
    Ok(())
}

fn dependencies(block: BlockId, locals: &BTreeSet<LocalId>) -> BTreeMap<Dependency, u64> {
    locals
        .iter()
        .copied()
        .map(|local| (Dependency::Value(local), u64::from(block.0)))
        .collect()
}

fn incoming(body: &mir::Body) -> Result<Vec<BTreeSet<BlockId>>, String> {
    let mut incoming = vec![BTreeSet::new(); body.blocks.len()];
    for (index, block) in body.blocks.iter().enumerate() {
        for target in mir::borrow::successors(&block.terminator) {
            incoming
                .get_mut(target.0 as usize)
                .ok_or("guard CFG target is invalid")?
                .insert(BlockId(index as u32));
        }
    }
    Ok(incoming)
}

fn immediate_edge(
    body: &mir::Body,
    check: BlockId,
    retained: &Retained,
    incoming: &[BTreeSet<BlockId>],
) -> Result<(), String> {
    let Retained {
        success,
        failure,
        unwind,
        ..
    } = *retained;
    // These certificates describe entry to the immediate success block only.
    // A unique incoming edge excludes bypasses and any intervening mutation.
    if success == body.entry
        || success == failure
        || incoming.get(success.0 as usize) != Some(&BTreeSet::from([check]))
    {
        return Err("guard success edge does not dominate its immediate use".into());
    }
    let failure = body
        .blocks
        .get_id(failure)
        .ok_or("guard failure block is invalid")?;
    if failure.statements.is_empty() && matches!(failure.terminator, Terminator::Abort) {
        return Ok(());
    }
    if unwind
        && (failure.cleanup == Some(mir::ExitKind::Panic)
            || matches!(failure.terminator, Terminator::Resume(mir::ExitKind::Panic)))
    {
        return Ok(());
    }
    if !unwind {
        return Err("a retained contract guard does not abort immediately on failure".into());
    }
    Err("raw offset overflow does not enter its panic cleanup edge".into())
}

fn verify_use(
    body: &mir::Body,
    hir: &hir::Program,
    incoming: &[BTreeSet<BlockId>],
    plan: &GuardPlan,
    certificate: &GuardUseCertificate,
) -> Result<BlockId, String> {
    let [check] = plan.checks.as_slice() else {
        return Err("a retained check must have exactly one immediate guard".into());
    };
    let retained = body
        .blocks
        .get_id(check.block)
        .and_then(|block| retained(block, hir))
        .ok_or("guard certificate no longer describes a retained MIR check")?;
    let Retained {
        success, failure, ..
    } = retained;
    if success != check.success
        || failure != check.failure
        || certificate.use_block != success
        || dependencies(check.block, &retained.locals) != check.dependencies
        || certificate.dependencies != check.dependencies
    {
        return Err("guard edges, operands or dependency versions no longer match".into());
    }
    immediate_edge(body, check.block, &retained, incoming)?;
    plan.certify(
        certificate.plan,
        success,
        &BTreeSet::from([check.block, success]),
        &certificate.dependencies,
    )?;
    Ok(check.block)
}
