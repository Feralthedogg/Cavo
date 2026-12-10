//! Resolve reference-producing callable applications with the same MIR
//! verifier used after monomorphization.
use super::*;
use crate::{
    diagnostic::Diagnostic,
    mir::references::{BodyReferences, DispatchTargets, ProgramReferences},
    mono,
};
use std::collections::BTreeMap;

#[derive(Debug, Default)]
pub(super) struct Diagnostics {
    pub bodies: BTreeSet<hir::DefId>,
    pub errors: Vec<Diagnostic>,
}

pub(super) fn check(
    mir: &Program,
    hir: &hir::Program,
    context: &mono::Context<'_>,
    report: &Report,
    references: Option<&ProgramReferences>,
) -> Diagnostics {
    let mut origins: BTreeSet<_> = mir
        .functions
        .iter()
        .zip(&report.functions)
        .filter(|(body, result)| rejected_callable_application(body, result, hir))
        .map(|(body, _)| body.definition)
        .collect();
    if origins.is_empty() {
        return Diagnostics::default();
    }
    include_callers(&mut origins, mir, hir, references);
    for result in &report.functions {
        if result.findings.is_empty() && result.gaps.is_empty() {
            origins.remove(&result.definition);
        }
    }
    let roots: Vec<_> = mono::default_roots(hir)
        .into_iter()
        .filter(|key| origins.contains(&key.definition))
        .collect();
    if roots.is_empty() {
        return Diagnostics::default();
    }
    let Some(concrete) = mono::analyze_borrow_roots(hir, &roots, context.external) else {
        return Diagnostics::default();
    };
    diagnosed_roots(roots, concrete, context)
}

fn diagnosed_roots(
    roots: Vec<mono::InstanceKey>,
    concrete: mono::BorrowInstances,
    context: &mono::Context<'_>,
) -> Diagnostics {
    let checked: BTreeSet<_> = concrete
        .report
        .functions
        .iter()
        .filter(|function| complete(function))
        .map(|function| function.definition)
        .collect();
    let bodies: BTreeSet<_> = roots
        .iter()
        .zip(&concrete.roots)
        .filter_map(|(source, instance)| checked.contains(instance).then_some(source.definition))
        .collect();
    let errors = concrete.report.diagnostics_for(
        &concrete.mir,
        context.symbols,
        context.sources,
        |function| function.verdict == Verdict::Rejected && checked.contains(&function.definition),
    );
    // An incomplete instance cannot turn a source rejection into success.
    // In a rejected program, complete instance diagnostics can still replace
    // their source counterparts independently of the other roots.
    if errors.is_empty()
        && (bodies.len() != roots.len()
            || concrete
                .report
                .functions
                .iter()
                .any(|f| f.verdict != Verdict::Established))
    {
        return Diagnostics::default();
    }
    Diagnostics { bodies, errors }
}

fn complete(function: &FunctionReport) -> bool {
    matches!(function.verdict, Verdict::Established | Verdict::Rejected)
        && function.gaps.is_empty()
        && function.assumptions.is_empty()
}

fn rejected_callable_application(body: &Body, result: &FunctionReport, hir: &hir::Program) -> bool {
    if result.findings.is_empty() || hir.modular.callable_owners.is_empty() {
        return false;
    }
    body.blocks.iter().any(|block| {
        let Terminator::Call {
            callee: Operand::Function { definition, .. },
            type_arguments,
            ..
        } = &block.terminator
        else {
            return false;
        };
        hir.modular.callable_owners.contains_key(definition)
            && result.gaps.iter().any(|gap| {
                gap.kind == GapKind::CallReferenceEffects
                    && gap.deferred_to_specialization
                    && gap.span == block.span
            })
            && hir.types.generic_arguments_concrete(type_arguments) == Ok(true)
    })
}

fn include_callers(
    affected: &mut BTreeSet<hir::DefId>,
    mir: &Program,
    hir: &hir::Program,
    references: Option<&ProgramReferences>,
) {
    let scanned;
    let dispatch = match references {
        Some(references) => &references.dispatch,
        None => {
            scanned = DispatchTargets::collect(hir);
            &scanned
        }
    };
    let mut callers = BTreeMap::<_, Vec<_>>::new();
    for (index, body) in mir.functions.iter().enumerate() {
        let scanned;
        let uses = match references {
            Some(references) => &references.bodies[index],
            None => {
                scanned = BodyReferences::collect(body);
                &scanned
            }
        };
        let mut dynamic = BTreeSet::new();
        dispatch.add_targets(&uses.dynamic_declarations, &mut dynamic);
        for &callee in uses.functions.union(&dynamic) {
            callers.entry(callee).or_default().push(body.definition);
        }
    }
    let mut pending: Vec<_> = affected.iter().copied().collect();
    while let Some(callee) = pending.pop() {
        if let Some(users) = callers.get(&callee) {
            pending.extend(
                users
                    .iter()
                    .copied()
                    .filter(|&caller| affected.insert(caller)),
            );
        }
    }
}
