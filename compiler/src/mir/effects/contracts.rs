//! A declaration's effect promise does not authorize an unbounded contract body.
use super::*;
use crate::diagnostic::Diagnostic;

pub(crate) fn validate_contract_calls(
    hir: &hir::Program,
    effects: &Report,
    external: &[SummaryReport],
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for function in &hir.functions {
        for &id in &function.contract_calls {
            let expression = &function.expressions[id];
            let allowed = if let hir::ExprKind::Call { callee, .. } = expression.kind {
                direct_target(function, callee)
                    .is_some_and(|definition| contract_target(definition, hir, effects, external))
            } else {
                false
            };
            if !allowed {
                let label = "bounded execution without suspension, cancellation, panic or reentry is required";
                let help = "move this call outside the contract block, or use a bounded operation whose effects are established";
                let diagnostic = Diagnostic::error(
                    "E-CONTRACT-CONTROL",
                    "this call is not established to finish within the contract boundary",
                    expression.span,
                )
                .primary_label(label)
                .help(help);
                diagnostics.push(diagnostic);
            }
        }
    }
    diagnostics
}

fn direct_target(function: &hir::Function, mut id: hir::ExprId) -> Option<hir::DefId> {
    for _ in 0..256 {
        match function.expressions[id].kind {
            hir::ExprKind::Definition(definition) => return Some(definition),
            hir::ExprKind::Group(inner) => id = inner,
            _ => return None,
        }
    }
    None
}

fn contract_target(
    definition: hir::DefId,
    hir: &hir::Program,
    effects: &Report,
    external: &[SummaryReport],
) -> bool {
    // A contract predicate is a logical assertion, not a runtime invocation.
    // Calls in its arguments remain separate tracked operations.
    if matches!(
        hir.definitions[definition].kind,
        hir::DefinitionKind::Variant { .. } | hir::DefinitionKind::Contract
    ) {
        return true;
    }
    let mut summary = FunctionEffects::empty(definition);
    if let Some(&role) = hir.contracts.intrinsics.get(&definition) {
        intrinsic_effects(role, &mut summary);
    } else if let Some(actual) = effects.get(definition) {
        summary = actual.clone();
    } else if let Some(record) = external.iter().find(|record| record.function == definition) {
        if record.status != SummaryStatus::Assumed
            || !complete_external_effects(record)
            || record.effects.bounded != Some(true)
            || record.effects.no_callback != Some(true)
        {
            return false;
        }
        external_effects(record, &mut summary);
    } else {
        return false;
    }
    summary.bounded == Boundedness::Established
        && summary.unknown.is_empty()
        && summary.effects.is_disjoint(&BTreeSet::from([
            Effect::Poll,
            Effect::AsyncPreempt,
            Effect::Park,
            Effect::Cancel,
            Effect::Panic,
            Effect::Block,
            Effect::Thread,
            Effect::Ffi,
        ]))
}
