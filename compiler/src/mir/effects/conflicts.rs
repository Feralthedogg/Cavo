use super::*;
use crate::{diagnostic::Diagnostic, modular::Contract, types::TypeContext};
use std::collections::BTreeMap;

pub(super) fn collect(
    mir: &Program,
    targets: &Targets<'_>,
    summaries: &[FunctionEffects],
) -> Result<BTreeMap<hir::DefId, Diagnostic>, InvariantError> {
    let hir = targets.hir;
    let mut conflicts = BTreeMap::new();
    for (&definition, uses) in &hir.modular.effect_alias_uses {
        let Some(index) = targets.bodies.get(definition.0 as usize).copied().flatten() else {
            continue;
        };
        let Some(contract) = hir.modular.functions.get(&definition) else {
            continue;
        };
        let actual = &summaries[index].effects;
        if actual.refines(contract.row, &contract.upper, &hir.types) {
            continue;
        }
        let body = &mir.functions[index];
        let source = offending_call(body, targets, summaries, contract)?;
        let (span, actual) = source
            .as_ref()
            .map(|(span, effects)| (*span, effects))
            .unwrap_or((contract.span, actual));
        let mut diagnostic = Diagnostic::error(
            "E-EFFECT-REFINE",
            "implementation exceeds its declared effect bound",
            span,
        );
        if source.is_some() {
            diagnostic =
                diagnostic.primary_label("this call requires effects outside the declared bound");
        }
        for site in uses.iter().take(4) {
            diagnostic = diagnostic
                .label(site.reference, "effect alias used in the declared bound")
                .label(site.declaration, "effect alias declared here");
        }
        conflicts.insert(
            definition,
            explain(diagnostic, actual, contract, &hir.types),
        );
    }
    Ok(conflicts)
}

fn offending_call(
    body: &Body,
    targets: &Targets<'_>,
    summaries: &[FunctionEffects],
    contract: &Contract,
) -> Result<Option<(Span, Effects)>, InvariantError> {
    let reachable = reachable_blocks(body.entry, &cfg_edges(body)?)?;
    let witnesses = dispatch::Witnesses::compute(body);
    for (block, reachable) in body.blocks.iter().zip(reachable) {
        if !reachable
            || !matches!(
                block.terminator,
                Terminator::Call { .. } | Terminator::DynCall { .. }
            )
        {
            continue;
        }
        // Use the same dispatch and substitution as the effect fixed point.
        // Replay only for a rejected declaration, so accepted bodies carry no
        // per-operation diagnostic state.
        let mut summary = FunctionEffects::empty(body.definition);
        let mut dependencies = BTreeSet::new();
        scan_invocation(
            body,
            &block.terminator,
            &witnesses,
            targets,
            &mut summary,
            &mut dependencies,
        )?;
        for index in dependencies {
            summary.include(&summaries[index]);
        }
        if !summary
            .effects
            .refines(contract.row, &contract.upper, &targets.hir.types)
        {
            return Ok(Some((block.span, summary.effects)));
        }
    }
    Ok(None)
}

fn explain(
    diagnostic: Diagnostic,
    actual: &Effects,
    contract: &Contract,
    types: &TypeContext,
) -> Diagnostic {
    let diagnostic = diagnostic.note(format!(
        "resolved upper bound: @effects({})",
        effect_names(contract.upper.iter())
    ));
    let outside = effect_names(actual.difference(&contract.upper));
    if !outside.is_empty() {
        return diagnostic.note(format!("effects exceeding the bound: {outside}"));
    }
    if let Some(row) = contract.row {
        let fixed = types.resolved_effect_row(row).fixed;
        let outside = effect_names(actual.fixed().difference(&fixed));
        if !outside.is_empty() {
            return diagnostic.note(format!("fixed effects outside the declared row: {outside}"));
        }
    }
    diagnostic.note("a symbolic effect does not refine the declared row")
}

fn effect_names<'a>(effects: impl IntoIterator<Item = &'a Effect>) -> String {
    effects
        .into_iter()
        .map(|effect| effect.name())
        .collect::<Vec<_>>()
        .join(", ")
}
