use super::{Reports, Reuse, milliseconds, pipeline::Pipeline};
use crate::{
    contracts,
    diagnostic::{self, Diagnostic},
    hir, mir,
    source::SourceMap,
    symbol::Interner,
    tasks,
};
use std::time::Instant;

pub(super) struct Cache {
    modular: crate::modular::Refinements,
    contracts: contracts::editor::Cache,
    tasks: tasks::editor::Cache,
}

pub(super) fn check(
    pipeline: &Pipeline,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    checks: &Reports,
    previous: Option<(&Cache, &Reuse)>,
) -> Result<(Cache, Vec<Diagnostic>), super::AnalysisError> {
    let mir = &pipeline.mir;
    let start = Instant::now();
    let (modular, refinements, shared) = check_modular(pipeline, hir, checks, previous);
    let modular_ms = milliseconds(start.elapsed());
    let start = Instant::now();
    let contract_properties = pipeline.reusable_properties(hir);
    let contracts = contracts::editor::analyze(
        mir,
        hir,
        symbols,
        sources,
        previous.map(|(old, reuse)| (&old.contracts, reuse)),
        contract_properties,
        &pipeline.references,
    )
    .map_err(super::analysis::contract_error)?;
    let contract_ms = milliseconds(start.elapsed());
    let start = Instant::now();
    let task_properties = pipeline.reusable_properties(hir);
    let (tasks, frames, task_checks) = tasks::editor::analyze(
        mir,
        hir,
        symbols,
        &checks.effects.functions,
        &contracts.permissions,
        previous.map(|(old, reuse)| (&old.tasks, reuse)),
        task_properties.map(|properties| &**properties),
    )
    .map_err(super::analysis::task_error)?;
    let task_ms = milliseconds(start.elapsed());
    trace(
        &contracts,
        task_checks,
        [modular_ms, contract_ms, task_ms],
        [
            shared,
            contract_properties.is_some(),
            task_properties.is_some(),
        ],
    );
    let mut output = modular.diagnostics;
    output.extend(frames);
    for entry in contracts.diagnostics {
        diagnostic::report(&mut output, entry);
    }
    super::analysis::finish_diagnostics(
        &mut output,
        &checks.effects,
        checks
            .borrows
            .diagnostics(mir, symbols, sources)
            .into_iter()
            .chain(mir::effects::validate_contract_calls(
                hir,
                &checks.effects,
                &[],
            )),
    );
    Ok((
        Cache {
            modular: refinements,
            contracts: contracts.cache,
            tasks,
        },
        output,
    ))
}

fn check_modular(
    pipeline: &Pipeline,
    hir: &mut hir::Program,
    checks: &Reports,
    previous: Option<(&Cache, &Reuse)>,
) -> (crate::modular::Report, crate::modular::Refinements, bool) {
    let shared = pipeline.reusable_properties(hir);
    let fresh;
    let properties = match shared {
        Some(properties) => properties,
        None => {
            fresh = pipeline.compute_analysis_properties(hir);
            fresh
                .as_ref()
                .or_else(|| pipeline.reusable_properties(hir))
                .expect("fresh or retained analysis properties")
        }
    };
    let (report, refinements) = crate::modular::analyze_editor(
        &pipeline.mir,
        hir,
        &checks.borrows,
        &checks.effects,
        previous.map(|(old, reuse)| (&old.modular, &reuse.spans)),
        properties,
    );
    (report, refinements, shared.is_some())
}

fn trace(
    contracts: &contracts::editor::Checked,
    task_checks: usize,
    elapsed: [f64; 3],
    shared: [bool; 3],
) {
    if std::env::var_os("CAVO_LSP_TRACE").is_none() {
        return;
    }
    let [modular_ms, contract_ms, task_ms] = elapsed;
    let [modular_properties, contract_properties, task_properties] = shared;
    let layout = if contracts.layout_reused {
        "hit"
    } else {
        "miss"
    };
    eprintln!(
        "cavo-lsp mir-tail contract_checks={} task_checks={task_checks} layout_cache={layout} modular_ms={modular_ms:.2} contract_ms={contract_ms:.2} task_ms={task_ms:.2} modular_properties={modular_properties} contract_properties={contract_properties} task_properties={task_properties}",
        contracts.checked,
    );
}
