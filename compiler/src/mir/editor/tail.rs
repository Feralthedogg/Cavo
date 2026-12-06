use super::{Reports, Reuse, milliseconds};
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
    mir: &mir::Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    checks: &Reports,
    previous: Option<(&Cache, &Reuse)>,
) -> Result<(Cache, Vec<Diagnostic>), super::AnalysisError> {
    super::analysis::check_borrow_budget(&checks.borrows, hir, symbols)?;
    let start = Instant::now();
    let (modular, refinements) = crate::modular::analyze_editor(
        mir,
        hir,
        &checks.borrows,
        &checks.effects,
        previous.map(|(old, reuse)| (&old.modular, &reuse.spans)),
    );
    let modular_ms = milliseconds(start.elapsed());
    let start = Instant::now();
    let contracts = contracts::editor::analyze(
        mir,
        hir,
        symbols,
        sources,
        previous.map(|(old, reuse)| (&old.contracts, reuse)),
    )
    .map_err(super::analysis::contract_error)?;
    let contract_ms = milliseconds(start.elapsed());
    let start = Instant::now();
    let (tasks, frames, task_checks) = tasks::editor::analyze(
        mir,
        hir,
        symbols,
        &checks.effects.functions,
        &contracts.permissions,
        previous.map(|(old, reuse)| (&old.tasks, reuse)),
    )
    .map_err(super::analysis::task_error)?;
    let task_ms = milliseconds(start.elapsed());
    if std::env::var_os("CAVO_LSP_TRACE").is_some() {
        eprintln!(
            "cavo-lsp mir-tail contract_checks={} task_checks={task_checks} layout_cache={} modular_ms={modular_ms:.2} contract_ms={contract_ms:.2} task_ms={task_ms:.2}",
            contracts.checked,
            if contracts.layout_reused {
                "hit"
            } else {
                "miss"
            }
        );
    }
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
