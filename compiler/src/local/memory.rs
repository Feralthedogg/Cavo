//! Normal-return memory transformers. All paths are relative to entry inputs;
//! they are not allocation identities, native addresses or persistent IDs.
use super::{MemorySummary, RegionContract, cfg, flow, properties::Properties};
use crate::{
    diagnostic::{Diagnostic, report},
    external::Bindings,
    hir,
};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Inferred {
    Unknown,
    Ready(MemorySummary),
}

#[derive(Clone, Copy)]
pub(super) struct Calls<'a> {
    pub regions: &'a [Option<RegionContract>],
    pub external: &'a Bindings,
    pub memory: &'a [Inferred],
}

pub(super) fn infer(
    program: &hir::Program,
    properties: &Properties,
    regions: &[Option<RegionContract>],
    external: &Bindings,
    graphs: &[Option<cfg::Graph>],
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Vec<Inferred>> {
    let mut summaries = vec![Inferred::Unknown; program.definitions.len()];
    let mut callers = vec![BTreeSet::new(); program.definitions.len()];
    for (index, function) in program.functions.iter().enumerate() {
        if graphs[index].is_some() {
            summaries[function.definition.0 as usize] = Inferred::Ready(MemorySummary::default());
        }
        for expression in &function.expressions {
            if let hir::ExprKind::Definition(id) = expression.kind {
                callers[id.0 as usize].insert(index);
            }
        }
    }
    let mut function_indices = vec![None; program.definitions.len()];
    for (index, function) in program.functions.iter().enumerate() {
        function_indices[function.definition.0 as usize] = Some(index);
    }
    let mut edges = vec![Vec::new(); program.functions.len()];
    for (target, users) in callers.iter().enumerate() {
        if let Some(dependency) = function_indices[target] {
            for &caller in users {
                edges[caller].push(dependency);
            }
        }
    }
    let groups = crate::graph::components(&edges);
    let mut component = vec![0; program.functions.len()];
    for (group, members) in groups.iter().enumerate() {
        for &index in members {
            component[index] = group;
        }
    }
    let mut queued = vec![false; program.functions.len()];
    for (group, members) in groups.iter().enumerate() {
        // Acyclic components run once. Only a recursive component consumes a
        // convergence budget; unrelated functions cannot exhaust it.
        let estimated: usize = members
            .iter()
            .map(|&i| {
                program.functions[i].expressions.len()
                    + program.functions[i].statements.len()
                    + graphs[i].as_ref().map_or(0, |g| g.blocks.len())
            })
            .sum();
        let mut fuel = 8_000_000usize.max(estimated.saturating_mul(256));
        let run_limit = 4096usize.max(members.len().saturating_mul(128));
        let mut runs = 0usize;
        let mut queue: VecDeque<_> = members.iter().copied().collect();
        for &index in members {
            queued[index] = true;
        }
        while let Some(index) = queue.pop_front() {
            queued[index] = false;
            let Some(graph) = &graphs[index] else {
                continue;
            };
            let calls = Calls {
                regions,
                external,
                memory: &summaries,
            };
            let result =
                flow::summarize(&program.functions[index], graph, program, properties, calls);
            runs += 1;
            let Some(remaining) = fuel.checked_sub(result.work.max(1)) else {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-MEMORY-LIMIT",
                        "recursive memory component exceeds its size-scaled work budget",
                        program.functions[index].body.span,
                    )
                    .note("the limit applies to this dependency component, not the whole program"),
                );
                return None;
            };
            fuel = remaining;
            if runs > run_limit {
                report(
                    diagnostics,
                    Diagnostic::error(
                        "E-MEMORY-LIMIT",
                        "recursive memory component did not converge within its budget",
                        program.functions[index].body.span,
                    ),
                );
                return None;
            }
            let definition = program.functions[index].definition;
            for dependency in &result.dependencies {
                if let Some(target) = function_indices[dependency.0 as usize]
                    && component[target] > group
                {
                    report(
                        diagnostics,
                        Diagnostic::error(
                            "E-MEMORY-DEPENDENCY",
                            "an indirect effect dependency was discovered after its analysis component",
                            program.functions[index].body.span,
                        ),
                    );
                    return None;
                }
                callers[dependency.0 as usize].insert(index);
            }
            let next = result
                .memory
                .map(Inferred::Ready)
                .unwrap_or(Inferred::Unknown);
            if next != summaries[definition.0 as usize] {
                summaries[definition.0 as usize] = next;
                for &caller in &callers[definition.0 as usize] {
                    if component[caller] == group && !queued[caller] {
                        queued[caller] = true;
                        queue.push_back(caller);
                    }
                }
            }
        }
    }
    Some(summaries)
}
