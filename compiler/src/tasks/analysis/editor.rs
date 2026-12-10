//! Task diagnostics read the current parking points and contract frame facts.

use super::*;
use crate::mir::editor::Reuse;

#[derive(Default)]
pub(crate) struct Cache {
    bodies: Vec<BodyReport>,
}

struct BodyReport {
    input: FrameInput,
    diagnostics: Vec<Diagnostic>,
}

pub(crate) fn analyze(
    mir: &mir::Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    effects: &[FunctionEffects],
    permissions: &FramePermissions,
    previous: Option<(&Cache, &Reuse)>,
    properties: Option<&Structural>,
) -> Result<(Cache, Vec<Diagnostic>, usize), AnalysisError> {
    let mut diagnostics = Vec::new();
    let mut cache = Cache::default();
    let mut checked = 0;
    if hir.tasks.scopes.is_empty() {
        return Ok((cache, diagnostics, checked));
    }
    let fresh;
    let properties = match properties {
        Some(properties) => properties,
        None => {
            fresh = Structural::compute(hir);
            &fresh
        }
    };
    let context = Frames::new(hir, properties, symbols, effects, permissions);
    for (index, body) in mir.functions.iter().enumerate() {
        let input = context.input(body);
        let current = match reuse(previous, index, &input) {
            Some(current) => current,
            None => {
                checked += 1;
                let mut report = Report::default();
                context
                    .check(body, &input, &mut report)
                    .map_err(|message| AnalysisError {
                        message,
                        span: Some(hir.definitions[body.definition].span),
                    })?;
                report.diagnostics
            }
        };
        diagnostics.extend(current.iter().cloned());
        cache.bodies.push(BodyReport {
            input,
            diagnostics: current,
        });
    }
    Ok((cache, diagnostics, checked))
}

fn reuse(
    previous: Option<(&Cache, &Reuse)>,
    index: usize,
    input: &FrameInput,
) -> Option<Vec<Diagnostic>> {
    let (old, reuse) = previous?;
    let body = old.bodies.get(index)?;
    if !reuse.same[index] || body.input != *input {
        return None;
    }
    body.diagnostics
        .iter()
        .cloned()
        .map(|diagnostic| diagnostic.project(|span| reuse.spans.project(span)))
        .collect()
}
