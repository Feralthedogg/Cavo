//! Cache only the compiler's own successful lowering and local verification.
//! Signature preparation and cross-body resource obligations run on current MIR.

use super::{Failure, SpanMap};
use crate::{
    hir,
    mir::{Body, Program, lower, verify::Validated},
    types::TypeContext,
};
use std::{collections::BTreeSet, time::Instant};

pub(super) struct Pipeline {
    pub mir: Program,
    prepared_types: TypeContext,
    inputs: Vec<LowerInputs>,
    pub source: Vec<hir::Function>,
    verified: Validated,
}

struct LowerInputs {
    polls: bool,
    pure: BTreeSet<hir::DefId>,
}

pub(super) fn build(
    hir: &mut hir::Program,
    previous: Option<(&mut Pipeline, &SpanMap)>,
) -> Result<(Pipeline, Vec<bool>), Failure> {
    let start = Instant::now();
    let prepared = lower::prepare(hir).map_err(Failure::Lower)?;
    let prepared_types = prepared.program.types.clone();
    let mut previous = previous.filter(|(old, _)| old.prepared_types == prepared_types);
    let (mir, inputs, same) = lower_bodies(
        &prepared,
        previous.as_mut().map(|(old, spans)| (&mut **old, *spans)),
    )
    .map_err(Failure::Lower)?;
    let lower_ms = super::milliseconds(start.elapsed());
    let start = Instant::now();
    let (verified, checked) = mir
        .validate_editor(
            hir,
            previous.as_ref().map(|(old, _)| (&old.verified, &same[..])),
        )
        .map_err(Failure::Verify)?;
    if std::env::var_os("CAVO_LSP_TRACE").is_some() {
        trace(
            &same,
            checked,
            lower_ms,
            super::milliseconds(start.elapsed()),
        );
    }
    Ok((
        Pipeline {
            mir,
            prepared_types,
            inputs,
            source: Vec::new(),
            verified,
        },
        same,
    ))
}

fn trace(same: &[bool], checked: usize, lower_ms: f64, verify_ms: f64) {
    let lowered = same.iter().filter(|&&reused| !reused).count();
    eprintln!(
        "cavo-lsp mir-lower-validate elapsed_ms={:.2} lowered={lowered} validated={checked} lower_ms={lower_ms:.2} verify_ms={verify_ms:.2}",
        lower_ms + verify_ms
    );
}

fn lower_bodies(
    prepared: &lower::Prepared<'_>,
    previous: Option<(&mut Pipeline, &SpanMap)>,
) -> Result<(Program, Vec<LowerInputs>, Vec<bool>), lower::LowerError> {
    let mut saved = previous.map(|(old, spans)| {
        let bodies = std::mem::take(&mut old.mir.functions);
        let source = std::mem::take(&mut old.source);
        let inputs = std::mem::take(&mut old.inputs);
        (bodies.into_iter().zip(source).zip(inputs), spans)
    });
    let mut functions = Vec::with_capacity(prepared.program.functions.len());
    let mut inputs = Vec::with_capacity(functions.capacity());
    let mut same = Vec::with_capacity(functions.capacity());
    for function in &prepared.program.functions {
        let polls = prepared.polls(function.definition);
        let prior = saved.as_mut().and_then(|(saved, spans)| {
            let ((mir, source), input) = saved.next()?;
            reuse_body(
                prepared.program,
                function,
                (mir, source, input),
                polls,
                spans,
            )
        });
        same.push(prior.is_some());
        let (mir, input) = match prior {
            Some(prior) => prior,
            None => {
                let (mir, pure) = prepared.build(function, true)?;
                (mir, LowerInputs { polls, pure })
            }
        };
        functions.push(mir);
        inputs.push(input);
    }
    Ok((Program { functions }, inputs, same))
}

fn reuse_body(
    hir: &hir::Program,
    current: &hir::Function,
    saved: (Body, hir::Function, LowerInputs),
    polls: bool,
    spans: &SpanMap,
) -> Option<(Body, LowerInputs)> {
    let (mir, source, input) = saved;
    if input.polls != polls
        || !spans.same_hir(source, current)
        || input
            .pure
            .iter()
            .any(|&definition| !crate::contracts::purity::eligible(hir, definition))
    {
        return None;
    }
    Some((spans.mir_body(mir)?, input))
}
