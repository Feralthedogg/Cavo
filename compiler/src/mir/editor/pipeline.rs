//! Cache only the compiler's own successful lowering and local verification.
//! Signature preparation and cross-body resource obligations run on current MIR.

use super::{Failure, SpanMap, entries::ActiveEntries};
use crate::{
    hir::{self, properties::Properties},
    mir::{
        Body, Program, lower,
        verify::{self, Validated},
    },
    types::{TypeCompatibility, TypeContext},
};
use std::{collections::BTreeSet, time::Instant};

pub(super) struct Pipeline {
    pub mir: Program,
    prepared_types: TypeContext,
    inputs: Vec<LowerInputs>,
    pub source: Vec<hir::Function>,
    verified: Validated,
}

impl Pipeline {
    pub(super) fn verified_types(&self) -> &TypeContext {
        self.verified.types()
    }

    pub(super) fn properties(&self) -> &Properties {
        self.verified.properties()
    }
}

struct LowerInputs {
    polls: bool,
    pure: BTreeSet<hir::DefId>,
}

struct Lowered {
    mir: Program,
    inputs: Vec<LowerInputs>,
    same: Vec<bool>,
    same_calls: bool,
}

struct SavedBody<'a> {
    mir: Body,
    source: hir::Function,
    input: LowerInputs,
    spans: &'a SpanMap,
}

struct Previous<'a> {
    pipeline: &'a mut Pipeline,
    spans: &'a SpanMap,
    types: TypeCompatibility,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyReuse {
    Identical,
    SameCalls,
    ChangedCalls,
}

pub(super) fn build(
    hir: &mut hir::Program,
    previous: Option<(&mut Pipeline, &SpanMap)>,
) -> Result<(Pipeline, Vec<bool>), Failure> {
    let start = Instant::now();
    let prepared = lower::prepare(hir).map_err(Failure::Lower)?;
    let prepared_types = prepared.program.types.editor_snapshot();
    let mut previous = previous.and_then(|(pipeline, spans)| {
        let types = prepared_types.editor_compatibility(&pipeline.prepared_types)?;
        Some(Previous {
            pipeline,
            spans,
            types,
        })
    });
    let same_types = previous
        .as_ref()
        .is_some_and(|old| prepared_types.same_active_types(&old.pipeline.prepared_types));
    let Lowered {
        mir,
        inputs,
        same,
        same_calls,
    } = lower_bodies(&prepared, previous.as_mut()).map_err(Failure::Lower)?;
    let reuse_setup = same_types
        && (same_calls
            || previous
                .as_ref()
                .is_some_and(|old| old.pipeline.verified.matches_calls(&mir)));
    let lower_ms = super::milliseconds(start.elapsed());
    let start = Instant::now();
    let (verified, checked) = mir
        .validate_editor(
            hir,
            previous
                .as_ref()
                .map(|old| (&old.pipeline.verified, &same[..])),
            reuse_setup,
        )
        .map_err(Failure::Verify)?;
    if std::env::var_os("CAVO_LSP_TRACE").is_some() {
        trace(
            &same,
            checked,
            lower_ms,
            super::milliseconds(start.elapsed()),
            reuse_setup,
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

fn trace(same: &[bool], checked: usize, lower_ms: f64, verify_ms: f64, same_calls: bool) {
    let lowered = same.iter().filter(|&&reused| !reused).count();
    let setup = if same_calls { "reused" } else { "rebuilt" };
    eprintln!(
        "cavo-lsp mir-lower-validate elapsed_ms={:.2} lowered={lowered} validated={checked} lower_ms={lower_ms:.2} verify_ms={verify_ms:.2} setup={setup}",
        lower_ms + verify_ms
    );
}

fn lower_bodies(
    prepared: &lower::Prepared<'_>,
    previous: Option<&mut Previous<'_>>,
) -> Result<Lowered, lower::LowerError> {
    let active = previous
        .as_ref()
        .filter(|old| old.types.has_retired)
        .map(|_| ActiveEntries(&prepared.program.types));
    let mut saved = previous.map(|old| {
        let bodies = std::mem::take(&mut old.pipeline.mir.functions);
        let source = std::mem::take(&mut old.pipeline.source);
        let inputs = std::mem::take(&mut old.pipeline.inputs);
        (bodies.into_iter().zip(source).zip(inputs), old.spans)
    });
    let mut functions = Vec::with_capacity(prepared.program.functions.len());
    let mut inputs = Vec::with_capacity(functions.capacity());
    let mut same = Vec::with_capacity(functions.capacity());
    let mut same_calls = saved.is_some();
    for function in &prepared.program.functions {
        let prior = saved.as_mut().and_then(|(saved, spans)| {
            let ((mir, source), input) = saved.next()?;
            Some(SavedBody {
                mir,
                source,
                input,
                spans,
            })
        });
        let (mir, input, reuse) = lower_body(prepared, function, prior, active.as_ref())?;
        same.push(reuse == BodyReuse::Identical);
        same_calls &= reuse != BodyReuse::ChangedCalls;
        functions.push(mir);
        inputs.push(input);
    }
    Ok(Lowered {
        mir: Program { functions },
        inputs,
        same,
        same_calls,
    })
}

fn lower_body(
    prepared: &lower::Prepared<'_>,
    current: &hir::Function,
    saved: Option<SavedBody<'_>>,
    active: Option<&ActiveEntries<'_>>,
) -> Result<(Body, LowerInputs, BodyReuse), lower::LowerError> {
    let polls = prepared.polls(current.definition);
    let mut old_mir = None;
    if let Some(SavedBody {
        mut mir,
        source,
        input,
        spans,
    }) = saved
    {
        if input.polls == polls
            && spans.same_hir(source, current)
            && input
                .pure
                .iter()
                .all(|&definition| crate::contracts::purity::eligible(prepared.program, definition))
            && active.is_none_or(|entries| entries.body(&mir))
            && spans.project_mir(&mut mir).is_some()
        {
            return Ok((mir, input, BodyReuse::Identical));
        }
        old_mir = Some(mir);
    }
    let (mir, pure) = prepared.build(current, true)?;
    let reuse = if old_mir
        .as_ref()
        .is_some_and(|old| verify::same_call_inputs(old, &mir))
    {
        BodyReuse::SameCalls
    } else {
        BodyReuse::ChangedCalls
    };
    Ok((mir, LowerInputs { polls, pure }, reuse))
}
