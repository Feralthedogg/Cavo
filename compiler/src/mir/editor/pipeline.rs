//! Cache only the compiler's own successful lowering and local verification.
//! Signature preparation and cross-body resource obligations run on current MIR.

use super::{
    Failure, SpanMap,
    entries::ActiveEntries,
    spans::{hir_span_file, mir_span_file},
};
use crate::{
    hir::{self, properties::Properties},
    mir::{
        Body, Program, lower,
        references::{BodyReferences, DispatchTargets, ProgramReferences},
        verify::{self, Validated},
    },
    source::FileId,
    types::{TypeCompatibility, TypeContext},
};
use std::{collections::BTreeSet, time::Instant};

pub(super) struct Pipeline {
    pub mir: Program,
    pub references: ProgramReferences,
    prepared_types: TypeContext,
    inputs: Vec<LowerInputs>,
    source: Vec<hir::Function>,
    verified: Validated,
}

impl Pipeline {
    pub(super) fn save_source(&mut self, mut source: Vec<hir::Function>, same: Option<&[bool]>) {
        // Reuse proves equality with the current HIR after offset projection.
        // Keep the file proof for those bodies without visiting them again.
        for (index, (inputs, body)) in self.inputs.iter_mut().zip(&mut source).enumerate() {
            if same.and_then(|same| same.get(index)) != Some(&true) {
                inputs.hir_span_file = hir_span_file(body);
            }
        }
        self.source = source;
    }

    pub(super) fn verified_types(&self) -> &TypeContext {
        self.verified.types()
    }

    pub(super) fn properties(&self) -> &Properties {
        self.verified.properties()
    }

    pub(super) fn reusable_properties(&self, hir: &hir::Program) -> Option<&Properties> {
        self.verified.reusable_properties(hir)
    }

    pub(super) fn compute_analysis_properties(&self, hir: &mut hir::Program) -> Option<Properties> {
        self.verified.compute_analysis_properties(hir)
    }
}

struct LowerInputs {
    polls: bool,
    pure: BTreeSet<hir::DefId>,
    hir_span_file: Option<FileId>,
    mir_span_file: Option<FileId>,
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

impl<'a> Previous<'a> {
    fn compatible(
        pipeline: &'a mut Pipeline,
        spans: &'a SpanMap,
        types: &TypeContext,
    ) -> Option<Self> {
        let types = types.editor_compatibility(&pipeline.prepared_types)?;
        Some(Self {
            pipeline,
            spans,
            types,
        })
    }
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
    let mut previous = previous
        .and_then(|(pipeline, spans)| Previous::compatible(pipeline, spans, &prepared_types));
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
    let verify_ms = super::milliseconds(start.elapsed());
    let start = Instant::now();
    let (references, reference_scans) = body_references(&mir, hir, previous.as_mut(), &same);
    if std::env::var_os("CAVO_LSP_TRACE").is_some() {
        trace(
            &same,
            checked,
            lower_ms,
            verify_ms,
            reuse_setup,
            reference_scans,
            super::milliseconds(start.elapsed()),
        );
    }
    Ok((
        Pipeline {
            mir,
            references,
            prepared_types,
            inputs,
            source: Vec::new(),
            verified,
        },
        same,
    ))
}

fn body_references(
    mir: &Program,
    hir: &hir::Program,
    previous: Option<&mut Previous<'_>>,
    same: &[bool],
) -> (ProgramReferences, usize) {
    // The caller has compared the declaration shape, including every vtable.
    // Reprojected bodies keep their operands and block indices in order.
    let ProgramReferences { bodies, dispatch } = previous
        .map(|old| std::mem::take(&mut old.pipeline.references))
        .unwrap_or_else(|| ProgramReferences {
            bodies: Vec::new(),
            dispatch: DispatchTargets::collect(hir),
        });
    let mut saved = bodies.into_iter();
    let mut scans = 0;
    let bodies = mir
        .functions
        .iter()
        .zip(same)
        .map(|(body, &same)| {
            if let Some(references) = saved.next()
                && same
            {
                return references;
            }
            scans += 1;
            BodyReferences::collect(body)
        })
        .collect();
    (ProgramReferences { bodies, dispatch }, scans)
}

fn trace(
    same: &[bool],
    checked: usize,
    lower_ms: f64,
    verify_ms: f64,
    same_calls: bool,
    reference_scans: usize,
    reference_ms: f64,
) {
    let lowered = same.iter().filter(|&&reused| !reused).count();
    let setup = if same_calls { "reused" } else { "rebuilt" };
    eprintln!(
        "cavo-lsp mir-lower-validate elapsed_ms={:.2} lowered={lowered} validated={checked} lower_ms={lower_ms:.2} verify_ms={verify_ms:.2} setup={setup} reference_scans={reference_scans} reference_ms={reference_ms:.2}",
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
            && spans.same_hir(source, current, input.hir_span_file)
            && input
                .pure
                .iter()
                .all(|&definition| crate::contracts::purity::eligible(prepared.program, definition))
            && active.is_none_or(|entries| entries.body(&mir))
            && spans.project_mir(&mut mir, input.mir_span_file).is_some()
        {
            return Ok((mir, input, BodyReuse::Identical));
        }
        old_mir = Some(mir);
    }
    let (mut mir, pure) = prepared.build(current, true)?;
    let reuse = if old_mir
        .as_ref()
        .is_some_and(|old| verify::same_call_inputs(old, &mir))
    {
        BodyReuse::SameCalls
    } else {
        BodyReuse::ChangedCalls
    };
    let inputs = LowerInputs {
        polls,
        pure,
        hir_span_file: None,
        mir_span_file: mir_span_file(&mut mir),
    };
    Ok((mir, inputs, reuse))
}
