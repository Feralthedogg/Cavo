//! Session-local diagnostics from verified compiler-owned inputs. Native guard
//! certification and code generation use the independent full pipeline.

mod entries;
mod inputs;
mod pipeline;
mod spans;
mod tail;

use super::{
    analysis::{self, AnalysisError},
    borrow, drop, effects,
};
use crate::{
    diagnostic::Diagnostic,
    hir,
    source::{FileId, SourceMap},
    symbol::Interner,
    types::TypeContext,
};
pub(super) use entries::ActiveEntries;
use inputs::Inputs;
pub(crate) use inputs::{Reuse, SpanMap};
use std::collections::BTreeSet;
use std::time::{Duration, Instant};

pub(crate) struct Cache {
    pipeline: pipeline::Pipeline,
    inputs: Inputs,
    types: TypeContext,
    symbols: Interner,
    drops: drop::editor::Cache,
    checks: SavedChecks,
    tail: tail::Cache,
}

pub(crate) enum Failure {
    Lower(super::LowerError),
    Verify(super::InvariantError),
    Analysis(AnalysisError),
}

pub(crate) struct Report {
    pub diagnostics: Vec<Diagnostic>,
    pub warnings: Vec<Diagnostic>,
    pub effects: effects::Report,
}

struct SavedChecks {
    borrow: borrow::memo::Cache,
    effects: effects::memo::Cache,
}

struct Reports {
    effects: effects::Report,
    borrows: borrow::Report,
}

impl Cache {
    pub(crate) fn symbols(&self) -> &Interner {
        &self.symbols
    }

    pub(crate) fn editor_context(&self) -> Option<TypeContext> {
        self.types.editor_context()
    }

    fn compare(&self, inputs: &Inputs, symbols: &Interner) -> Result<SpanMap, &'static str> {
        if !inputs::compatible_symbols(&self.symbols, symbols) {
            return Err("symbols");
        }
        self.inputs.compare(inputs)
    }
}

pub(crate) fn analyze(
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    bundled: &BTreeSet<FileId>,
    cache: &mut Option<Box<Cache>>,
) -> Result<Report, Failure> {
    let mut previous = cache.take();
    let inputs = Inputs::new(sources, hir);
    let spans = previous
        .as_deref()
        .ok_or("cold")
        .and_then(|old| old.compare(&inputs, symbols));
    let (mut pipeline, same) = pipeline::build(
        hir,
        previous
            .as_deref_mut()
            .zip(spans.as_ref().ok())
            .map(|(old, spans)| (&mut old.pipeline, spans)),
    )?;
    let previous_drops = previous
        .as_deref()
        .zip(spans.as_ref().ok())
        .map(|(old, _)| (old, same.as_slice()));
    let (drops, drop_ms) = elaborate_drops(&pipeline, hir, previous_drops)?;
    let types = hir.types.editor_snapshot();
    let reuse = spans.and_then(|spans| {
        let old = previous.as_deref().ok_or("analysis-types")?;
        types
            .editor_compatibility(&old.types)
            .ok_or("analysis-types")?;
        Ok(Reuse {
            spans,
            same,
            same_layout_types: types.same_active_types(&old.types),
        })
    });
    let valid = previous.as_deref().zip(reuse.as_ref().ok());
    let (checks, saved) = check_borrows_and_effects(
        &pipeline,
        hir,
        &crate::mono::Context {
            symbols,
            sources,
            external: &[],
        },
        &drops.effects,
        valid,
        reuse.as_ref().map_err(|&reason| reason),
        drop_ms,
    )
    .map_err(Failure::Analysis)?;
    let (tail, diagnostics) = tail::check(
        &pipeline,
        hir,
        symbols,
        sources,
        &checks,
        valid.map(|(old, reuse)| (&old.tail, reuse)),
    )
    .map_err(Failure::Analysis)?;
    let warnings = if diagnostics.is_empty() {
        analysis::coverage_warnings(hir, &checks.borrows, &checks.effects, bundled)
    } else {
        Vec::new()
    };
    pipeline.save_source(
        std::mem::take(&mut hir.functions),
        reuse.as_ref().ok().map(|reuse| reuse.same.as_slice()),
    );
    *cache = Some(Box::new(Cache {
        pipeline,
        inputs,
        symbols: symbols.clone(),
        types,
        drops,
        checks: saved,
        tail,
    }));
    Ok(Report {
        diagnostics,
        warnings,
        effects: checks.effects,
    })
}

fn elaborate_drops(
    pipeline: &pipeline::Pipeline,
    hir: &mut hir::Program,
    previous: Option<(&Cache, &[bool])>,
) -> Result<(drop::editor::Cache, f64), Failure> {
    let start = Instant::now();
    let (drops, reused) = drop::editor::elaborate(
        &pipeline.mir,
        hir,
        pipeline.properties(),
        pipeline.verified_types(),
        previous.map(|(old, same)| drop::editor::Previous {
            cache: &old.drops,
            types: &old.types,
            properties: old.pipeline.properties(),
            same,
        }),
    )
    .map_err(|error| Failure::Analysis(analysis::drop_error(error)))?;
    let elapsed = milliseconds(start.elapsed());
    if std::env::var_os("CAVO_LSP_TRACE").is_some() {
        let rebuilt = pipeline.mir.functions.len() - reused;
        eprintln!(
            "cavo-lsp drop-elaborate reused={reused} rebuilt={rebuilt} elapsed_ms={elapsed:.2}"
        );
    }
    Ok((drops, elapsed))
}

fn check_borrows_and_effects(
    pipeline: &pipeline::Pipeline,
    hir: &mut hir::Program,
    context: &crate::mono::Context<'_>,
    drops: &drop::editor::EffectInputs,
    previous: Option<(&Cache, &Reuse)>,
    reuse: Result<&Reuse, &str>,
    drop_ms: f64,
) -> Result<(Reports, SavedChecks), AnalysisError> {
    let mir = &pipeline.mir;
    let mut effect_memo = effects::memo::Memo::new(
        previous.map(|(old, reuse)| (&old.checks.effects, reuse, &old.drops.effects)),
    );
    let start = Instant::now();
    let effects = effects::analyze_inner(
        mir,
        hir,
        context.symbols,
        &[],
        Some(effects::Cleanup::Editor(drops)),
        Some(&mut effect_memo),
    )
    .map_err(analysis::effect_error)?;
    let effect_ms = milliseconds(start.elapsed());
    let mut borrow_memo =
        borrow::memo::Memo::new(previous.map(|(old, reuse)| (&old.checks.borrow, reuse)));
    let start = Instant::now();
    let shared = pipeline.reusable_properties(hir);
    let fresh;
    let properties = match shared {
        Some(properties) => &**properties,
        None => {
            fresh = hir::properties::Structural::compute(hir);
            &fresh
        }
    };
    let mut borrows = borrow::analyze_with_properties(
        mir,
        hir,
        context.external,
        properties,
        Some(&mut borrow_memo),
        Some(&pipeline.references),
    );
    analysis::refine_borrow_diagnostics(
        &mut borrows,
        mir,
        hir,
        context,
        Some(&pipeline.references),
    )?;
    trace_checks(
        mir.functions.len(),
        reuse,
        &borrow_memo,
        &effect_memo,
        [drop_ms, effect_ms, milliseconds(start.elapsed())],
        shared.is_some(),
    );
    let saved = SavedChecks {
        borrow: borrow_memo.next.expect("borrow memo keeps editor results"),
        effects: effect_memo.next,
    };
    Ok((Reports { effects, borrows }, saved))
}

fn trace_checks(
    bodies: usize,
    reuse: Result<&Reuse, &str>,
    borrow: &borrow::memo::Memo<'_>,
    effects: &effects::memo::Memo<'_>,
    elapsed: [f64; 3],
    shared_properties: bool,
) {
    if std::env::var_os("CAVO_LSP_TRACE").is_none() {
        return;
    }
    let (state, reused) = match reuse {
        Ok(reuse) => ("hit", reuse.same.iter().filter(|&&same| same).count()),
        Err(state) => (state, 0),
    };
    let [drop, effect, loans] = elapsed;
    eprintln!(
        "cavo-lsp mir-cache state={state} bodies={bodies} reused={reused} summaries={} loans={} shared_loans={} effect_scans={} effect_updates={} drop_ms={drop:.2} effect_ms={effect:.2} summary_ms={:.2} borrow_ms={loans:.2} shared_properties={shared_properties}",
        borrow.inferred,
        borrow.checked,
        borrow.shared,
        effects.scanned,
        effects.propagated,
        milliseconds(borrow.inference)
    );
}

fn milliseconds(duration: Duration) -> f64 {
    1000.0 * duration.as_secs_f64()
}
