//! Session-local diagnostics from verified compiler-owned inputs. Native guard
//! certification and code generation use the independent full pipeline.

mod inputs;
mod pipeline;
mod spans;
mod tail;

use super::{
    analysis::{self, AnalysisError, Checks},
    borrow, drop, effects,
};
use crate::{diagnostic::Diagnostic, hir, source::SourceMap, symbol::Interner, types::TypeContext};
use inputs::Inputs;
pub(crate) use inputs::{Reuse, SpanMap};
use std::time::{Duration, Instant};

pub(crate) struct Cache {
    pipeline: pipeline::Pipeline,
    inputs: Inputs,
    types: TypeContext,
    symbols: Interner,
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
    pub effects: effects::Report,
}

struct SavedChecks {
    drops: drop::Program,
    borrow: borrow::memo::Cache,
    effects: effects::memo::Cache,
}

impl Cache {
    pub(crate) fn symbols(&self) -> &Interner {
        &self.symbols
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
    let start = Instant::now();
    let drops = analysis::elaborate(&pipeline.mir, hir).map_err(Failure::Analysis)?;
    let drop_ms = milliseconds(start.elapsed());
    let types = hir.types.clone();
    let reuse = spans.and_then(|spans| {
        if previous.as_deref().is_some_and(|old| old.types == types) {
            Ok(Reuse { spans, same })
        } else {
            Err("analysis-types")
        }
    });
    let valid = previous.as_deref().zip(reuse.as_ref().ok());
    let (checks, saved) = check_borrows_and_effects(
        &pipeline.mir,
        hir,
        symbols,
        drops,
        valid.map(|(old, reuse)| (&old.checks, reuse)),
        reuse.as_ref().map_err(|&reason| reason),
        drop_ms,
    )
    .map_err(Failure::Analysis)?;
    let (tail, diagnostics) = tail::check(
        &pipeline.mir,
        hir,
        symbols,
        sources,
        &checks,
        valid.map(|(old, reuse)| (&old.tail, reuse)),
    )
    .map_err(Failure::Analysis)?;
    pipeline.source = std::mem::take(&mut hir.functions);
    *cache = Some(Box::new(Cache {
        pipeline,
        inputs,
        symbols: symbols.clone(),
        types,
        checks: saved,
        tail,
    }));
    Ok(Report {
        diagnostics,
        effects: checks.effects,
    })
}

fn check_borrows_and_effects(
    mir: &super::Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    drops: drop::Program,
    previous: Option<(&SavedChecks, &Reuse)>,
    reuse: Result<&Reuse, &str>,
    drop_ms: f64,
) -> Result<(Checks, SavedChecks), AnalysisError> {
    let mut effect_memo =
        effects::memo::Memo::new(previous.map(|(old, reuse)| (&old.effects, reuse, &old.drops)));
    let start = Instant::now();
    let effects =
        effects::analyze_inner(mir, hir, symbols, &[], Some(&drops), Some(&mut effect_memo))
            .map_err(analysis::effect_error)?;
    let effect_ms = milliseconds(start.elapsed());
    let mut borrow_memo =
        borrow::memo::Memo::new(previous.map(|(old, reuse)| (&old.borrow, reuse)));
    let start = Instant::now();
    let borrows = borrow::analyze_memoized(mir, hir, &[], Some(&mut borrow_memo));
    trace_checks(
        mir.functions.len(),
        reuse,
        &borrow_memo,
        &effect_memo,
        [drop_ms, effect_ms, milliseconds(start.elapsed())],
    );
    let saved = SavedChecks {
        drops: drops.clone(),
        borrow: borrow_memo.next,
        effects: effect_memo.next,
    };
    Ok((
        Checks {
            drops,
            effects,
            borrows,
        },
        saved,
    ))
}

fn trace_checks(
    bodies: usize,
    reuse: Result<&Reuse, &str>,
    borrow: &borrow::memo::Memo<'_>,
    effects: &effects::memo::Memo<'_>,
    elapsed: [f64; 3],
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
        "cavo-lsp mir-cache state={state} bodies={bodies} reused={reused} summaries={} loans={} effect_scans={} effect_updates={} drop_ms={drop:.2} effect_ms={effect:.2} summary_ms={:.2} borrow_ms={loans:.2}",
        borrow.inferred,
        borrow.checked,
        effects.scanned,
        effects.propagated,
        milliseconds(borrow.inference)
    );
}

fn milliseconds(duration: Duration) -> f64 {
    1000.0 * duration.as_secs_f64()
}
