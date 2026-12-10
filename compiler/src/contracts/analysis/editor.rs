//! Editor fragments contain diagnostic results and frame permissions only.
//! No artifact digest or native guard certificate leaves this check.

use super::*;
use crate::{
    diagnostic::Diagnostic,
    mir::{
        editor::{Reuse, SpanMap},
        references::ProgramReferences,
    },
    tasks::FramePermissions,
};

#[derive(Default)]
pub(crate) struct Cache {
    memory: bool,
    layouts: Option<Arc<MemoryLayouts>>,
    bodies: Vec<Fragment>,
}

#[derive(Default)]
struct Fragment {
    reads: Reads,
    diagnostics: Vec<Diagnostic>,
    permissions: FramePermissions,
    evidence: usize,
    trust: BTreeSet<Trust>,
}

#[derive(Clone, Default)]
struct Reads {
    trust: Vec<(hir::DefId, BTreeSet<Trust>)>,
    purity: Vec<(hir::DefId, bool)>,
    layouts: Vec<(TyId, Option<Size>)>,
    names: Vec<(Span, Option<String>)>,
}

pub(crate) struct Checked {
    pub cache: Cache,
    pub diagnostics: Vec<Diagnostic>,
    pub permissions: FramePermissions,
    pub checked: usize,
    pub layout_reused: bool,
}

pub(crate) fn analyze(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    previous: Option<(&Cache, &Reuse)>,
    properties: Option<&Properties>,
    references: &ProgramReferences,
) -> Result<Checked, AnalysisError> {
    let (cache, dirty) =
        check_memory(mir, hir, symbols, sources, previous, properties, references)?;
    let layout_reused = previous
        .and_then(|(old, _)| old.layouts.as_ref())
        .zip(cache.layouts.as_ref())
        .is_some_and(|(old, new)| Arc::ptr_eq(old, new));
    let mut diagnostics = Vec::new();
    let mut permissions = FramePermissions::new();
    for (index, fragment) in cache.bodies.iter().enumerate() {
        if dirty[index] {
            // Check retained edges after memory diagnostics, as in the full pass.
            let mut guards = Report::default();
            super::super::checks::collect_body(&mir.functions[index], hir, symbols, &mut guards)?;
            guards.validate()?;
        }
        diagnostics.extend(fragment.diagnostics.iter().cloned());
        permissions.extend(&fragment.permissions);
    }
    Ok(Checked {
        cache,
        diagnostics,
        permissions,
        checked: dirty.into_iter().filter(|&body| body).count(),
        layout_reused,
    })
}

fn check_memory(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    sources: &SourceMap,
    previous: Option<(&Cache, &Reuse)>,
    properties: Option<&Properties>,
    references: &ProgramReferences,
) -> Result<(Cache, Vec<bool>), AnalysisError> {
    let enabled = needs_memory_analysis(hir);
    let previous = previous.filter(|(old, _)| old.memory == enabled);
    // Reuse is admitted only for unchanged declaration and CTFE inputs. Layout
    // also requires the exact active type and constant snapshot.
    let layouts = previous
        .filter(|(_, reuse)| reuse.same_layout_types)
        .and_then(|(old, _)| old.layouts.as_ref());
    let fresh;
    let properties = match (enabled, properties) {
        (false, _) => None,
        (true, Some(properties)) => Some(properties),
        (true, None) => {
            fresh = Properties::compute(hir);
            Some(&fresh)
        }
    };
    let memory = properties
        .map(|properties| {
            let dependencies =
                super::super::trust_dependencies(mir, hir, &[], properties, Some(references))?;
            Ok::<_, AnalysisError>(Memory::new(
                mir,
                hir,
                symbols,
                sources,
                properties,
                dependencies,
                layouts,
            ))
        })
        .transpose()?;
    let mut cache = Cache {
        memory: enabled,
        layouts: memory
            .as_ref()
            .filter(|memory| memory.layouts.reusable)
            .map(|memory| Arc::clone(&memory.layouts)),
        bodies: Vec::with_capacity(mir.functions.len()),
    };
    let mut dirty = Vec::with_capacity(cache.bodies.capacity());
    // Event IDs include the definition, so evidence never shares an origin
    // across fragments. Charge the original global limit in program order.
    let mut budget = EvidenceGraph::LIMIT;
    for (index, body) in mir.functions.iter().enumerate() {
        let saved = previous.and_then(|(old, reuse)| {
            reuse.same[index].then_some(())?;
            old.bodies
                .get(index)?
                .reuse(memory.as_ref(), &reuse.spans, budget)
        });
        dirty.push(saved.is_none());
        let fragment = match (saved, &memory) {
            (Some(saved), _) => saved,
            (None, Some(memory)) => Fragment::check(memory, body, budget)?,
            (None, None) => Fragment::default(),
        };
        budget -= fragment.evidence;
        cache.bodies.push(fragment);
    }
    Ok((cache, dirty))
}

impl Fragment {
    fn check(memory: &Memory<'_>, body: &Body, budget: usize) -> Result<Self, AnalysisError> {
        let touched = RefCell::default();
        let mut report = Report {
            evidence: EvidenceGraph::with_budget(budget),
            ..Default::default()
        };
        memory.check(body, &mut report, Some(&touched))?;
        report.validate()?;
        let mut diagnostics = Vec::new();
        report.diagnostics(&mut diagnostics);
        let trust = if diagnostics.is_empty() {
            BTreeSet::new()
        } else {
            report
                .evidence
                .nodes
                .iter()
                .flat_map(|node| node.trust.iter().cloned())
                .collect()
        };
        Ok(Self {
            reads: Reads::capture(touched.into_inner(), memory),
            diagnostics,
            permissions: report.frame_permissions,
            evidence: report.evidence.nodes.len(),
            trust,
        })
    }

    fn reuse(&self, memory: Option<&Memory<'_>>, spans: &SpanMap, budget: usize) -> Option<Self> {
        if self.evidence > budget
            || self
                .trust
                .iter()
                .any(|trust| !same_trust_location(trust, spans))
        {
            return None;
        }
        let reads = match memory {
            Some(memory) => self.reads.project(memory, spans)?,
            None => Reads::default(),
        };
        let diagnostics = self
            .diagnostics
            .iter()
            .cloned()
            .map(|diagnostic| diagnostic.project(|span| spans.project(span)))
            .collect::<Option<_>>()?;
        Some(Self {
            reads,
            diagnostics,
            permissions: self.permissions.clone(),
            evidence: self.evidence,
            trust: self.trust.clone(),
        })
    }
}

impl Reads {
    fn capture(keys: ReadKeys, current: &Memory<'_>) -> Self {
        Self {
            trust: keys
                .trust
                .into_iter()
                .map(|id| {
                    (
                        id,
                        current.dependencies.get(&id).cloned().unwrap_or_default(),
                    )
                })
                .collect(),
            purity: keys
                .purity
                .into_iter()
                .map(|id| (id, current.pure(id)))
                .collect(),
            layouts: keys
                .layouts
                .into_iter()
                .map(|ty| (ty, current.layouts.sizes.get(&ty).copied()))
                .collect(),
            names: keys
                .names
                .into_iter()
                .map(|span| {
                    (
                        span,
                        current.call_names.get(&span).map(|&name| name.to_owned()),
                    )
                })
                .collect(),
        }
    }

    fn project(&self, current: &Memory<'_>, spans: &SpanMap) -> Option<Self> {
        if !self.trust.iter().all(|(id, dependencies)| {
            current.dependencies.get(id).map_or_else(
                || dependencies.is_empty(),
                |current| current == dependencies,
            )
        }) || !self
            .purity
            .iter()
            .all(|&(id, pure)| current.pure(id) == pure)
            || !self
                .layouts
                .iter()
                .all(|(ty, size)| current.layouts.sizes.get(ty) == size.as_ref())
        {
            return None;
        }
        let mut result = self.clone();
        for (span, name) in &mut result.names {
            *span = spans.project(*span)?;
            if current.call_names.get(span).copied() != name.as_deref() {
                return None;
            }
        }
        Some(result)
    }
}

fn same_trust_location(trust: &Trust, spans: &SpanMap) -> bool {
    let (file, start) = match trust {
        Trust::Source { file, start, .. } | Trust::TrustedImpl { file, start, .. } => {
            (*file, *start)
        }
        // Module provenance is rendered with a source path and an absolute offset.
        Trust::Module { .. } => return spans.unchanged(),
        Trust::External(_) => return true,
    };
    let location = Span::new(crate::source::FileId(file), start, start);
    spans.project(location) == Some(location)
}
