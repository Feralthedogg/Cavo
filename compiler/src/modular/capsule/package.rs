//! A .cavi header uses the same certified import boundary as a checked capsule.
//! Only the project-local compiler cache calls this interface without a witness.

use super::{Header, RemovedBody, certified_removals, render_headers};
use crate::{
    Compilation,
    external::Digest,
    hir::{DefId, Program},
    source::{FileId, Span},
    syntax::ast::{ItemKind, Visibility},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(crate) struct CheckedInterface {
    pub digest: Digest,
    pub headers: Vec<Header>,
}

pub(crate) struct PackageProof {
    pub image: BTreeSet<DefId>,
    pub liveness: Option<crate::mir::LivenessSeed>,
    pub source_check_clean: bool,
    frames: BTreeSet<DefId>,
}

pub(crate) enum InterfaceCheck {
    Source,
    Native { keep_image_bodies: bool },
}

impl PackageProof {
    pub fn interface(
        &self,
        compilation: &Compilation,
        own: &[FileId],
        hir: &Program,
        concrete: &BTreeSet<DefId>,
    ) -> Result<CheckedInterface, String> {
        let mut removals = certified_removals(
            compilation,
            hir,
            &self.frames,
            false,
            &BTreeSet::new(),
            concrete,
        )?;
        retain_image_bodies(&mut removals, hir, &self.image);
        private_removals(compilation, own, &mut removals);
        let (headers, digest) =
            render_headers(compilation, hir, &removals, |file| own.contains(&file))?;
        Ok(CheckedInterface { digest, headers })
    }
}

impl CheckedInterface {
    pub fn can_separate(compilation: &Compilation, own: &[FileId]) -> bool {
        separate_check_supported(compilation, own)
    }

    pub fn check(compilation: &mut Compilation, own: &[FileId]) -> Result<Self, String> {
        Self::check_program(compilation, own, InterfaceCheck::Source)
            .map(|(interface, _, _)| interface)
    }

    pub(crate) fn check_program(
        compilation: &mut Compilation,
        own: &[FileId],
        mode: InterfaceCheck,
    ) -> Result<(Self, Program, PackageProof), String> {
        if !Self::can_separate(compilation, own) {
            return Err("package needs whole-program checking".into());
        }
        let mut liveness = matches!(mode, InterfaceCheck::Native { .. })
            .then(crate::mir::LivenessRecorder::default);
        let checked = compilation
            .check_package_interface(liveness.as_mut())
            .ok_or_else(|| {
                compilation
                    .diagnostics
                    .first()
                    .map(|diag| format!("package check failed ({}: {})", diag.code, diag.message))
                    .unwrap_or_else(|| "package check failed".into())
            })?;
        let hir = checked.hir;
        let coverage = compilation.mir_coverage_warnings(&hir);
        let source_check_clean = coverage.is_empty();
        if matches!(mode, InterfaceCheck::Source) {
            compilation.warnings.extend(coverage);
        }
        let analysis = compilation
            .mir_analysis
            .as_ref()
            .expect("checked MIR analysis");
        if !compilation.warnings.is_empty()
            || analysis
                .contracts
                .dependencies
                .values()
                .any(|d| !d.is_empty())
        {
            return Err("package has warnings or explicit trust dependencies".into());
        }
        let frames = checked.frames?;
        let image = if matches!(
            mode,
            InterfaceCheck::Native {
                keep_image_bodies: true
            }
        ) {
            crate::stdlib::exports::image_functions(&hir, &checked.mir, &analysis.drops)
        } else {
            BTreeSet::new()
        };
        let liveness = liveness.and_then(|recorder| recorder.finish(checked.mir));
        let proof = PackageProof {
            frames,
            image,
            liveness,
            source_check_clean,
        };
        let interface = proof.interface(compilation, own, &hir, &BTreeSet::new())?;
        Ok((interface, hir, proof))
    }

    pub fn load_into(&self, compilation: &mut Compilation) -> Result<(), String> {
        for header in &self.headers {
            header.load_into(compilation, self.digest, &BTreeSet::new())?;
        }
        if !compilation.diagnostics.is_empty() {
            return Err("cached interface could not be parsed".into());
        }
        Ok(())
    }
}

// The executable owns its task-local/supervisor cleanup table and vtables.
// Keep the calling definitions in the capsule so its dependency digest also
// changes when one of those retained implementations changes.
fn retain_image_bodies(
    removals: &mut BTreeMap<FileId, Vec<RemovedBody>>,
    hir: &Program,
    defs: &BTreeSet<DefId>,
) {
    let locations: BTreeSet<_> = defs
        .iter()
        .map(|&id| {
            let span = hir.definitions[id].span;
            (span.file, span.start)
        })
        .collect();
    for (&file, bodies) in removals {
        bodies.retain(|body| {
            !body
                .name
                .is_some_and(|start| locations.contains(&(file, start)))
        });
    }
}

fn separate_check_supported(compilation: &Compilation, own: &[FileId]) -> bool {
    compilation
        .ast
        .items
        .iter()
        .filter(|item| own.contains(&item.span.file))
        .all(|item| {
            !matches!(
                item.kind,
                ItemKind::Extern { .. }
                    | ItemKind::Impl {
                        trusted_reason: Some(_),
                        ..
                    }
            ) && !item.attributes.iter().any(|attr| {
                matches!(
                    compilation.symbols.get(attr.name.symbol),
                    "lang" | "intrinsic" | "trusted_impl"
                )
            })
        })
}

fn private_removals(
    compilation: &Compilation,
    own: &[FileId],
    removals: &mut BTreeMap<FileId, Vec<RemovedBody>>,
) {
    let candidates = private_functions(compilation, own);
    let mut by_name: HashMap<&str, Vec<Span>> = HashMap::new();
    let mut spans: BTreeMap<FileId, Vec<Span>> = BTreeMap::new();
    for (name, span) in candidates {
        by_name.entry(name).or_default().push(span);
        spans.entry(span.file).or_default().push(span);
    }
    let live = referenced_private(compilation, own, removals, &spans, &by_name);
    for (file, candidates) in spans {
        removals.entry(file).or_default().extend(
            candidates
                .into_iter()
                .filter(|span| !live.contains(span))
                .map(|span| RemovedBody { span, name: None }),
        );
    }
}

fn private_functions<'a>(compilation: &'a Compilation, own: &'a [FileId]) -> Vec<(&'a str, Span)> {
    let derived = super::derived_item_ids(compilation);
    let mut results = Vec::new();
    for module in compilation
        .ast
        .modules
        .iter()
        .filter(|module| own.contains(&module.file))
    {
        for &id in &module.items {
            if derived.contains(&id) {
                continue;
            }
            let item = compilation.ast.item(id);
            match &item.kind {
                ItemKind::Function(_) => {
                    if let Some(entry) = prunable_private_function(compilation, item) {
                        results.push(entry);
                    }
                }
                ItemKind::Impl {
                    trait_type: None,
                    methods,
                    ..
                } => {
                    for &method_id in methods {
                        if derived.contains(&method_id) {
                            continue;
                        }
                        if let Some(entry) =
                            prunable_private_function(compilation, compilation.ast.item(method_id))
                        {
                            results.push(entry);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    results
}

fn prunable_private_function<'a>(
    compilation: &'a Compilation,
    item: &'a crate::syntax::ast::Item,
) -> Option<(&'a str, Span)> {
    let ItemKind::Function(function) = &item.kind else {
        return None;
    };
    let name = item.name?;
    (item.visibility != Visibility::Public
        && item.attributes.iter().all(|attr| {
            matches!(
                compilation.symbols.get(attr.name.symbol),
                "effects" | "bounded" | "nopreempt"
            )
        })
        && !function.constant
        && function.body.is_some())
    .then(|| (compilation.symbols.get(name.symbol), item.span))
}

fn referenced_private(
    compilation: &Compilation,
    own: &[FileId],
    removals: &BTreeMap<FileId, Vec<RemovedBody>>,
    candidates: &BTreeMap<FileId, Vec<Span>>,
    by_name: &HashMap<&str, Vec<Span>>,
) -> HashSet<Span> {
    let mut live = HashSet::new();
    let mut pending = Vec::new();
    let scan = |text: &str, live: &mut HashSet<Span>, pending: &mut Vec<Span>| {
        // Include comments, literals and interpolations. A false positive
        // keeps an implementation, and never hides a needed definition.
        for word in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            if let Some(spans) = by_name.get(word) {
                pending.extend(spans.iter().copied().filter(|&span| live.insert(span)));
            }
        }
    };
    for &id in own {
        let file = compilation.sources.file(id);
        let mut ignored: Vec<_> = removals
            .get(&id)
            .into_iter()
            .flatten()
            .map(|body| body.span)
            .chain(candidates.get(&id).into_iter().flatten().copied())
            .collect();
        ignored.sort_unstable_by_key(|span| span.start);
        let mut start = 0;
        for span in ignored {
            scan(
                &file.text()[start..span.start as usize],
                &mut live,
                &mut pending,
            );
            start = span.end as usize;
        }
        scan(&file.text()[start..], &mut live, &mut pending);
    }
    while let Some(span) = pending.pop() {
        scan(
            compilation.sources.file(span.file).slice(span),
            &mut live,
            &mut pending,
        );
    }
    live
}
