//! A source proof for the surrounding package and its independently callable
//! functions. It contains no machine code and is never used to authorize linking.
mod cold;
mod coverage;
use super::{Checker, interface_key_for};
use crate::{
    driver::incremental::{
        native::{
            functions,
            root::{BodyScope, Plan, RootSyntax},
        },
        receipt::Action,
        timing, trace,
    },
    external::Digest,
    packages::Graph,
};
use coverage::Coverage;
use std::{
    collections::BTreeSet,
    io::Write,
    path::{Path, PathBuf},
    time::Instant,
};

struct Stamp {
    path: PathBuf,
    key: Digest,
}

struct Proof {
    helpers: BTreeSet<u16>,
    dirty: BTreeSet<usize>,
    coverage: Coverage,
}

impl Stamp {
    fn new<'a>(
        directory: &Path,
        graph: &'a Graph,
        no_std: bool,
        plan: &Plan,
        dependencies: impl Iterator<Item = (usize, &'a Digest)>,
    ) -> Self {
        let package = &graph.packages[graph.root];
        let key = interface_key_for(graph, package, no_std, &plan.source_shape.0, dependencies);
        Self {
            path: directory.join(format!("{}.functions", package.namespace)),
            key,
        }
    }

    fn read(&self, plan: &Plan) -> Option<Proof> {
        let record = Action::read(&self.path, self.key)?;
        if record.object != plan.source_shape {
            return None;
        }
        let n = plan.bodies.entries.len().checked_mul(32)?;
        let (digests, tail) = record.data.split_at_checked(n)?;
        let (count, tail) = tail.split_first_chunk::<2>()?;
        let (indices, warnings) =
            tail.split_at_checked(usize::from(u16::from_le_bytes(*count)) * 2)?;
        let helpers = indices
            .as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(u16::from_le_bytes)
            .collect();
        let dirty = plan
            .bodies
            .entries
            .iter()
            .zip(digests.as_chunks::<32>().0)
            .enumerate()
            .filter_map(|(index, (entry, old))| (entry.digest.0 != *old).then_some(index))
            .collect();
        Some(Proof {
            helpers,
            dirty,
            coverage: Coverage::decode(warnings)?,
        })
    }

    fn write(&self, plan: &Plan, helpers: &BTreeSet<u16>, coverage: &Coverage) -> Option<()> {
        let mut data = Vec::with_capacity(plan.bodies.entries.len() * 32 + helpers.len() * 2);
        for body in &plan.bodies.entries {
            data.extend_from_slice(&body.digest.0);
        }
        let count = u16::try_from(helpers.len()).ok()?;
        data.extend_from_slice(&count.to_le_bytes());
        for id in helpers {
            data.extend_from_slice(&id.to_le_bytes());
        }
        coverage.encode(&mut data)?;
        Action {
            object: plan.source_shape,
            data,
        }
        .write(&self.path, self.key);
        Some(())
    }
}

/// A successful split native build checked the surrounding callers with opaque
/// declarations, and checked every deferred body, including unused scalar templates.
pub(in crate::driver::incremental) fn seed_native<'a>(
    directory: &Path,
    graph: &'a Graph,
    no_std: bool,
    plan: &Plan,
    deps: impl Iterator<Item = (usize, &'a Digest)>,
    helpers: &BTreeSet<u16>,
) {
    let stamp = Stamp::new(directory, graph, no_std, plan, deps);
    let coverage = stamp
        .read(plan)
        .map_or_else(Coverage::default, |proof| proof.coverage);
    let _ = stamp.write(plan, helpers, &coverage);
}

pub(super) fn check(
    checker: &Checker<'_>,
    deps: &BTreeSet<usize>,
    error: &mut dyn Write,
) -> Option<String> {
    let syntax = RootSyntax::read(checker.graph)?;
    let (plan, stamp, cached) = select_plan(checker, deps, &syntax)?;
    let sources = syntax.into_sources();
    let proof = if let Some(proof) = cached {
        check_dirty(checker, deps, error, &plan, &proof)?;
        proof
    } else {
        let started = Instant::now();
        let (helpers, coverage) =
            cold::check(checker.inputs(checker.graph.root, deps)?, &plan, &sources)?;
        timing("check", "root-support", started.elapsed());
        Proof {
            helpers,
            dirty: (0..plan.bodies.entries.len()).collect(),
            coverage,
        }
    };
    let warnings = proof.coverage.render(&sources, &plan)?;
    if !proof.dirty.is_empty() {
        let _ = stamp.write(&plan, &proof.helpers, &proof.coverage);
    }
    if trace() {
        for i in proof.dirty {
            let _ = writeln!(
                error,
                "cavo cache: root function {} checked",
                plan.bodies.entries[i].name
            );
        }
    }
    Some(warnings)
}

fn select_plan(
    checker: &Checker<'_>,
    deps: &BTreeSet<usize>,
    syntax: &RootSyntax<'_>,
) -> Option<(Plan, Stamp, Option<Proof>)> {
    let plan = syntax.plan(BodyScope::EntryAndHandlers)?;
    let make_stamp = |plan: &Plan| {
        Stamp::new(
            checker.directory,
            checker.graph,
            checker.no_std,
            plan,
            deps.iter().map(|&id| (id, &checker.checked(id).digest)),
        )
    };
    let stamp = make_stamp(&plan);
    let proof = stamp.read(&plan);
    // A native build can certify a separate executable entry. On a source-only
    // cold check keep it in the shared program; it has no source ABI annotation.
    let (plan, stamp, proof) = if proof.is_none() && plan.has_entry() {
        let handlers = syntax.plan(BodyScope::Handlers)?;
        let stamp = make_stamp(&handlers);
        let proof = stamp.read(&handlers);
        (handlers, stamp, proof)
    } else {
        (plan, stamp, proof)
    };
    plan.has_bodies().then_some((plan, stamp, proof))
}

fn check_dirty(
    checker: &Checker<'_>,
    deps: &BTreeSet<usize>,
    error: &mut dyn Write,
    plan: &Plan,
    proof: &Proof,
) -> Option<()> {
    if proof.dirty.is_empty() {
        return Some(());
    }
    let started = Instant::now();
    let inputs = checker.inputs(checker.graph.root, deps)?;
    if let Err(problem) = functions::check_sources(inputs, plan, &proof.helpers, &proof.dirty) {
        if trace() {
            let _ = writeln!(error, "cavo cache: root function check retry ({problem})");
        }
        return None;
    }
    timing("check", "root-functions", started.elapsed());
    Some(())
}
