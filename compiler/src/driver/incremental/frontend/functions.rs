//! A source proof for the surrounding package and its independently callable
//! functions. It contains no machine code and is never used to authorize linking.
mod cold;
use super::{Checker, interface_key_for};
use crate::{
    driver::incremental::{
        native::{
            functions,
            root::{BodyScope, Plan},
        },
        receipt::Action,
        timing, trace,
    },
    external::Digest,
    packages::Graph,
};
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

    fn read(&self, plan: &Plan) -> Option<(BTreeSet<u16>, BTreeSet<usize>)> {
        let record = Action::read(&self.path, self.key)?;
        if record.object != plan.source_shape {
            return None;
        }
        let n = plan.bodies.entries.len().checked_mul(32)?;
        let (digests, indices) = record.data.split_at_checked(n)?;
        let (indices, remainder) = indices.as_chunks::<2>();
        if !remainder.is_empty() {
            return None;
        }
        let helpers = indices.iter().copied().map(u16::from_le_bytes).collect();
        let dirty = plan
            .bodies
            .entries
            .iter()
            .zip(digests.as_chunks::<32>().0)
            .enumerate()
            .filter_map(|(index, (entry, old))| (entry.digest.0 != *old).then_some(index))
            .collect();
        Some((helpers, dirty))
    }

    fn write(&self, plan: &Plan, helpers: &BTreeSet<u16>) {
        let mut data = Vec::with_capacity(plan.bodies.entries.len() * 32 + helpers.len() * 2);
        for body in &plan.bodies.entries {
            data.extend_from_slice(&body.digest.0);
        }
        for id in helpers {
            data.extend_from_slice(&id.to_le_bytes());
        }
        Action {
            object: plan.source_shape,
            data,
        }
        .write(&self.path, self.key);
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
    Stamp::new(directory, graph, no_std, plan, deps).write(plan, helpers);
}

pub(super) fn check(
    checker: &Checker<'_>,
    deps: &BTreeSet<usize>,
    error: &mut dyn Write,
) -> Option<bool> {
    let plan = Plan::read(checker.graph, BodyScope::EntryAndHandlers)?;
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
        let handlers = Plan::read(checker.graph, BodyScope::Handlers)?;
        let stamp = make_stamp(&handlers);
        let proof = stamp.read(&handlers);
        (handlers, stamp, proof)
    } else {
        (plan, stamp, proof)
    };
    if !plan.has_bodies() {
        return None;
    }
    let (helpers, dirty) = if let Some((helpers, dirty)) = proof {
        if !dirty.is_empty() {
            let started = Instant::now();
            let inputs = checker.inputs(checker.graph.root, deps)?;
            if let Err(problem) = functions::check_sources(inputs, &plan, &helpers, &dirty) {
                if trace() {
                    let _ = writeln!(error, "cavo cache: root function check retry ({problem})");
                }
                return None;
            }
            timing("check", "root-functions", started.elapsed());
        }
        (helpers, dirty)
    } else {
        let started = Instant::now();
        let helpers = cold::check(checker.inputs(checker.graph.root, deps)?, &plan)?;
        timing("check", "root-support", started.elapsed());
        (helpers, (0..plan.bodies.entries.len()).collect())
    };
    if !dirty.is_empty() {
        stamp.write(&plan, &helpers);
    }
    if trace() {
        for i in dirty {
            let _ = writeln!(
                error,
                "cavo cache: root function {} checked",
                plan.bodies.entries[i].name
            );
        }
    }
    Some(true)
}
