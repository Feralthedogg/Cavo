//! Independently checked call targets of executable trait implementations.
//! The image owns dispatch and calls their certified status-ABI declarations.
mod compile;
pub(in crate::driver::incremental) use compile::check_definitions;
mod source;
mod standard_dependencies;
pub(in crate::driver::incremental) use source::Bodies;

use super::{
    Build, BuildError, BuildResult, PackageInput, PackageSession, generics, identity, root::Plan,
    schedule, timing,
};
use crate::{
    build_cache::compiler_identity, driver::incremental::receipt::Action, external::Digest,
    modular::capsule::NativeView, mono::native::Request, native::PackageObject,
    stdlib::interface::Library,
};
use standard_dependencies::{Dependency, StandardDependencies};
use std::{collections::BTreeSet, path::PathBuf, time::Instant};

const SOURCE_CHECKED: u8 = 1 << 3;

pub(super) struct Unit {
    pub object: PackageObject,
    pub instances: BTreeSet<Request>,
    pub standard: u8,
    pub source_check_clean: bool,
}

struct Slot<'a> {
    name: String,
    path: PathBuf,
    key: Digest,
    standard: Option<&'a StandardDependencies>,
}

impl Slot<'_> {
    fn read(&self, session: &PackageSession<'_>) -> Option<Unit> {
        let record = Action::read(&self.path, self.key)?;
        let (&flags, data) = record.data.split_first()?;
        if flags & !(Library::ALL_FLAGS | SOURCE_CHECKED) != 0 {
            return None;
        }
        let instances = self.dependencies(data)?;
        Some(Unit {
            object: session.object(&self.name, record.object)?,
            instances: generics::decode(instances)?,
            standard: flags & Library::ALL_FLAGS,
            source_check_clean: flags & SOURCE_CHECKED != 0,
        })
    }

    fn dependencies<'a>(&self, data: &'a [u8]) -> Option<&'a [u8]> {
        let (count, data) = data.split_at_checked(2)?;
        let count = usize::from(u16::from_le_bytes(count.try_into().ok()?));
        let (encoded, tail) = data.split_at_checked(count * 34)?;
        for entry in encoded.as_chunks::<34>().0 {
            let index = u16::from_le_bytes(entry[..2].try_into().ok()?);
            let digest = Digest(entry[2..].try_into().ok()?);
            if !self.standard?.matches((index, digest)) {
                return None;
            }
        }
        Some(tail)
    }

    fn write(&self, unit: &Unit, dependencies: &[Dependency]) {
        let Some(instances) = generics::encode(&unit.instances) else {
            return;
        };
        let Ok(count) = u16::try_from(dependencies.len()) else {
            return;
        };
        let mut data = Vec::with_capacity(3 + 34 * dependencies.len() + instances.len());
        data.push(unit.standard | (u8::from(unit.source_check_clean) * SOURCE_CHECKED));
        data.extend_from_slice(&count.to_le_bytes());
        for (index, digest) in dependencies {
            data.extend_from_slice(&index.to_le_bytes());
            data.extend_from_slice(&digest.0);
        }
        data.extend(instances);
        Action {
            object: unit.object.key(),
            data,
        }
        .write(&self.path, self.key);
    }
}

struct Context {
    full: Digest,
    projected: Option<(Digest, StandardDependencies)>,
    catalogue: Vec<u8>,
}

impl Context {
    fn new(
        build: &Build<'_>,
        input: PackageInput<'_>,
        deps: &[(usize, &NativeView)],
        helpers: &BTreeSet<u16>,
    ) -> Self {
        let std = [u8::from(!build.no_std), u8::from(input.shared_reclaim)];
        let helper_bytes: Vec<_> = helpers.iter().flat_map(|n| n.to_le_bytes()).collect();
        let mut common = vec![std.as_slice(), &helper_bytes];
        common.extend(deps.iter().map(|(_, view)| view.abi.0.as_slice()));
        let full = context_key(build.toolchain, input, &common);
        let projected = projected_context(build, input, &common);
        let mut catalogue = Vec::new();
        if let Some(callees) = input.entry_callees {
            callees.encode(&mut catalogue);
        }
        Self {
            full,
            projected,
            catalogue,
        }
    }

    fn slot<'a>(
        &'a self,
        session: &PackageSession<'_>,
        plan: &Plan,
        namespace: &str,
        index: usize,
    ) -> Slot<'a> {
        let body = &plan.bodies.entries[index];
        let name = format!("{namespace}-fn-{index}");
        let (context, standard, catalogue) = match (&self.projected, body.name.as_str()) {
            (_, "main") => (self.full, None, self.catalogue.as_slice()),
            (Some((context, standard)), _) => (*context, Some(standard), &[][..]),
            (None, _) => (self.full, None, &[][..]),
        };
        let key = compiler_identity(
            "cavo.native.body.v2",
            &[
                &context.0,
                &plan.contexts[index].0,
                name.as_bytes(),
                &body.digest.0,
                catalogue,
            ],
        );
        Slot {
            path: session.action_path(&name),
            name,
            key,
            standard,
        }
    }
}

fn context_key(toolchain: Digest, input: PackageInput<'_>, common: &[&[u8]]) -> Digest {
    let mut fields = vec![toolchain.0.as_slice()];
    fields.extend_from_slice(common);
    fields.extend(
        input
            .bundled()
            .map(|interface| interface.identity.0.as_slice()),
    );
    identity("cavo.native.body-context.v1", &fields)
}

fn projected_context(
    build: &Build<'_>,
    input: PackageInput<'_>,
    common: &[&[u8]],
) -> Option<(Digest, StandardDependencies)> {
    let application = StandardDependencies::read(input.app?)?;
    let toolchain = build.compiler.handler_cache_identity()?;
    let mut fields = vec![toolchain.0.as_slice(), application.key.0.as_slice()];
    fields.extend_from_slice(common);
    fields.extend(
        [input.core, input.database]
            .into_iter()
            .flatten()
            .map(|interface| interface.identity.0.as_slice()),
    );
    let key = compiler_identity("cavo.native.handler-context.v1", &fields);
    Some((key, application))
}

pub(in crate::driver::incremental) fn check_sources(
    inputs: (crate::Compilation, Vec<crate::source::FileId>),
    plan: &Plan,
    helpers: &BTreeSet<u16>,
    dirty: &BTreeSet<usize>,
) -> Result<(), String> {
    let prepared = compile::Prepared::new(inputs, plan, None, helpers, dirty, None)?;
    for &i in dirty {
        prepared.check(i, &plan.bodies.entries[i].name)?;
    }
    Ok(())
}

pub(super) fn build(
    build: &Build<'_>,
    session: &PackageSession<'_>,
    plan: &Plan,
    input: PackageInput<'_>,
    deps: &[(usize, &NativeView)],
    helpers: &BTreeSet<u16>,
) -> BuildResult<Vec<Unit>> {
    let context = Context::new(build, input, deps, helpers);
    let namespace = &build.graph.packages[build.graph.root].namespace;
    let mut units = Vec::new();
    let mut pending = Vec::new();
    for i in 0..plan.bodies.entries.len() {
        let slot = context.slot(session, plan, namespace, i);
        let unit = slot.read(session);
        if let Some(unit) = &unit {
            unit.object.trace(&slot.name);
        } else {
            pending.push((i, slot));
        }
        units.push(unit);
    }
    if !pending.is_empty() {
        let started = Instant::now();
        if super::super::trace() {
            let names = pending
                .iter()
                .map(|(i, _)| plan.bodies.entries[*i].name.as_str());
            eprintln!(
                "cavo cache: native body inputs {}",
                names.collect::<Vec<_>>().join(" ")
            );
        }
        let dirty = pending.iter().map(|(i, _)| *i).collect();
        let inputs = build.inputs(build.graph.root, deps, input)?;
        let prepared = compile::Prepared::new(
            inputs,
            plan,
            Some(deps),
            helpers,
            &dirty,
            input.entry_callees,
        )?;
        timing("check", "root-functions", started.elapsed());
        // A concrete HIR/MIR graph is owned by each worker. Bound the number
        // of simultaneous graphs even when a machine reports many CPUs.
        let workers = super::super::workers(pending.len()).min(4);
        let results = schedule::run_prioritized(
            &vec![Vec::new(); pending.len()],
            workers,
            |j, _| {
                let (i, slot) = &pending[j];
                let (unit, dependencies) = prepared.emit(build, session, plan, *i, slot, input)?;
                slot.write(&unit, &dependencies);
                Ok(unit)
            },
            BuildError::is_terminal,
        )?;
        for ((i, _), unit) in pending.into_iter().zip(results) {
            units[i] = Some(unit);
        }
    }
    Ok(units
        .into_iter()
        .map(|u| u.expect("checked or cached native function"))
        .collect())
}
