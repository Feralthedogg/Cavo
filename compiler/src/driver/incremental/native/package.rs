//! Dependency scheduling and package input selection.
mod compile;

use super::{
    Build, BuildError, BuildResult,
    bundled::Bundled,
    cache::{PackageCache, PackageUnit},
    entry, root, schedule, stdlib, trace_package,
};
use crate::{
    Compilation,
    driver::incremental::{
        frontend::{dependencies, interface_key, interface_key_for},
        identity, timing, workers,
    },
    modular::capsule::NativeView,
    native::PackageSession,
    source::FileId,
    stdlib::interface::{Interface, Library},
};
use std::time::Instant;

pub(super) struct StandardUnits {
    pub(super) database: Option<stdlib::Unit>,
    pub(super) app: Option<stdlib::Unit>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct PackageInput<'a> {
    pub(super) plan: Option<&'a root::Plan>,
    pub(super) support: bool,
    pub(super) shared_reclaim: bool,
    pub(super) entry_callees: Option<&'a entry::Catalog>,
    pub(super) core: Option<&'a Interface>,
    pub(super) database: Option<&'a Interface>,
    pub(super) app: Option<&'a Interface>,
}

impl<'a> PackageInput<'a> {
    pub(super) fn bundled(self) -> impl Iterator<Item = &'a Interface> {
        [self.core, self.database, self.app].into_iter().flatten()
    }
}

fn requested_standard<'a>(
    demand: &[bool],
    package: usize,
    load: impl FnOnce() -> BuildResult<Option<&'a stdlib::Unit>>,
) -> BuildResult<Option<&'a Interface>> {
    if demand.get(package).copied().unwrap_or(false) {
        return Ok(load()?.map(|unit| &unit.interface));
    }
    Ok(None)
}

impl Build<'_> {
    pub(super) fn packages(
        &self,
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        plan: Option<&root::Plan>,
        demand: &stdlib::Demand,
        core: Option<&stdlib::Unit>,
    ) -> BuildResult<(Vec<PackageUnit>, StandardUnits)> {
        let core = core.map(|unit| &unit.interface);
        let db = std::sync::OnceLock::new();
        let app = std::sync::OnceLock::new();
        let load_db = || {
            db.get_or_init(|| self.standard(session, Library::Database, core))
                .as_ref()
                .map(Option::as_ref)
                .map_err(Clone::clone)
        };
        let load_app = || {
            app.get_or_init(|| self.standard(session, Library::App, core))
                .as_ref()
                .map(Option::as_ref)
                .map_err(Clone::clone)
        };
        let edges: Vec<Vec<_>> = self
            .graph
            .packages
            .iter()
            .map(|p| p.dependencies.values().copied().collect())
            .collect();
        self.package_progress.resume();
        let units = std::thread::scope(|scope| {
            if demand.database.contains(&true) {
                scope.spawn(load_db);
            }
            if demand.app.contains(&true) {
                scope.spawn(load_app);
            }
            schedule::run_prioritized(
                &edges,
                workers(edges.len()),
                |package, ready| {
                    let input = PackageInput {
                        support: true,
                        plan: plan.filter(|_| package == self.graph.root),
                        core,
                        database: requested_standard(&demand.database, package, load_db)?,
                        app: requested_standard(&demand.app, package, load_app)?,
                        ..PackageInput::default()
                    };
                    self.package(package, ready, session, bundled, input)
                },
                BuildError::is_terminal,
            )
        });
        // A background standard unit can fail while a source plan is being
        // rejected. Inspect those failures before accepting a wider retry.
        let standard = StandardUnits {
            database: db.into_inner().transpose()?.flatten(),
            app: app.into_inner().transpose()?.flatten(),
        };
        Ok((units?, standard))
    }

    pub(super) fn standard(
        &self,
        session: &PackageSession<'_>,
        library: Library,
        core: Option<&Interface>,
    ) -> BuildResult<Option<stdlib::Unit>> {
        match stdlib::load(self, session, library, core) {
            Ok(unit) => Ok(Some(unit)),
            Err(BuildError::Retry(problem)) => {
                trace_package(library.name(), &format!("unavailable ({problem})"));
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    fn package(
        &self,
        index: usize,
        ready: &[Option<PackageUnit>],
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        root: PackageInput<'_>,
    ) -> BuildResult<PackageUnit> {
        let package = &self.graph.packages[index];
        let dependencies: Vec<_> = dependencies(self.graph, package)
            .into_iter()
            .map(|id| {
                (
                    id,
                    &ready[id].as_ref().expect("built package dependency").view,
                )
            })
            .collect();
        let cache = self.package_cache(index, &dependencies, session, root);
        let started = Instant::now();
        let cached = cache.load(session, &package.namespace)?;
        timing("interface", &package.manifest.name, started.elapsed());
        if let Some(unit) = cached {
            trace_package(&package.manifest.name, "hit");
            unit.objects.trace(&package.namespace);
            self.package_progress.completed(index, true);
            return Ok(unit);
        }
        let unit = self
            .compile_package(index, &dependencies, bundled, root)?
            .into_objects(session, &package.namespace)?;
        cache.write(&unit);
        self.package_progress.completed(index, false);
        Ok(unit)
    }

    fn package_cache(
        &self,
        index: usize,
        dependencies: &[(usize, &NativeView)],
        session: &PackageSession<'_>,
        root: PackageInput<'_>,
    ) -> PackageCache {
        let package = &self.graph.packages[index];
        let sources = root
            .plan
            .map_or(package.digest.as_bytes(), |plan| plan.shape.0.as_slice());
        let input = interface_key_for(
            self.graph,
            package,
            self.no_std,
            sources,
            dependencies.iter().map(|&(id, view)| (id, &view.abi)),
        );
        let uses_native_view = dependencies
            .iter()
            .any(|&(_, view)| view.abi != view.interface.digest);
        let mut input = input;
        for interface in root.bundled() {
            input = identity(
                "cavo.native.input.bundled.v2",
                &[
                    &input.0,
                    interface.library.name().as_bytes(),
                    &interface.identity.0,
                ],
            );
        }
        let role = [u8::from(index == self.graph.root)];
        let key = identity(
            "cavo.native.package.v2",
            &[&input.0, &self.toolchain.0, &role],
        );
        // A source check writes the ordinary capsule. Keep its slot independent
        // when native imports or the executable shape change the record key.
        let suffix = if uses_native_view || root.bundled().next().is_some() || root.plan.is_some() {
            "native.cavi"
        } else {
            "cavi"
        };
        PackageCache {
            input,
            source_key: (suffix == "native.cavi" && index != self.graph.root).then(|| {
                interface_key(
                    self.graph,
                    package,
                    self.no_std,
                    dependencies
                        .iter()
                        .map(|&(id, view)| (id, &view.interface.digest)),
                )
            }),
            key,
            interface: self
                .interfaces
                .join(format!("{}.{suffix}", package.namespace)),
            action: session.action_path(&package.namespace),
        }
    }

    pub(super) fn inputs(
        &self,
        index: usize,
        dependencies: &[(usize, &NativeView)],
        root: PackageInput<'_>,
    ) -> Result<(Compilation, Vec<FileId>), String> {
        let mut compilation = if self.no_std {
            Compilation::default()
        } else {
            Compilation::with_interfaces(root.bundled().cloned())
        };
        if index == self.graph.root && root.database.is_some() {
            compilation.load_std_module("db");
        }
        if index == self.graph.root && root.app.is_some_and(Interface::has_image_entries) {
            for module in crate::stdlib::APP_MODULES {
                compilation.load_std_module(module);
            }
        }
        for &(_, view) in dependencies {
            view.load(&mut compilation, None)?;
        }
        compilation.checked_dependency_files.extend(
            compilation
                .verified_modules
                .keys()
                .filter(|id| !compilation.stdlib_files.contains(id))
                .copied(),
        );
        let sources = self.graph.package_sources(index)?;
        let mut own = Vec::with_capacity(sources.len());
        for source in sources {
            let id = source.add_to(&mut compilation.sources)?;
            compilation.parse(id);
            own.push(id);
        }
        if let Some(plan) = root.plan {
            plan.bind(&mut compilation, &own, root.support);
        }
        Ok((compilation, own))
    }
}
