//! Dependency scheduling and package input selection.
mod compile;

use super::{
    Build,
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

impl Build<'_> {
    pub(super) fn packages(
        &self,
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        plan: Option<&root::Plan>,
        demand: &stdlib::Demand,
        core: Option<&stdlib::Unit>,
    ) -> Result<(Vec<PackageUnit>, StandardUnits), String> {
        let core = core.map(|unit| &unit.interface);
        let db = std::sync::OnceLock::new();
        let app = std::sync::OnceLock::new();
        let load_db = || db.get_or_init(|| self.standard(session, Library::Database, core));
        let load_app = || app.get_or_init(|| self.standard(session, Library::App, core));
        let edges: Vec<Vec<_>> = self
            .graph
            .packages
            .iter()
            .map(|p| p.dependencies.values().copied().collect())
            .collect();
        let units = std::thread::scope(|scope| {
            if demand.database.contains(&true) {
                scope.spawn(load_db);
            }
            if demand.app.contains(&true) {
                scope.spawn(load_app);
            }
            schedule::run(&edges, workers(edges.len()), |package, ready| {
                let input = PackageInput {
                    support: true,
                    shared_reclaim: false,
                    entry_callees: None,
                    plan: plan.filter(|_| package == self.graph.root),
                    core,
                    database: demand
                        .database
                        .get(package)
                        .copied()
                        .unwrap_or(false)
                        .then(load_db)
                        .and_then(|unit| unit.as_ref())
                        .map(|unit| &unit.interface),
                    app: demand
                        .app
                        .get(package)
                        .copied()
                        .unwrap_or(false)
                        .then(load_app)
                        .and_then(|unit| unit.as_ref())
                        .map(|unit| &unit.interface),
                };
                self.package(package, ready, session, bundled, input)
            })
        })?;
        Ok((
            units,
            StandardUnits {
                database: db.into_inner().flatten(),
                app: app.into_inner().flatten(),
            },
        ))
    }

    pub(super) fn standard(
        &self,
        session: &PackageSession<'_>,
        library: Library,
        core: Option<&Interface>,
    ) -> Option<stdlib::Unit> {
        match stdlib::load(self, session, library, core) {
            Ok(unit) => Some(unit),
            Err(problem) => {
                trace_package(library.name(), &format!("unavailable ({problem})"));
                None
            }
        }
    }

    fn package(
        &self,
        index: usize,
        ready: &[Option<PackageUnit>],
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        root: PackageInput<'_>,
    ) -> Result<PackageUnit, String> {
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
            return Ok(unit);
        }
        let unit = self
            .compile_package(index, &dependencies, bundled, root)?
            .into_objects(session, &package.namespace)?;
        cache.write(&unit);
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
            let id = compilation.sources.add(source.name, source.text)?;
            compilation.parse(id);
            own.push(id);
        }
        if let Some(plan) = root.plan {
            plan.bind(&mut compilation, &own, root.support);
        }
        Ok((compilation, own))
    }
}
