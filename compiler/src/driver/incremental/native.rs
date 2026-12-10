//! Plan verified native package builds and link the executable image.
use super::{
    frontend::{dependencies, write_owned},
    generics, identity, read, timing,
};
use crate::{
    Compilation,
    codegen::UnitBindings,
    external::Digest,
    modular::capsule::NativeView,
    mono::native::Request,
    native::{Compiler, PackageObject, PackageSession},
    packages::Graph,
    stdlib::interface::Library,
};
use std::{collections::BTreeSet, path::Path, time::Instant};

pub(super) mod bundled;
mod cache;
mod entry;
mod error;
pub(super) mod functions;
mod package;
pub(super) mod root;
pub(super) mod schedule;
pub(super) mod stdlib;
mod symbols;

use bundled::Bundled;
use cache::PackageUnit;
pub(in crate::driver) use error::BuildError;
pub(super) use error::BuildResult;
use package::{PackageInput, StandardUnits};
use root::{BodyScope, Plan, RootSyntax};
pub(in crate::driver) use stdlib::prebuild as prebuild_standard;
use symbols::{bindings, link_symbol};

pub(in crate::driver) struct Build<'a> {
    pub compiler: &'a Compiler,
    pub graph: &'a Graph,
    pub interfaces: &'a Path,
    pub objects: &'a Path,
    pub output: &'a Path,
    pub toolchain: Digest,
    pub previous_link: Option<Digest>,
    pub no_std: bool,
    pub progress: &'a crate::progress::Progress,
    pub package_progress: crate::progress::IndexedBatch<'a>,
}

impl Build<'_> {
    pub fn execute(&self) -> BuildResult<Option<Digest>> {
        self.progress.phase("Planning package build");
        let session = self
            .compiler
            .package_session(self.objects, self.toolchain, self.output)?;
        let bundled = Bundled::new(self.interfaces);
        let syntax = RootSyntax::read(self.graph);
        let mut plan = syntax
            .as_ref()
            .and_then(|syntax| syntax.plan(BodyScope::EntryAndHandlers));
        let request = stdlib::Demand::read(self);
        if request.core {
            self.progress.phase("Preparing standard library");
            let syntax = syntax.filter(|_| plan.as_ref().is_some_and(Plan::has_bodies));
            let core = self.standard(&session, Library::Core, None)?;
            match self.link_with_standard(
                &session,
                &bundled,
                syntax,
                &mut plan,
                &request,
                core.as_ref(),
            ) {
                Ok(link) => return Ok(link),
                Err(BuildError::Retry(problem)) => {
                    trace_package("stdlib", &format!("source fallback ({problem})"))
                }
                Err(error) => return Err(error),
            }
        } else {
            drop(syntax);
        }
        let empty = stdlib::Demand::empty();
        if let Some(plan) = &plan {
            match self.link(&session, &bundled, Some(plan), &empty, None) {
                Ok(link) => return Ok(link),
                Err(BuildError::Retry(problem)) => {
                    trace_package("root", &format!("source fallback ({problem})"))
                }
                Err(error) => return Err(error),
            }
        }
        self.link(&session, &bundled, None, &empty, None)
    }

    fn link_with_standard(
        &self,
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        syntax: Option<RootSyntax<'_>>,
        plan: &mut Option<Plan>,
        demand: &stdlib::Demand,
        core: Option<&stdlib::Unit>,
    ) -> BuildResult<Option<Digest>> {
        if let Some(syntax) = syntax {
            if plan.as_ref().is_some_and(Plan::has_entry) {
                match self.link(session, bundled, plan.as_ref(), demand, core) {
                    Ok(link) => return Ok(link),
                    Err(BuildError::Retry(problem)) => {
                        trace_package("root", &format!("entry scope retry ({problem})"))
                    }
                    Err(error) => return Err(error),
                }
                *plan = syntax.plan(BodyScope::Handlers);
            }
            match self.link(session, bundled, plan.as_ref(), demand, core) {
                Ok(link) => return Ok(link),
                Err(BuildError::Retry(problem)) => {
                    trace_package("root", &format!("function scope retry ({problem})"))
                }
                Err(error) => return Err(error),
            }
            *plan = syntax.plan(BodyScope::Image);
        }
        self.link(session, bundled, plan.as_ref(), demand, core)
    }

    fn link(
        &self,
        session: &PackageSession<'_>,
        bundled: &Bundled<'_>,
        plan: Option<&Plan>,
        demand: &stdlib::Demand,
        core: Option<&stdlib::Unit>,
    ) -> BuildResult<Option<Digest>> {
        let started = Instant::now();
        let (units, standard) = self.packages(session, bundled, plan, demand, core)?;
        timing("packages", "wall", started.elapsed());
        let mut inputs = LinkInputs::from_packages(units, self.graph.root);
        self.progress.phase("Specializing functions and generics");
        let separated = plan.filter(|p| p.has_bodies());
        let started = Instant::now();
        if let Some(plan) = separated {
            inputs.extend_functions(self, session, plan, core, &standard)?;
        }
        let view = plan.map(|plan| plan.view.as_ref());
        inputs.objects.extend(generics::build(
            self,
            session,
            bundled,
            &inputs.interfaces,
            &inputs.instances,
            view,
        )?);
        if let Some(view) = view {
            generics::verify_unused(
                self,
                session,
                bundled,
                view,
                inputs.root_object,
                &inputs.instances,
            )?;
        }
        timing("instances", "wall", started.elapsed());
        inputs.extend_standard(standard, core);
        if let Some(plan) = plan {
            inputs.objects.extend(plan.object(session)?);
        }
        let link = session.link(inputs.objects, self.previous_link)?;
        if !inputs.source_check_clean {
            return Ok(link);
        }
        super::frontend::record_native_check(self.interfaces, self.graph, self.no_std);
        if let Some(plan) = separated {
            let deps = dependencies(self.graph, &self.graph.packages[self.graph.root]);
            super::frontend::functions::seed_native(
                self.interfaces,
                self.graph,
                self.no_std,
                plan,
                deps.iter()
                    .map(|&id| (id, &inputs.interfaces[id].interface.digest)),
                &inputs.helpers,
            );
        }
        Ok(link)
    }
}

// Objects enter in dependency order, with executable body and generic units
// appended before the standard-library providers and format data.
struct LinkInputs {
    interfaces: Vec<NativeView>,
    objects: Vec<PackageObject>,
    instances: BTreeSet<Request>,
    standard_imports: u8,
    root_object: Digest,
    shared_reclaim: bool,
    entry_callees: entry::Catalog,
    helpers: BTreeSet<u16>,
    source_check_clean: bool,
}

impl LinkInputs {
    fn from_packages(mut packages: Vec<PackageUnit>, root_index: usize) -> Self {
        let root = &mut packages[root_index].objects;
        let mut inputs = Self {
            interfaces: Vec::new(),
            objects: Vec::new(),
            instances: BTreeSet::new(),
            standard_imports: 0,
            root_object: root.core.key(),
            shared_reclaim: root.shared_reclaim,
            entry_callees: std::mem::take(&mut root.entry_callees),
            helpers: std::mem::take(&mut root.helpers),
            source_check_clean: true,
        };
        for unit in packages {
            inputs.source_check_clean &= unit.source_check_clean;
            inputs.standard_imports |= unit.objects.standard_imports;
            inputs.interfaces.push(unit.view);
            inputs.objects.push(unit.objects.core);
            inputs
                .objects
                .extend(unit.objects.bodies.into_iter().map(|(_, body)| body));
            inputs.instances.extend(unit.instances);
        }
        inputs
    }

    fn extend_functions(
        &mut self,
        build: &Build<'_>,
        session: &PackageSession<'_>,
        plan: &Plan,
        core: Option<&stdlib::Unit>,
        standard: &StandardUnits,
    ) -> BuildResult<()> {
        let input = PackageInput {
            plan: Some(plan),
            core: core.map(|unit| &unit.interface),
            database: standard.database.as_ref().map(|unit| &unit.interface),
            app: standard.app.as_ref().map(|unit| &unit.interface),
            support: false,
            shared_reclaim: self.shared_reclaim,
            entry_callees: Some(&self.entry_callees),
        };
        let graph = build.graph;
        let deps: Vec<_> = dependencies(graph, &graph.packages[graph.root])
            .into_iter()
            .map(|id| (id, &self.interfaces[id]))
            .collect();
        for unit in functions::build(build, session, plan, input, &deps, &self.helpers)? {
            self.source_check_clean &= unit.source_check_clean;
            self.standard_imports |= unit.standard;
            self.instances.extend(unit.instances);
            self.objects.push(unit.object);
        }
        Ok(())
    }

    fn extend_standard(&mut self, standard: StandardUnits, core: Option<&stdlib::Unit>) {
        if let Some(database) = standard.database
            && self.standard_imports & Library::Database.flag() != 0
        {
            self.objects.push(database.object);
            self.standard_imports |= Library::Core.flag();
        }
        if let Some(app) = standard.app
            && self.standard_imports & Library::App.flag() != 0
        {
            self.objects.push(app.object);
            self.standard_imports |= Library::Core.flag();
        }
        if let Some(core) = core
            && self.standard_imports & Library::Core.flag() != 0
        {
            self.objects.push(core.object.clone());
        }
    }
}

fn emission_error(compilation: &Compilation, error: crate::native::Error) -> String {
    match error.span {
        Some(span) => source_error(compilation, span, &error),
        None => error.to_string(),
    }
}

fn source_error(
    compilation: &Compilation,
    span: crate::source::Span,
    error: &impl std::fmt::Display,
) -> String {
    let source = compilation.sources.file(span.file);
    let (line, col) = source.location(span.start);
    format!("{}:{line}:{col}: {error}", source.path.display())
}

fn trace_package(name: &str, outcome: &str) {
    if super::trace() {
        eprintln!("cavo cache: native package {name} {outcome}");
    }
}
