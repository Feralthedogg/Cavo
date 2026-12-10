//! The base library and the database have separate source proofs and native
//! actions. The database object can call the same base symbols as its clients.
use super::{Build, BuildResult, PackageSession, bindings, identity, read, timing, write_owned};
use crate::{
    Compilation,
    driver::incremental::receipt::Action,
    external::Digest,
    mono,
    native::PackageObject,
    stdlib::{
        exports,
        interface::{self, Interface, Library},
    },
};
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    time::Instant,
};

mod install;
pub(in crate::driver) use install::prebuild;
pub(in crate::driver::incremental) use install::source_interfaces;

#[derive(Clone, Copy)]
struct Store<'a> {
    compiler: &'a crate::native::Compiler,
    interfaces: &'a Path,
    toolchain: Digest,
}

#[derive(Default)]
pub(super) struct Demand {
    pub core: bool,
    pub database: Vec<bool>,
    pub app: Vec<bool>,
}

impl Demand {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn read(build: &Build<'_>) -> Self {
        let mut core = false;
        let mut database = Vec::new();
        let mut app = Vec::new();
        if !build.no_std {
            for package in &build.graph.packages {
                let mut syntax = Compilation::default();
                for source in &package.sources {
                    if let Ok(id) = syntax.sources.add(&source.name, source.text.clone()) {
                        syntax.parse(id);
                    }
                }
                let db = syntax.imports_std_module("db")
                    || package.dependencies.values().any(|&i| database[i]);
                let uses_app = crate::stdlib::APP_MODULES
                    .iter()
                    .any(|module| syntax.imports_std_module(module))
                    || package.dependencies.values().any(|&i| app[i]);
                core |= db || uses_app || !crate::stdlib::body_scope::candidate(&syntax);
                database.push(db);
                app.push(uses_app);
            }
        }
        Self {
            core,
            database,
            app,
        }
    }
}

pub(super) struct Unit {
    pub interface: Interface,
    pub object: PackageObject,
}

fn interface_key(library: Library) -> Digest {
    identity("cavo.bundled.interface.v4", &[library.name().as_bytes()])
}

pub(in crate::driver::incremental) fn cached(
    directory: &Path,
    library: Library,
) -> Option<Interface> {
    let bytes = read(&directory.join(library.file()), interface::MAX_BYTES)?;
    Interface::decode(&bytes, interface_key(library), library)
}

fn action_key(
    action: &Path,
    toolchain: Digest,
    interface: &Interface,
    core: Option<&Interface>,
) -> Digest {
    let core = core.map_or(&[][..], |core| core.identity.0.as_slice());
    identity(
        "cavo.native.standard.v2",
        &[
            action
                .file_name()
                .expect("standard action filename")
                .as_encoded_bytes(),
            &toolchain.0,
            &interface.identity.0,
            core,
        ],
    )
}

pub(super) fn load(
    build: &Build<'_>,
    session: &PackageSession<'_>,
    library: Library,
    core: Option<&Interface>,
) -> BuildResult<Unit> {
    let started = Instant::now();
    let store = Store {
        compiler: build.compiler,
        interfaces: build.interfaces,
        toolchain: build
            .compiler
            .standard_cache_identity()
            .ok_or("cannot identify the standard object toolchain")?,
    };
    let donor = std::env::var_os("CAVO_PREBUILT_STD").map(PathBuf::from);
    let installed = donor
        .is_none()
        .then(|| session.installed_standard())
        .flatten()
        .map(|root| {
            // A distribution can host several compiler revisions. This key
            // is also available in bytes 8..40 of the shipped core interface.
            let revision = install::revision(&root);
            let target = install::target(&revision, store.toolchain);
            if target.is_dir() {
                target
            } else if revision.is_dir() {
                revision
            } else {
                root
            }
        });
    let (unit, outcome) =
        if let Some(unit) = local(store, session, library, core, installed.as_deref()) {
            (unit, "hit")
        } else if let Some(source) = donor.as_ref().or(installed.as_ref())
            && let Some(unit) = import(store, session, library, core, source, donor.is_some())
        {
            (unit, "imported")
        } else {
            (build_unit(store, session, library, core)?, "built")
        };
    timing(
        "stdlib",
        &format!("{}-{outcome}", library.label()),
        started.elapsed(),
    );
    Ok(unit)
}

fn local(
    store: Store<'_>,
    session: &PackageSession<'_>,
    library: Library,
    core: Option<&Interface>,
    installed: Option<&Path>,
) -> Option<Unit> {
    let interface = cached(store.interfaces, library)?;
    let action = session.action_path(library.name());
    let record = Action::read(
        &action,
        action_key(&action, store.toolchain, &interface, core),
    )?;
    if !record.data.is_empty() {
        return None;
    }
    // An installed object is immutable input for this invocation. Pin its
    // verified bytes in linker scratch without duplicating it in each project.
    let object = session.object(library.name(), record.object).or_else(|| {
        session.import_object(
            &installed?.join("deps"),
            library.name(),
            record.object,
            false,
        )
    })?;
    object.trace(library.name());
    Some(Unit { interface, object })
}

fn build_unit(
    store: Store<'_>,
    session: &PackageSession<'_>,
    library: Library,
    core: Option<&Interface>,
) -> BuildResult<Unit> {
    let action = session.action_path(library.name());
    let (bytes, artifact) = compile(store, library, core)?;
    let interface = Interface::decode(&bytes, interface_key(library), library)
        .ok_or("invalid generated standard interface")?;
    let object = session.compile(library.name(), &artifact)?;
    write_owned(
        &store.interfaces.join(library.file()),
        &bytes,
        interface::MAGIC,
    );
    Action {
        object: object.key(),
        data: Vec::new(),
    }
    .write(
        &action,
        action_key(&action, store.toolchain, &interface, core),
    );
    Ok(Unit { interface, object })
}

/// A donor is an explicitly selected local compiler cache. Its action must
/// match this compiler, native toolchain, runtime/profile and base interface.
fn import(
    store: Store<'_>,
    session: &PackageSession<'_>,
    library: Library,
    core: Option<&Interface>,
    dir: &Path,
    copy_to_project: bool,
) -> Option<Unit> {
    let bytes = read(
        &dir.join("incremental").join(library.file()),
        interface::MAX_BYTES,
    )?;
    let interface = Interface::decode(&bytes, interface_key(library), library)?;
    let local_action = session.action_path(library.name());
    let key = action_key(&local_action, store.toolchain, &interface, core);
    let dependencies = dir.join("deps");
    let action = Action::read(&dependencies.join(local_action.file_name()?), key)?;
    if !action.data.is_empty() {
        return None;
    }
    let object = session.import_object(
        &dependencies,
        library.name(),
        action.object,
        copy_to_project,
    )?;
    write_owned(
        &store.interfaces.join(library.file()),
        &bytes,
        interface::MAGIC,
    );
    action.write(&local_action, key);
    Some(Unit { interface, object })
}

fn compile(
    store: Store<'_>,
    library: Library,
    core: Option<&Interface>,
) -> Result<(Vec<u8>, crate::codegen::Artifact), String> {
    let mut compilation = Compilation::with_interfaces(core.cloned());
    match library {
        Library::Core => {}
        Library::Database => compilation.load_std_module("db"),
        Library::App => {
            for module in crate::stdlib::APP_MODULES {
                compilation.load_std_module(module);
            }
        }
    }
    let started = Instant::now();
    let provider = exports::library(library, &mut compilation)?;
    timing("check", library.name(), started.elapsed());
    let (artifact, image) = lower(store, &compilation, &provider, library.name())?;
    if super::super::trace() {
        eprintln!(
            "cavo cache: {} exports {} functions, {} image entries",
            library.name(),
            provider.roots.len(),
            image.len()
        );
    }
    let declarations = provider
        .roots
        .iter()
        .map(|root| (root.definition, false))
        .chain(image.into_iter().map(|id| (id, true)));
    let bytes = Interface::encode(
        compilation
            .stdlib_files
            .iter()
            .map(|&id| compilation.sources.file(id).path.as_path()),
        declarations.map(|(definition, image)| {
            let span = provider.hir.definitions[definition].span;
            (
                compilation
                    .sources
                    .file(span.file)
                    .path
                    .to_string_lossy()
                    .into_owned(),
                span.start,
                image,
            )
        }),
        interface_key(library),
    )
    .ok_or("no eligible standard library exports")?;
    Ok((bytes, artifact))
}

fn lower(
    store: Store<'_>,
    compilation: &Compilation,
    provider: &exports::Provider,
    name: &str,
) -> Result<(crate::codegen::Artifact, BTreeSet<crate::hir::DefId>), String> {
    let started = Instant::now();
    let mut program = crate::codegen::PackageProgram::specialize(
        &provider.hir,
        &provider.roots,
        mono::Context {
            symbols: &compilation.symbols,
            sources: &compilation.sources,
            external: &[],
        },
        &provider.image,
        None,
        provider.liveness.as_ref(),
    )
    .map_err(|error| super::source_error(compilation, error.span, &error))?;
    timing("mono", name, started.elapsed());
    let mut bindings = bindings(compilation, &program, &[], false, &provider.image)?;
    bindings.shared_task_context = name == Library::Database.name();
    let mut image = BTreeSet::new();
    for instance in &program.instances {
        let definition = instance.key.definition;
        if provider.image.contains(&definition) {
            let symbol = super::link_symbol(&provider.hir, &compilation.symbols, definition)?;
            bindings.imports.insert(instance.definition, symbol);
            image.insert(definition);
        }
    }
    let started = Instant::now();
    let ir = store
        .compiler
        .emit_package_unit(&mut program, &compilation.symbols, false, &bindings)
        .map_err(|error| super::emission_error(compilation, error))?;
    timing("ir", name, started.elapsed());
    Ok((ir, image))
}

/// UnitBindings includes declarations even when no reachable code calls them.
/// LLVM declares a link symbol only when the unit actually uses that import.
pub(super) fn required(
    compilation: &Compilation,
    hir: &crate::hir::Program,
    bindings: &crate::codegen::UnitBindings,
    ir: &str,
) -> u8 {
    let imports = bindings
        .imports
        .iter()
        .filter_map(|(&id, name)| {
            let path = compilation
                .sources
                .file(hir.definitions[id].span.file)
                .path
                .to_str()?;
            let interface = compilation
                .bundled_interfaces
                .iter()
                .find(|i| i.contains(path))?;
            Some((name.as_str(), interface.library.flag()))
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    if imports.is_empty() {
        return 0;
    }
    ir.lines()
        .filter(|line| line.starts_with("declare "))
        .filter_map(|line| {
            let (_, symbol) = line.split_once('@')?;
            imports.get(symbol.split_once('(')?.0)
        })
        .fold(0, |mask, &flag| mask | flag)
}
