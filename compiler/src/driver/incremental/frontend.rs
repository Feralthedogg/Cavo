pub(super) mod functions;
use super::{
    codec::{MAX_FILE, Record},
    enabled, graph_fields, identity, read, trace,
};
use crate::{
    Compilation,
    driver::{Emit, Mode, options::Options, outputs},
    external::Digest,
    modular::capsule::CheckedInterface,
    packages::{Graph, Package},
};
use std::{
    collections::BTreeSet,
    io::{self, Write},
    path::Path,
    sync::OnceLock,
    time::Instant,
};

pub(in crate::driver) fn check(
    options: &Options,
    graph: &Graph,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<Option<u8>> {
    if !eligible(options) || graph.validate_namespaces().is_err() {
        return Ok(None);
    }
    let Some(root) = graph.lock_path.parent() else {
        return Ok(None);
    };
    let Ok(store) = outputs::Store::open(root) else {
        return Ok(None);
    };
    let Ok(directory) = store.cache_directory("incremental") else {
        return Ok(None);
    };
    let receipt = RootCheck::new(&directory, graph);
    let whole_key = whole_key(graph, options.no_std);
    if let Some(mir) = receipt.read(whole_key) {
        if trace() {
            writeln!(error, "cavo cache: whole-graph check hit")?;
        }
        success(graph, mir, output)?;
        return Ok(Some(0));
    }
    let mut checker = Checker {
        graph,
        directory: &directory,
        no_std: options.no_std,
        ready: &[],
    };
    let started = Instant::now();
    let ready = match checker.packages() {
        Ok(ready) => ready,
        Err(index) => {
            if trace() {
                writeln!(
                    error,
                    "cavo cache: package {} requires full check",
                    graph.packages[index].manifest.name
                )?;
            }
            return receipt
                .compile_full(whole_key, options, graph, output, error)
                .map(Some);
        }
    };
    super::timing("dependencies", "wall", started.elapsed());
    checker.ready = &ready;
    if trace() {
        for (index, package) in graph.packages.iter().take(graph.root).enumerate() {
            let entry = checker.checked(index);
            let action = if entry.record.is_some() {
                "hit"
            } else {
                "checked"
            };
            writeln!(
                error,
                "cavo cache: package {} {action} ({})",
                package.manifest.name, entry.digest
            )?;
        }
    }
    let Some(mir) = checker.root(&receipt, error)? else {
        return receipt
            .compile_full(whole_key, options, graph, output, error)
            .map(Some);
    };
    success(graph, mir, output)?;
    Ok(Some(0))
}

fn success(graph: &Graph, mir: bool, output: &mut dyn Write) -> io::Result<()> {
    let files = graph
        .packages
        .iter()
        .map(|p| p.sources.len())
        .sum::<usize>();
    crate::driver::check_success(files, mir, output)
}

pub(super) const CHECK_MAGIC: &[u8; 8] = b"CAVOCHK1";

struct RootCheck {
    path: std::path::PathBuf,
}

impl RootCheck {
    fn new(directory: &Path, graph: &Graph) -> Self {
        let name = &graph.packages[graph.root].namespace;
        Self {
            path: directory.join(format!("{name}.check")),
        }
    }

    fn read(&self, key: Digest) -> Option<bool> {
        let bytes = read(&self.path, 41)?;
        (bytes.len() == 41
            && bytes[..8] == CHECK_MAGIC[..]
            && bytes[8..40] == key.0
            && bytes[40] < 2)
            .then(|| bytes[40] == 1)
    }

    fn write(&self, key: Digest, mir: bool) {
        let mut data = CHECK_MAGIC.to_vec();
        data.extend_from_slice(&key.0);
        data.push(u8::from(mir));
        write_owned(&self.path, &data, CHECK_MAGIC);
    }

    fn compile_full(
        &self,
        key: Digest,
        options: &Options,
        graph: &Graph,
        output: &mut dyn Write,
        error: &mut dyn Write,
    ) -> io::Result<u8> {
        let Some((mut compilation, count)) =
            crate::driver::load_inputs(options, Some(graph), None, output, error)?
        else {
            return Ok(2);
        };
        let status =
            crate::driver::compile_output(&mut compilation, options, count, output, error)?;
        if status == 0 && compilation.warnings.is_empty() {
            self.write(key, compilation.mir_analysis.is_some());
        }
        Ok(status)
    }
}

fn whole_key(graph: &Graph, no_std: bool) -> Digest {
    let flag = [u8::from(!no_std)];
    let mut fields = graph_fields(graph);
    fields.push(&flag);
    identity("cavo.checked.graph.v1", &fields)
}

/// Every package and deferred root template has passed the warning-free
/// native check by this point. This receipt is for this exact source graph.
pub(in crate::driver) fn record_native_check(directory: &Path, graph: &Graph, no_std: bool) {
    RootCheck::new(directory, graph).write(whole_key(graph, no_std), true);
}

pub(super) fn write_owned(path: &Path, bytes: &[u8], magic: &[u8]) {
    if !path.exists() || read(path, MAX_FILE).is_some_and(|data| data.starts_with(magic)) {
        let _ = crate::artifact::atomic_bytes(path, bytes);
    }
}

fn eligible(options: &Options) -> bool {
    enabled()
        && options.mode == Mode::Check
        && options.emit == Emit::None
        && options.contract_report.is_none()
        && !options.deny_local_assume
        && options.modules.is_empty()
        && options.summary_paths.is_empty()
        && options.trusted.is_empty()
}

struct Checked {
    digest: Digest,
    record: Option<Record>,
    interface: OnceLock<Option<CheckedInterface>>,
}

impl Checked {
    fn load(&self, namespace: &str, compilation: &mut Compilation) -> Option<()> {
        self.interface
            .get_or_init(|| self.record.as_ref()?.decode(namespace))
            .as_ref()?
            .load_into(compilation)
            .ok()
    }
}

#[derive(Clone, Copy)]
struct Checker<'a> {
    graph: &'a Graph,
    directory: &'a Path,
    no_std: bool,
    ready: &'a [Option<Checked>],
}

impl Checker<'_> {
    fn checked(&self, index: usize) -> &Checked {
        self.ready[index]
            .as_ref()
            .expect("checked package dependency")
    }

    fn packages(&self) -> Result<Vec<Option<Checked>>, usize> {
        let edges: Vec<Vec<_>> = self.graph.packages[..self.graph.root]
            .iter()
            .map(|p| p.dependencies.values().copied().collect())
            .collect();
        if edges.is_empty() {
            return Ok(Vec::new());
        }
        let packages =
            super::native::schedule::run(&edges, super::workers(edges.len()), |index, ready| {
                let started = Instant::now();
                let result = Checker { ready, ..*self }.package(index).ok_or(index);
                super::timing(
                    "check",
                    &self.graph.packages[index].manifest.name,
                    started.elapsed(),
                );
                result
            })?;
        Ok(packages.into_iter().map(Some).collect())
    }

    fn root(&self, receipt: &RootCheck, error: &mut dyn Write) -> io::Result<Option<bool>> {
        let package = &self.graph.packages[self.graph.root];
        let dependencies = self.dependencies(package);
        let key = self.key(package, &dependencies);
        let cached = receipt.read(key);
        let Some(mir) = cached
            .or_else(|| functions::check(self, &dependencies, error))
            .or_else(|| self.check_root(&dependencies, error))
        else {
            return Ok(None);
        };
        if cached.is_none() {
            receipt.write(key, mir);
        }
        if trace() {
            let outcome = if cached.is_some() { "hit" } else { "checked" };
            writeln!(
                error,
                "cavo cache: package {} {outcome}",
                package.manifest.name
            )?;
        }
        Ok(Some(mir))
    }

    fn package(&self, index: usize) -> Option<Checked> {
        let package = &self.graph.packages[index];
        let dependencies = self.dependencies(package);
        let key = self.key(package, &dependencies);
        let path = self.directory.join(format!("{}.cavi", package.namespace));
        let native_path = self
            .directory
            .join(format!("{}.native.cavi", package.namespace));
        // Native interfaces can retain image-owned implementations. When both
        // views match, the last split build certified callers against this view.
        let record = [&native_path, &path]
            .into_iter()
            .find_map(|path| read(path, MAX_FILE).and_then(|bytes| Record::for_check(bytes, key)));
        if let Some(record) = record {
            return Some(Checked {
                digest: record.interface,
                record: Some(record),
                interface: OnceLock::new(),
            });
        }
        let interface = self.compile(index, &dependencies)?;
        if let Some(bytes) = Record::write(key, &interface) {
            write_owned(&path, &bytes, b"CAVI\x01");
        }
        Some(Checked {
            digest: interface.digest,
            record: None,
            interface: OnceLock::from(Some(interface)),
        })
    }

    fn dependencies(&self, package: &Package) -> BTreeSet<usize> {
        dependencies(self.graph, package)
    }

    fn key(&self, package: &Package, dependencies: &BTreeSet<usize>) -> Digest {
        interface_key(
            self.graph,
            package,
            self.no_std,
            dependencies
                .iter()
                .map(|&index| (index, &self.checked(index).digest)),
        )
    }

    fn compile(&self, index: usize, dependencies: &BTreeSet<usize>) -> Option<CheckedInterface> {
        let (mut compilation, files) = self.inputs(index, dependencies)?;
        CheckedInterface::check(&mut compilation, &files).ok()
    }

    fn check_root(&self, dependencies: &BTreeSet<usize>, error: &mut dyn Write) -> Option<bool> {
        let (mut compilation, files) = self.inputs(self.graph.root, dependencies)?;
        if !CheckedInterface::can_separate(&compilation, &files) {
            return None;
        }
        if compilation.check().is_none() {
            if trace()
                && let Some(diag) = compilation.diagnostics.first()
            {
                let _ = writeln!(
                    error,
                    "cavo cache: root separate check fallback ({}: {})",
                    diag.code, diag.message
                );
            }
            return None;
        }
        if trace() && compilation.warnings.is_empty() {
            let has_library = |library| {
                compilation
                    .bundled_interfaces
                    .iter()
                    .any(|i| i.library == library)
            };
            if compilation.stdlib_imported.contains("db")
                && has_library(crate::stdlib::interface::Library::Database)
            {
                let _ = writeln!(error, "cavo cache: stdlib-db interface hit");
            }
            if crate::stdlib::APP_MODULES
                .iter()
                .any(|module| compilation.stdlib_imported.contains(module))
                && has_library(crate::stdlib::interface::Library::App)
            {
                let _ = writeln!(error, "cavo cache: stdlib-app interface hit");
            }
        }
        compilation
            .warnings
            .is_empty()
            .then_some(compilation.mir_analysis.is_some())
    }

    fn inputs(
        &self,
        index: usize,
        dependencies: &BTreeSet<usize>,
    ) -> Option<(Compilation, Vec<crate::source::FileId>)> {
        let mut compilation = if self.no_std {
            Compilation::default()
        } else {
            Compilation::with_interfaces(
                crate::stdlib::interface::Library::ALL
                    .into_iter()
                    .filter_map(|library| super::native::stdlib::cached(self.directory, library)),
            )
        };
        for &dependency in dependencies {
            let package = &self.graph.packages[dependency];
            self.checked(dependency)
                .load(&package.namespace, &mut compilation)?;
        }
        let sources = self.graph.package_sources(index).ok()?;
        let mut files = Vec::with_capacity(sources.len());
        for source in sources {
            let id = compilation.sources.add(source.name, source.text).ok()?;
            compilation.parse(id);
            files.push(id);
        }
        Some((compilation, files))
    }
}

pub(super) fn dependencies(graph: &Graph, package: &Package) -> BTreeSet<usize> {
    let mut all = BTreeSet::new();
    let mut pending: Vec<_> = package.dependencies.values().copied().collect();
    while let Some(index) = pending.pop() {
        if all.insert(index) {
            pending.extend(graph.packages[index].dependencies.values().copied());
        }
    }
    all
}

pub(super) fn interface_key<'a>(
    graph: &'a Graph,
    package: &'a Package,
    no_std: bool,
    interfaces: impl Iterator<Item = (usize, &'a Digest)>,
) -> Digest {
    interface_key_for(
        graph,
        package,
        no_std,
        package.digest.as_bytes(),
        interfaces,
    )
}

pub(super) fn interface_key_for<'a>(
    graph: &'a Graph,
    package: &'a Package,
    no_std: bool,
    sources: &[u8],
    interfaces: impl Iterator<Item = (usize, &'a Digest)>,
) -> Digest {
    let std = [u8::from(!no_std)];
    let mut fields = vec![std.as_slice(), package.namespace.as_bytes(), sources];
    for (alias, &id) in &package.dependencies {
        fields.extend([alias.as_bytes(), graph.packages[id].namespace.as_bytes()]);
    }
    for (dependency, digest) in interfaces {
        fields.extend([graph.packages[dependency].namespace.as_bytes(), &digest.0]);
    }
    identity("cavo.package.check.v1", &fields)
}
