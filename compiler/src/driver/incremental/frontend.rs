pub(super) mod functions;
use super::{
    codec::{MAX_FILE, Record},
    enabled, graph_fields, identity, read,
    receipt::{CheckReceipt, warning_text},
    trace,
};
use crate::{
    Compilation,
    driver::{Emit, Mode, options::Options, outputs},
    external::Digest,
    modular::capsule::CheckedInterface,
    packages::{Graph, Package},
    stdlib::interface::Interface,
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
    if let Some(mir) = receipt.replay_graph(whole_key, graph, error)? {
        options.progress.phase("Reusing cached check");
        success(graph, mir, output)?;
        return Ok(Some(0));
    }
    let standard = OnceLock::new();
    let mut checker = Checker {
        graph,
        project: root,
        directory: &directory,
        no_std: options.no_std,
        standard: &standard,
        ready: &[],
    };
    let started = Instant::now();
    let ready = match checker.packages(&options.progress) {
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
    options.progress.phase("Checking root package");
    let Some(mir) = checker.root(&receipt, whole_key, error)? else {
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
        let bytes = read(&self.path, CheckReceipt::SCOPED_BYTES)?;
        let receipt = CheckReceipt::decode(&bytes)?;
        (receipt.scoped_key.unwrap_or(receipt.key) == key).then_some(receipt.mir)
    }

    fn replay_graph(
        &self,
        key: Digest,
        graph: &Graph,
        error: &mut dyn Write,
    ) -> io::Result<Option<bool>> {
        let bytes = read(&self.path, CheckReceipt::MAX_BYTES);
        let Some(receipt) = bytes.as_deref().and_then(CheckReceipt::decode) else {
            return Ok(None);
        };
        let key = if receipt.warnings.is_empty() {
            key
        } else {
            warning_key(graph, key)
        };
        if receipt.key != key {
            return Ok(None);
        }
        if trace() {
            writeln!(error, "cavo cache: whole-graph check hit")?;
        }
        error.write_all(receipt.warnings.as_bytes())?;
        Ok(Some(receipt.mir))
    }

    fn write_clean(&self, key: Digest, mir: bool, scoped_key: Option<Digest>) {
        CheckReceipt::write_clean(&self.path, key, mir, scoped_key);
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
        if status == 0 {
            self.write_full(key, graph, &compilation);
        }
        Ok(status)
    }

    fn write_full(&self, key: Digest, graph: &Graph, compilation: &Compilation) {
        if let Some(warnings) = warning_text(compilation) {
            self.write_with_warnings(key, graph, compilation.mir_analysis.is_some(), &warnings);
        }
    }

    fn write_with_warnings(&self, key: Digest, graph: &Graph, mir: bool, warnings: &str) {
        if warnings.is_empty() {
            self.write_clean(key, mir, None);
        } else {
            CheckReceipt::write_warnings(&self.path, warning_key(graph, key), mir, warnings);
        }
    }
}

fn whole_key(graph: &Graph, no_std: bool) -> Digest {
    let flag = [u8::from(!no_std)];
    let mut fields = graph_fields(graph);
    fields.push(&flag);
    identity("cavo.checked.graph.v2", &fields)
}

// The rendered diagnostics include the original absolute paths.
pub(in crate::driver) fn warning_key(graph: &Graph, key: Digest) -> Digest {
    let mut fields = Vec::with_capacity(graph.packages.len() + 1);
    fields.push(key.0.as_slice());
    fields.extend(
        graph
            .packages
            .iter()
            .map(|package| package.directory.as_os_str().as_encoded_bytes()),
    );
    identity("cavo.checked.graph.warnings.v1", &fields)
}

/// The caller has checked source-level diagnostics in every native unit.
pub(super) fn record_native_check(directory: &Path, graph: &Graph, no_std: bool) {
    let receipt = RootCheck::new(directory, graph);
    let key = whole_key(graph, no_std);
    let existing = read(&receipt.path, CheckReceipt::MAX_BYTES);
    let cached = existing.as_deref().and_then(CheckReceipt::decode);
    if cached.as_ref().is_some_and(|cached| {
        if cached.warnings.is_empty() {
            cached.mir && cached.key == key
        } else {
            cached.key == warning_key(graph, key)
        }
    }) {
        return;
    }
    let scoped_key = cached
        .filter(|cached| cached.mir)
        .and_then(|cached| cached.scoped_key);
    receipt.write_clean(key, true, scoped_key);
}

pub(super) fn write_owned(path: &Path, bytes: &[u8], magic: &[u8]) -> bool {
    (!path.exists() || read(path, MAX_FILE).is_some_and(|data| data.starts_with(magic)))
        && crate::artifact::atomic_bytes(path, bytes).is_ok()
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
    project: &'a Path,
    directory: &'a Path,
    no_std: bool,
    standard: &'a OnceLock<Vec<Interface>>,
    ready: &'a [Option<Checked>],
}

impl Checker<'_> {
    fn checked(&self, index: usize) -> &Checked {
        self.ready[index]
            .as_ref()
            .expect("checked package dependency")
    }

    fn packages(
        &self,
        progress: &crate::progress::Progress,
    ) -> Result<Vec<Option<Checked>>, usize> {
        let edges: Vec<Vec<_>> = self.graph.packages[..self.graph.root]
            .iter()
            .map(|p| p.dependencies.values().copied().collect())
            .collect();
        if edges.is_empty() {
            return Ok(Vec::new());
        }
        let batch = progress.batch("Checking dependencies", edges.len());
        let packages =
            super::native::schedule::run(&edges, super::workers(edges.len()), |index, ready| {
                let started = Instant::now();
                let result = Checker { ready, ..*self }.package(index).ok_or(index);
                super::timing(
                    "check",
                    &self.graph.packages[index].manifest.name,
                    started.elapsed(),
                );
                if let Ok(entry) = &result {
                    batch.completed(entry.record.is_some());
                }
                result
            })?;
        Ok(packages.into_iter().map(Some).collect())
    }

    fn root(
        &self,
        receipt: &RootCheck,
        whole_key: Digest,
        error: &mut dyn Write,
    ) -> io::Result<Option<bool>> {
        let package = &self.graph.packages[self.graph.root];
        let dependencies = self.dependencies(package);
        let key = self.key(package, &dependencies);
        let cached = receipt.read(key);
        let mir = if let Some(mir) = cached {
            receipt.write_clean(whole_key, mir, Some(key));
            mir
        } else if let Some(warnings) = functions::check(self, &dependencies, error) {
            if warnings.is_empty() {
                receipt.write_clean(whole_key, true, Some(key));
            } else {
                error.write_all(warnings.as_bytes())?;
                receipt.write_with_warnings(whole_key, self.graph, true, &warnings);
            }
            true
        } else {
            let Some(compilation) = self.check_root(&dependencies, error) else {
                return Ok(None);
            };
            self.record_root_check(receipt, whole_key, key, &compilation, error)?
        };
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
        let mut requires_full_check = false;
        for candidate in [&native_path, &path] {
            let Some(record) =
                read(candidate, MAX_FILE).and_then(|bytes| Record::for_source_key(bytes, key))
            else {
                continue;
            };
            if record.source_check_clean() {
                return Some(Checked {
                    digest: record.interface,
                    record: Some(record),
                    interface: OnceLock::new(),
                });
            }
            requires_full_check = true;
        }
        if requires_full_check {
            // The whole-source check will render the package's diagnostics.
            return None;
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

    fn check_root(
        &self,
        dependencies: &BTreeSet<usize>,
        error: &mut dyn Write,
    ) -> Option<Compilation> {
        let (mut compilation, files) = self.inputs(self.graph.root, dependencies)?;
        if !CheckedInterface::can_separate(&compilation, &files) {
            return None;
        }
        if compilation.check_semantics().is_none() {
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
        if compilation.warnings.iter().any(|warning| {
            !matches!(
                warning.code,
                "W-MIR-BORROW-COVERAGE" | "W-MIR-EFFECT-COVERAGE"
            )
        }) {
            return None;
        }
        if trace() {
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
        Some(compilation)
    }

    fn record_root_check(
        &self,
        receipt: &RootCheck,
        whole_key: Digest,
        scoped_key: Digest,
        compilation: &Compilation,
        error: &mut dyn Write,
    ) -> io::Result<bool> {
        let mir = compilation.mir_analysis.is_some();
        if compilation.warnings.is_empty() {
            receipt.write_clean(whole_key, mir, Some(scoped_key));
        } else {
            for warning in &compilation.warnings {
                error.write_all(warning.render(&compilation.sources).as_bytes())?;
            }
            receipt.write_full(whole_key, self.graph, compilation);
        }
        Ok(mir)
    }

    fn inputs(
        &self,
        index: usize,
        dependencies: &BTreeSet<usize>,
    ) -> Option<(Compilation, Vec<crate::source::FileId>)> {
        let mut compilation = if self.no_std {
            Compilation::default()
        } else {
            // A source receipt hit never needs to read the SDK. Misses among
            // parallel packages share the same standard interfaces.
            let standard = self.standard.get_or_init(|| {
                super::native::stdlib::source_interfaces(self.directory, self.project)
            });
            Compilation::with_interfaces(standard.iter().cloned())
        };
        for &dependency in dependencies {
            let package = &self.graph.packages[dependency];
            self.checked(dependency)
                .load(&package.namespace, &mut compilation)?;
        }
        let sources = self.graph.package_sources(index).ok()?;
        let mut files = Vec::with_capacity(sources.len());
        for source in sources {
            let id = source.add_to(&mut compilation.sources).ok()?;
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
