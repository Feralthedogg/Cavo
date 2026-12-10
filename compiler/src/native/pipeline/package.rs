//! Native object generation and image publication for a package build.
use super::{
    LinkCache, PackageObject, RuntimeSupport, compile_ir, compile_units, link_executable,
    machine_arguments, objects, output_path, publish,
};
use crate::{
    build_cache::{timing, workers},
    codegen,
    external::Digest,
    native::{Compiler, Error, Optimization, failure, scratch},
};
use std::{
    path::{Path, PathBuf},
    sync::{Condvar, Mutex},
    time::Instant,
};

/// Owns scratch-backed package objects until the final image is published.
pub(crate) struct PackageSession<'a> {
    compiler: &'a Compiler,
    cache: objects::Objects<'a>,
    output: PathBuf,
    scratch: scratch::Scratch,
    object_workers: ObjectWorkers,
}

// Packages can build in parallel and each package can submit several LLVM
// units. Share one limit at the cache-miss boundary for the whole session.
struct ObjectWorkers {
    available: Mutex<usize>,
    ready: Condvar,
}

impl ObjectWorkers {
    fn new() -> Self {
        Self {
            available: Mutex::new(workers(usize::MAX)),
            ready: Condvar::new(),
        }
    }

    fn acquire(&self) -> ObjectPermit<'_> {
        let available = self.available.lock().unwrap();
        let mut available = self
            .ready
            .wait_while(available, |count| *count == 0)
            .unwrap();
        *available -= 1;
        ObjectPermit(self)
    }
}

struct ObjectPermit<'a>(&'a ObjectWorkers);

impl Drop for ObjectPermit<'_> {
    fn drop(&mut self) {
        *self.0.available.lock().unwrap() += 1;
        self.0.ready.notify_one();
    }
}

impl<'a> PackageSession<'a> {
    /// Build both members of an SDK bundle in private scratch on this volume.
    /// A concurrent publisher can win the rename. The caller verifies the
    /// winning revision before accepting it.
    pub fn publish_bundle(
        path: &Path,
        populate: impl FnOnce(&Path) -> Result<(), String>,
    ) -> Result<(), String> {
        let scratch = scratch::Scratch::new(path.parent().ok_or("SDK bundle has no parent")?)
            .map_err(|e| e.to_string())?;
        let staged = scratch.file("bundle");
        std::fs::create_dir(&staged).map_err(|e| e.to_string())?;
        populate(&staged)?;
        match std::fs::rename(&staged, path) {
            Ok(()) => Ok(()),
            Err(_) if path.is_dir() => Ok(()),
            Err(e) => Err(e.to_string()),
        }
    }

    pub(in crate::native) fn new(
        compiler: &'a Compiler,
        directory: &'a Path,
        toolchain: Digest,
        output: &Path,
    ) -> Result<Self, Error> {
        let output = output_path(output)?;
        let scratch = scratch::Scratch::new(output.parent().expect("validated output path"))?;
        let cache = objects::Objects {
            directory,
            toolchain,
            profile: compiler.options.optimization.profile(),
            runtime: compiler.options.runtime,
        };
        Ok(Self {
            compiler,
            cache,
            output,
            scratch,
            object_workers: ObjectWorkers::new(),
        })
    }

    pub fn installed_standard(&self) -> Option<PathBuf> {
        self.compiler
            .sdk()
            .ok()?
            .map(|sdk| sdk.root.join("lib/cavo/std"))
    }

    pub fn action_path(&self, name: &str) -> PathBuf {
        self.cache
            .directory
            .join(format!("{}.action", self.cache.stem(name)))
    }

    pub fn object(&self, name: &str, key: Digest) -> Option<PackageObject> {
        self.cache.get(name, key)
    }

    pub fn import_object(
        &self,
        source: &Path,
        name: &str,
        key: Digest,
        copy_to_project: bool,
    ) -> Option<PackageObject> {
        self.cache
            .import(source, name, key, &self.scratch, copy_to_project)
    }

    pub fn compile(
        &self,
        name: &str,
        artifact: &codegen::Artifact,
    ) -> Result<PackageObject, Error> {
        if !artifact.c_bridge.is_empty() {
            return Err(failure(
                "E-NATIVE-PACKAGE",
                "C ABI bridge requires whole-program emission",
            ));
        }
        self.compile_code(name, &artifact.llvm_ir, artifact.io)
    }

    pub fn compile_partitions(
        &self,
        units: &[codegen::partitions::Unit],
        io: bool,
    ) -> Result<Vec<PackageObject>, Error> {
        compile_units(units, |name, ir| self.compile_code(name, ir, io))
    }

    fn compile_code(&self, name: &str, ir: &str, io: bool) -> Result<PackageObject, Error> {
        let started = Instant::now();
        let object =
            self.cache
                .cached(objects::Unit { name, input: ir }, &self.scratch, |path| {
                    let _permit = self.object_workers.acquire();
                    let unit = scratch::Scratch::new(&self.scratch.path)?;
                    let mut support = compile_ir(
                        &self.compiler.tools,
                        self.compiler.sdk()?,
                        &unit,
                        ir,
                        path,
                        self.compiler.options.optimization,
                    )?;
                    support.io &= io;
                    Ok(support.bits())
                })?;
        object.trace(name);
        timing("objects", name, started.elapsed());
        Ok(object)
    }

    /// The driver supplies only immutable LLVM constants with static relocations.
    pub fn compile_data(&self, name: &str, ir: &str) -> Result<PackageObject, Error> {
        let started = Instant::now();
        let object =
            self.cache
                .cached(objects::Unit { name, input: ir }, &self.scratch, |path| {
                    let _permit = self.object_workers.acquire();
                    let scratch = scratch::Scratch::new(&self.scratch.path)?;
                    let input = scratch.write("data.ll", ir)?;
                    let tools = &self.compiler.tools;
                    let mut arguments = machine_arguments(tools, &input, path, Optimization::O2);
                    arguments.extend([
                        "-filetype=obj".into(),
                        format!("-mtriple={}", tools.target).into(),
                    ]);
                    tools.invoke("llc", arguments, false)?;
                    Ok(0)
                })?;
        object.trace(name);
        timing("objects", name, started.elapsed());
        Ok(object)
    }

    pub fn link(
        &self,
        units: Vec<PackageObject>,
        previous: Option<Digest>,
    ) -> Result<Option<Digest>, Error> {
        let flags = units
            .iter()
            .fold(0, |support, object| support | object.flags);
        let paths = units
            .into_iter()
            .map(|object| object.path)
            .collect::<Vec<_>>();
        let result = link_executable(
            &self.compiler.tools,
            self.compiler.sdk()?,
            &self.scratch,
            &paths,
            RuntimeSupport::from_bits(flags),
            include_str!("../../../runtime/host.c"),
            Some(LinkCache {
                objects: &self.cache,
                previous,
            }),
        )?;
        publish(result, &self.output)
    }
}
