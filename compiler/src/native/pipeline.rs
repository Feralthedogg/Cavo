use super::*;
use crate::build_cache::{collect_worker_results, timing, trace, workers};
use std::ffi::OsString;
use std::thread;
mod image_metadata;
mod objects;
mod package;
mod profiles;
mod runtime;
mod shared;
pub(crate) use objects::{PackageObject, owns_cache_object};
pub(crate) use package::PackageSession;
use profiles::{CodegenProfile, IrProfile};

#[derive(Default)]
struct RuntimeSupport {
    io: bool,
    sys_io: bool,
    format: bool,
    wide: bool,
    atomic: bool,
    cell: bool,
    shared: bool,
    channel: bool,
    time: bool,
    supervised: bool,
    task_local: bool,
    std_math: bool,
    std_system: bool,
    tls: bool,
    parallel_tasks: bool,
}

impl RuntimeSupport {
    fn bits(&self) -> u16 {
        [
            self.io,
            self.sys_io,
            self.format,
            self.wide,
            self.atomic,
            self.cell,
            self.shared,
            self.channel,
            self.time,
            self.supervised,
            self.task_local,
            self.std_math,
            self.std_system,
            self.tls,
            self.parallel_tasks,
        ]
        .into_iter()
        .enumerate()
        .fold(0, |bits, (index, value)| bits | (u16::from(value) << index))
    }

    fn from_bits(bits: u16) -> Self {
        let has = |index: u32| bits & (1u16 << index) != 0;
        Self {
            io: has(0),
            sys_io: has(1),
            format: has(2),
            wide: has(3),
            atomic: has(4),
            cell: has(5),
            shared: has(6),
            channel: has(7),
            time: has(8),
            supervised: has(9),
            task_local: has(10),
            std_math: has(11),
            std_system: has(12),
            tls: has(13),
            parallel_tasks: has(14),
        }
    }
}

pub(super) struct Incremental<'a> {
    pub directory: &'a Path,
    pub toolchain: crate::external::Digest,
    pub units: Option<Vec<codegen::partitions::Unit>>,
    pub previous_link: Option<crate::external::Digest>,
}

pub(super) fn build(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    artifact: codegen::Artifact,
    kind: OutputKind,
    output: &Path,
    options: &Options,
) -> Result<(), Error> {
    build_cached(tools, sdk, &artifact, kind, output, options, None).map(|_| ())
}

pub(super) fn build_package(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    artifact: codegen::Artifact,
    output: &Path,
    options: &Options,
    incremental: Incremental<'_>,
) -> Result<Option<crate::external::Digest>, Error> {
    let kind = OutputKind::Executable;
    let split = incremental.units.is_some();
    let result = build_cached(
        tools,
        sdk,
        &artifact,
        kind,
        output,
        options,
        Some(&incremental),
    );
    if split
        && let Err(error) = &result
        && error.may_need_wider_unit()
    {
        // The whole-module pipeline remains available for object shapes that
        // a target's machine qualification cannot admit across a linker edge.
        if trace() {
            eprintln!(
                "cavo cache: whole-module fallback ({}) {}",
                error.code, error.message
            );
        }
        let whole = Incremental {
            units: None,
            ..incremental
        };
        return build_cached(tools, sdk, &artifact, kind, output, options, Some(&whole));
    }
    result
}

fn build_cached(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    artifact: &codegen::Artifact,
    kind: OutputKind,
    output: &Path,
    options: &Options,
    incremental: Option<&Incremental<'_>>,
) -> Result<Option<crate::external::Digest>, Error> {
    let output = output_path(output)?;
    let parent = output.parent().expect("validated output parent");
    let scratch = scratch::Scratch::new(parent)?;
    if kind == OutputKind::Shared {
        return shared::build(tools, sdk, &scratch, artifact, &output, options);
    }
    if kind == OutputKind::Object && !options.c_objects.is_empty() {
        return Err(failure(
            "E-C-ABI-OBJECT",
            "link C objects when building an executable",
        ));
    }
    let c_objects = c_object::validate(
        tools,
        &scratch,
        &options.c_objects,
        &artifact.c_abi,
        &artifact.external,
    )?;
    let cache = incremental.map(|config| objects::Objects {
        directory: config.directory,
        toolchain: config.toolchain,
        profile: options.optimization.profile(),
        runtime: options.runtime,
    });
    let units = incremental.and_then(|config| config.units.as_deref());
    let (mut objects, mut support) = match &cache {
        Some(cache) => cached_objects(
            tools,
            sdk,
            &scratch,
            artifact,
            options.optimization,
            cache,
            units,
        )?,
        None => program_objects(tools, sdk, &scratch, artifact, options.optimization)?,
    };
    // External code and shared images can admit tasks beyond this IR.
    support.parallel_tasks |= !c_objects.is_empty()
        || !tools.managed_libraries.is_empty()
        || !artifact.external.is_empty()
        || !artifact.c_bridge.is_empty();
    objects.extend(c_objects);
    let link = cache.as_ref().map(|cache| LinkCache {
        objects: cache,
        previous: incremental.and_then(|incremental| incremental.previous_link),
    });
    let result = linked_output(tools, sdk, &scratch, kind, objects, support, link)?;
    publish(result, &output)
}

fn publish(result: Linked, output: &Path) -> Result<Option<crate::external::Digest>, Error> {
    let Some(path) = result.path else {
        return Ok(result.key);
    };
    std::fs::rename(&path, output).map_err(|error| {
        failure(
            "E-NATIVE-OUTPUT",
            format!(
                "{}: {error}; previous output was preserved",
                output.display()
            ),
        )
    })?;
    Ok(result.key)
}

fn output_path(output: &Path) -> Result<PathBuf, Error> {
    if std::fs::symlink_metadata(output)
        .is_ok_and(|metadata| !metadata.is_file() || metadata.file_type().is_symlink())
    {
        return Err(failure(
            "E-NATIVE-OUTPUT",
            "native output must be an ordinary file, not a symlink or directory",
        ));
    }
    let parent = output
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = tools::canonical_path(parent)
        .map_err(|error| failure("E-NATIVE-OUTPUT", error.to_string()))?;
    let name = output
        .file_name()
        .ok_or_else(|| failure("E-NATIVE-OUTPUT", "native output needs a file name"))?;
    let output = parent.join(name);
    Ok(output)
}

fn program_objects(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    artifact: &codegen::Artifact,
    optimization: Optimization,
) -> Result<(Vec<PathBuf>, RuntimeSupport), Error> {
    let object = scratch.file("program.o");
    let total =
        1 + usize::from(tools.managed_libraries.is_empty() && !artifact.c_bridge.is_empty());
    let progress = tools.progress.batch("Compiling native objects", total);
    if !tools.managed_libraries.is_empty() {
        let input = input_ir(tools, scratch, artifact)?;
        let mut support = compile_input(tools, sdk, scratch, &input, &object, optimization)?;
        support.io &= artifact.io;
        progress.completed(false);
        return Ok((vec![object], support));
    }
    let mut support = compile_ir(
        tools,
        sdk,
        scratch,
        &artifact.llvm_ir,
        &object,
        optimization,
    )?;
    progress.completed(false);
    support.io &= artifact.io;
    let mut objects = vec![object];
    if !artifact.c_bridge.is_empty() {
        let bridge = scratch.file("c-abi.o");
        c_bridge(
            tools,
            scratch,
            &artifact.c_bridge,
            &bridge,
            BridgeKind::Object,
        )?;
        objects.push(bridge);
        progress.completed(false);
    }
    Ok((objects, support))
}

fn compile_ir(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    ir: &str,
    object: &Path,
    optimization: Optimization,
) -> Result<RuntimeSupport, Error> {
    let input = scratch.write("program.ll", ir)?;
    compile_input(tools, sdk, scratch, &input, object, optimization)
}

fn compile_input(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    input: &Path,
    object: &Path,
    optimization: Optimization,
) -> Result<RuntimeSupport, Error> {
    let mut profile = CodegenProfile::default();
    let optimized = if sdk.is_some() && !tools.sanitizer.uses_fibers() {
        scratch.file("optimized.pre.bc")
    } else {
        scratch.file("optimized.ll")
    };
    optimize(tools, sdk, input, &optimized, optimization, profile.ir)?;
    let mut attempt = None::<(&str, std::time::Instant)>;
    loop {
        let result = compile_optimized(
            tools,
            sdk,
            scratch,
            &optimized,
            object,
            optimization,
            profile,
        );
        if let Some((name, started)) = attempt {
            timing("machine-qualification", name, started.elapsed());
        }
        let previous_ir = profile.ir;
        let Err(error) = &result else {
            return result;
        };
        let Some(name) = profile.retry(tools, optimization, error) else {
            return result;
        };
        attempt = Some((name, std::time::Instant::now()));
        if profile.ir != previous_ir {
            optimize(tools, sdk, input, &optimized, optimization, profile.ir)?;
        }
    }
}

fn compile_optimized(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    optimized: &Path,
    object: &Path,
    optimization: Optimization,
    profile: CodegenProfile,
) -> Result<RuntimeSupport, Error> {
    let instrument = tools.sanitizer.uses_fibers();
    let mut input = optimized.to_owned();
    if let Some(sdk) = sdk.filter(|_| !instrument) {
        input = scratch.file("optimized.ll");
        qualify_optimized(tools, sdk, optimized, &input, profile)?;
    }
    // Default MIR roots include checked std bodies. Only surviving helper
    // calls require I/O linkage, host state or a SIGPIPE policy change.
    let support = retained_support(
        &std::fs::read_to_string(&input)
            .map_err(|error| failure("E-LLVM-TOOL", error.to_string()))?,
    );
    let input = instrument_ir(tools, sdk, scratch, input)?;
    let qualified;
    let input = if let Some(sdk) = sdk.filter(|_| instrument) {
        qualified = scratch.file("instrumented-qualified.bc");
        qualify_optimized(tools, sdk, &input, &qualified, profile)?;
        &qualified
    } else {
        &input
    };
    object_file(tools, sdk, scratch, input, object, optimization, profile)?;
    Ok(support)
}

fn instrument_ir(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    input: PathBuf,
) -> Result<PathBuf, Error> {
    let (attribute, passes) = match tools.sanitizer {
        Sanitizer::Address => ("sanitize_address", "asan<use-after-scope>"),
        Sanitizer::Thread => ("sanitize_thread", "tsan-module,function(tsan)"),
        _ => return Ok(input),
    };
    let output = scratch.file("instrumented.bc");
    // Resolve optimizer-private calling conventions before ASan records
    // function addresses in its stack diagnostics.
    let prepare = if sdk.is_some() {
        "llam-managed-abi,"
    } else {
        ""
    };
    let mut args = vec![
        format!("--force-attribute={attribute}").into(),
        format!("-passes={prepare}forceattrs,{passes},verify").into(),
        input.into_os_string(),
        "-o".into(),
        output.as_os_str().into(),
    ];
    if tools.sanitizer == Sanitizer::Address {
        // Keep compiler-rt's real-stack fallback in the function entry. An
        // ASan fake stack is still used when use-after-return checking is on.
        args.push("-asan-stack-dynamic-alloca=false".into());
    } else {
        // Cavo propagates panic and cancellation through its status ABI.
        // Instrument accesses and normal returns without synthetic C++ EH.
        args.push("-tsan-handle-cxx-exceptions=false".into());
    }
    if let Some(sdk) = sdk {
        args.push(format!("-load-pass-plugin={}", sdk.plugin().display()).into());
    }
    tools.invoke("opt", args, false)?;
    Ok(output)
}

fn cached_objects(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    artifact: &codegen::Artifact,
    optimization: Optimization,
    cache: &objects::Objects<'_>,
    units: Option<&[codegen::partitions::Unit]>,
) -> Result<(Vec<PathBuf>, RuntimeSupport), Error> {
    let total = units.map_or(1, <[codegen::partitions::Unit]>::len)
        + usize::from(!artifact.c_bridge.is_empty());
    let progress = tools.progress.batch("Compiling native objects", total);
    let compile = |name: &str, input: &str| {
        let object = cache.cached(objects::Unit { name, input }, scratch, |path| {
            let unit_scratch = scratch::Scratch::new(&scratch.path)?;
            compile_ir(tools, sdk, &unit_scratch, input, path, optimization)
                .map(|support| support.bits())
        })?;
        progress.completed(object.cache_hit());
        Ok(object)
    };
    let mut support = 0;
    let mut objects = Vec::new();
    if let Some(units) = units {
        for (unit, object) in units.iter().zip(compile_units(units, compile)?) {
            object.trace(&unit.name);
            support |= object.flags;
            objects.push(object.path);
        }
    } else {
        let object = compile("program", &artifact.llvm_ir)?;
        object.trace("program");
        support |= object.flags;
        objects.push(object.path);
    }
    if !artifact.c_bridge.is_empty() {
        let bridge = scratch.file("c-abi.o");
        c_bridge(
            tools,
            scratch,
            &artifact.c_bridge,
            &bridge,
            BridgeKind::Object,
        )?;
        objects.push(bridge);
        progress.completed(false);
    }
    let mut support = RuntimeSupport::from_bits(support);
    support.io &= artifact.io;
    Ok((objects, support))
}

fn compile_units(
    units: &[codegen::partitions::Unit],
    compile: impl Fn(&str, &str) -> Result<PackageObject, Error> + Sync,
) -> Result<Vec<PackageObject>, Error> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let workers = workers(units.len());
    if workers <= 1 {
        return units
            .iter()
            .map(|unit| compile(&unit.name, &unit.ir))
            .collect();
    }
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let batches = thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    while !failed.load(Ordering::Relaxed) {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(unit) = units.get(index) else {
                            break;
                        };
                        match compile(&unit.name, &unit.ir) {
                            Ok(object) => done.push((index, object)),
                            Err(error) => {
                                failed.store(true, Ordering::Relaxed);
                                return Err(error);
                            }
                        }
                    }
                    Ok(done)
                })
            })
            .collect();
        collect_worker_results(
            handles
                .into_iter()
                .map(|job| job.join().expect("native object compiler panicked")),
            |error| !error.may_need_wider_unit(),
        )
    })?;
    let mut ordered: Vec<Option<PackageObject>> = (0..units.len()).map(|_| None).collect();
    for (index, object) in batches.into_iter().flatten() {
        ordered[index] = Some(object);
    }
    Ok(ordered
        .into_iter()
        .map(|slot| slot.expect("compiled unit"))
        .collect())
}

fn retained_support(text: &str) -> RuntimeSupport {
    // Emission uses direct calls to these compiler-owned leaves; LLVM cannot
    // synthesize an indirect helper call. Declarations/metadata are not uses.
    let mut support = RuntimeSupport {
        parallel_tasks: uses_task_admission(text),
        ..RuntimeSupport::default()
    };
    for line in text.lines().map(str::trim_start) {
        if !line.contains("call ")
            || !(line.starts_with('%')
                || line.starts_with("call ")
                || line.starts_with("tail call ")
                || line.starts_with("notail call "))
        {
            continue;
        }
        support.io |= line.contains("@cavo_rt_io_") || line.contains("@cavo_rt_format_i64(");
        support.sys_io |= line.contains("@cavo_rt_sys_") || line.contains("@cavo_rt_env_var_");
        support.format |= line.contains("@cavo_rt_format_prepare(");
        support.wide |= line.contains("@cavo_rt_wide_");
        support.atomic |= line.contains("@cavo_rt_atomic_");
        support.supervised |= line.contains("@cavo_rt_supervised_");
        support.task_local |= line.contains("@cavo_rt_local_");
        support.std_math |= line.contains("@cavo_rt_std_math_");
        support.std_system |= line.contains("@cavo_rt_std_system_");
        support.tls |= line.contains("@cavo_rt_tls_");
        support.time |= line.contains("@cavo_rt_time_");
        support.channel |= line.contains("@cavo_rt_channel_");
        support.cell |= line.contains("@cavo_rt_cell_");
        support.shared |= line.contains("@cavo_rt_shared_") || line.contains("@cavo_rt_weak_");
    }
    support
}

fn uses_task_admission(text: &str) -> bool {
    // Count references even when a managed bridge wraps the call. Scope
    // and Supervisor both use task-group admission in the pinned ABI.
    text.split("llam_").skip(1).any(|reference| {
        [
            "task_group_spawn",
            "runtime_spawn",
            "spawn",
            "runtime_local_executor_create",
        ]
        .iter()
        .any(|entry| reference.starts_with(entry))
    })
}

fn linked_output(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    kind: OutputKind,
    mut objects: Vec<PathBuf>,
    support: RuntimeSupport,
    cache: Option<LinkCache<'_>>,
) -> Result<Linked, Error> {
    if kind == OutputKind::Object {
        if objects.len() == 1 {
            return Ok(Linked {
                path: objects.pop(),
                key: None,
            });
        }
        let output = scratch.file("combined.o");
        tools.progress.phase("Combining native objects");
        relocatable(tools, &objects, &output)?;
        return Ok(Linked {
            path: Some(output),
            key: None,
        });
    }
    link_executable(
        tools,
        sdk,
        scratch,
        &objects,
        support,
        include_str!("../../runtime/host.c"),
        cache,
    )
}

struct LinkCache<'a> {
    objects: &'a objects::Objects<'a>,
    previous: Option<crate::external::Digest>,
}

struct Linked {
    path: Option<PathBuf>,
    key: Option<crate::external::Digest>,
}

fn link_executable(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    objects: &[PathBuf],
    support: RuntimeSupport,
    host: &str,
    cache: Option<LinkCache<'_>>,
) -> Result<Linked, Error> {
    tools.progress.phase("Preparing link inputs");
    let output = scratch.file(if cfg!(windows) {
        "program.exe"
    } else {
        "program"
    });
    let runtime = runtime::RuntimeInputs {
        support: &support,
        host: Some(host),
    };
    let started = std::time::Instant::now();
    let command = runtime::prepare(
        tools,
        sdk,
        scratch,
        objects,
        &output,
        runtime,
        cache.as_ref().map(|c| c.objects),
    )?;
    timing("link-inputs", "ready", started.elapsed());
    if command.key.is_some() && command.key == cache.and_then(|c| c.previous) {
        tools.progress.phase("Reusing cached link");
        timing("link", "hit", std::time::Duration::ZERO);
        timing("admission", "hit", std::time::Duration::ZERO);
        return Ok(Linked {
            path: None,
            key: command.key,
        });
    }
    tools.progress.phase("Linking executable");
    let started = std::time::Instant::now();
    tools.invoke("clang", command.args, false)?;
    timing("link", "built", started.elapsed());
    if let Some(sdk) = sdk {
        tools.progress.phase("Verifying LLAM image");
        let started = std::time::Instant::now();
        seal_image(tools, sdk, &output)?;
        timing("admission", "verified", started.elapsed());
    }
    Ok(Linked {
        path: Some(output),
        key: command.key,
    })
}

#[cfg(all(test, unix))]
pub(super) fn qualified_fixture(
    tools: &Tools,
    sdk: &sdk::Sdk,
    scratch: &scratch::Scratch,
    artifact: &codegen::Artifact,
    optimization: Optimization,
    host: &str,
) -> Result<PathBuf, Error> {
    let (objects, mut support) =
        program_objects(tools, Some(sdk), scratch, artifact, optimization)?;
    // Host fixtures can admit their own tasks through the injected C code.
    support.parallel_tasks = true;
    link_executable(tools, Some(sdk), scratch, &objects, support, host, None)
        .map(|image| image.path.expect("fixtures always link"))
}

pub(super) fn llvm_ir(tools: &Tools, artifact: codegen::Artifact) -> Result<String, Error> {
    if artifact.c_bridge.is_empty() {
        return Ok(artifact.llvm_ir);
    }
    let scratch = scratch::Scratch::new(Path::new("."))?;
    let input = input_ir(tools, &scratch, &artifact)?;
    std::fs::read_to_string(input).map_err(|error| failure("E-NATIVE-OUTPUT", error.to_string()))
}

fn input_ir(
    tools: &Tools,
    scratch: &scratch::Scratch,
    artifact: &codegen::Artifact,
) -> Result<PathBuf, Error> {
    let input = scratch.write("program.ll", &artifact.llvm_ir)?;
    if artifact.c_bridge.is_empty() {
        return Ok(input);
    }
    let bridge_ir = scratch.file("c-abi.ll");
    c_bridge(
        tools,
        scratch,
        &artifact.c_bridge,
        &bridge_ir,
        BridgeKind::Ir,
    )?;
    let combined = scratch.file("combined.ll");
    tools.invoke(
        "llvm-link",
        vec![
            "-S".into(),
            input.into_os_string(),
            bridge_ir.into_os_string(),
            "-o".into(),
            combined.as_os_str().into(),
        ],
        false,
    )?;
    Ok(combined)
}

enum BridgeKind {
    Ir,
    Object,
}

fn c_bridge(
    tools: &Tools,
    scratch: &scratch::Scratch,
    source: &str,
    output: &Path,
    kind: BridgeKind,
) -> Result<(), Error> {
    let bridge = scratch.write("c-abi.c", source)?;
    let mut arguments: Vec<OsString> = [
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fno-stack-protector",
        "-fno-builtin",
        "-fno-optimize-sibling-calls",
        "-fno-crash-diagnostics",
        "-Xclang",
        "-fstack-clash-protection",
    ]
    .map(OsString::from)
    .to_vec();
    arguments.extend(tools.system_flags.iter().cloned());
    match kind {
        BridgeKind::Ir => arguments.extend(["-S".into(), "-emit-llvm".into(), "-fPIC".into()]),
        BridgeKind::Object => {
            arguments.push("-c".into());
            arguments.extend(tools.sanitizer.flags().iter().map(OsString::from));
            if let Some(linker) = &tools.linker {
                linker.add_c_flags(&mut arguments);
            }
        }
    }
    arguments.extend([
        bridge.into_os_string(),
        "-o".into(),
        output.as_os_str().into(),
    ]);
    tools.invoke("clang", arguments, false)?;
    Ok(())
}

fn relocatable(tools: &Tools, objects: &[PathBuf], output: &Path) -> Result<(), Error> {
    let mut arguments: Vec<OsString> = ["-nostdlib", "-r", "-fno-crash-diagnostics"]
        .map(OsString::from)
        .to_vec();
    arguments.extend(tools.system_flags.iter().cloned());
    arguments.extend(objects.iter().map(|object| object.as_os_str().into()));
    arguments.extend(["-o".into(), output.as_os_str().into()]);
    tools.invoke("clang", arguments, false)?;
    Ok(())
}

fn optimize(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    input: &Path,
    output: &Path,
    optimization: Optimization,
    profile: IrProfile,
) -> Result<(), Error> {
    let qualify = sdk.is_some() && !tools.sanitizer.uses_fibers();
    // Promote aggregate storage and remove repeated local memory operations
    // before LLAM emits a PC range for each surviving machine instruction.
    // Keep the managed debug CFG simplification after qualification.
    let debug_passes = match (optimization, qualify) {
        (Optimization::O0, true) => "function(sroa,mem2reg,early-cse,instsimplify),",
        (Optimization::O0, false) => "function(mem2reg,instsimplify,simplifycfg),",
        (Optimization::O2, _) => "",
    };
    let mut args = vec![
        format!(
            "-passes=verify,globaldce,{debug_passes}{}<{}>,verify",
            tools.ir_pipeline(),
            optimization.llvm()
        )
        .into(),
    ];
    opt_ir_files(&mut args, input, output);
    if sdk.is_some() {
        // Report a large local in its source function. Final machine frames
        // still need checking after inlining, spills and alignment.
        args.push(format!("-inline-max-stacksize={}", super::frames::FRAME_LIMIT).into());
    }
    args.extend(profile.opt_argument().map(OsString::from));
    tools.invoke("opt", args, false)?;
    Ok(())
}

fn qualify_optimized(
    tools: &Tools,
    sdk: &sdk::Sdk,
    input: &Path,
    output: &Path,
    profile: CodegenProfile,
) -> Result<(), Error> {
    // Loading the plugin only for its named pass avoids the automatic
    // OptimizerLast hook and qualifies the module exactly once at O0/O2.
    let mut args = vec![
        format!("-load-pass-plugin={}", sdk.plugin().display()).into(),
        format!("-passes={}", profile.qualification_passes()).into(),
    ];
    opt_ir_files(&mut args, input, output);
    tools.invoke("opt", args, true)?;
    Ok(())
}

fn opt_ir_files(args: &mut Vec<OsString>, input: &Path, output: &Path) {
    // Keep text for the Rust runtime-support scan. LLVM can read its own
    // bitcode directly when another external tool is the only consumer.
    if output
        .extension()
        .is_some_and(|extension| extension == "ll")
    {
        args.push("-S".into());
    }
    args.extend([
        input.as_os_str().into(),
        "-o".into(),
        output.as_os_str().into(),
    ]);
}

fn object_file(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    input: &Path,
    output: &Path,
    optimization: Optimization,
    profile: CodegenProfile,
) -> Result<(), Error> {
    if let Some(sdk) = sdk {
        let machine = scratch.file("program.mir");
        let labelled = scratch.file("labelled.mir");
        qualify_machine(
            tools,
            sdk,
            input,
            &machine,
            &labelled,
            optimization,
            profile,
        )?;
        let mut args = managed_machine_arguments(tools, &labelled, output, optimization);
        args.extend([
            "-start-after=unpack-mi-bundles".into(),
            "-verify-machineinstrs".into(),
            "-filetype=obj".into(),
        ]);
        tools.invoke("llc", args, true)?;
        let started = std::time::Instant::now();
        verify_build_artifact(tools, sdk, output, "--verify-object-if-managed")?;
        timing("object-precheck", "verified", started.elapsed());
    } else {
        let mut args = machine_arguments(tools, input, output, optimization);
        args.push("-filetype=obj".into());
        tools.invoke("llc", args, false)?;
    }
    Ok(())
}

fn qualify_machine(
    tools: &Tools,
    sdk: &sdk::Sdk,
    input: &Path,
    machine: &Path,
    labelled: &Path,
    optimization: Optimization,
    profile: CodegenProfile,
) -> Result<(), Error> {
    let mut arguments = managed_machine_arguments(tools, machine, labelled, optimization);
    arguments.extend([
        format!("-load={}", sdk.plugin().display()).into(),
        "-run-pass=llam-managed-machine".into(),
        "-verify-machineinstrs".into(),
        "-simplify-mir".into(),
    ]);
    let qualify = |selection: &[&str]| {
        prepare_managed_machine(tools, sdk, input, machine, optimization, selection)?;
        tools.invoke("llc", arguments.clone(), true).map(drop)
    };
    // Preserve the ordered comparison and selection when LLAM rejects a
    // combined scalar MIN/MAX instruction.
    let selection: &[&str] = if profile.ir == IrProfile::X86FloatSelect {
        &["-combiner-disabled"]
    } else {
        &[]
    };
    match qualify(selection) {
        Err(error) if rejected_signed_post_load(tools, &error) => {
            // LLAM 3.1.0 qualifies the separate load and pointer update.
            // Skip both SelectionDAG and late AArch64 writeback formation.
            let started = std::time::Instant::now();
            qualify(&["-combiner-disabled", "-aarch64-update-scan-limit=0"])?;
            timing(
                "machine-qualification",
                "signed-load-reselection",
                started.elapsed(),
            );
            Ok(())
        }
        result => result,
    }
}

fn rejected_signed_post_load(tools: &Tools, error: &Error) -> bool {
    profiles::is_aarch64(&tools.target)
        && tools.selector != InstructionSelector::Global
        && profiles::rejected_machine_opcode(error) == Some("LDRSBWpost")
}

fn prepare_managed_machine(
    tools: &Tools,
    sdk: &sdk::Sdk,
    input: &Path,
    machine: &Path,
    optimization: Optimization,
    selection: &[&str],
) -> Result<(), Error> {
    let mut args = managed_machine_arguments(tools, input, machine, optimization);
    args.extend(selection.iter().map(OsString::from));
    // LLVM omits default-valued MIR fields. Both the frame reader and the
    // next llc invocation use the omitted fields' LLVM defaults.
    args.extend([
        "-stop-after=unpack-mi-bundles".into(),
        "-simplify-mir".into(),
    ]);
    tools.invoke("llc", args, true)?;
    let text = std::fs::read_to_string(machine)
        .map_err(|error| failure("E-LLVM-MACHINE", error.to_string()))?;
    super::frames::check(&text)?;
    if text.contains(" nomerge ") {
        // Keep separate return PCs through LLVM's block layout. The pinned
        // SDK removes only the printer flag LLVM 23 cannot read back.
        tools::run(
            Path::new("python3"),
            [
                "-I".into(),
                "-B".into(),
                "-c".into(),
                concat!(
                    "import sys\nfrom pathlib import Path\n",
                    "sys.path.append(sys.argv[1])\n",
                    "from managed_driver import normalize_mir_flags\n",
                    "normalize_mir_flags(Path(sys.argv[2]))\n",
                )
                .into(),
                sdk.root.join("libexec/llam").into_os_string(),
                machine.as_os_str().to_owned(),
            ],
            false,
        )?;
    }
    Ok(())
}

fn machine_arguments(
    tools: &Tools,
    input: &Path,
    output: &Path,
    optimization: Optimization,
) -> Vec<OsString> {
    // The SDK tracks register provenance for immutable guard bindings.
    // Retain optimized allocation at O0. LLVM already uses it at O2.
    let mut arguments = vec![
        "-relocation-model=pic".into(),
        format!("-{}", optimization.llvm()).into(),
    ];
    if optimization == Optimization::O0 {
        arguments.push("-optimize-regalloc=true".into());
    }
    arguments.extend(tools.selector.arguments().map(OsString::from));
    arguments.extend([
        input.as_os_str().into(),
        "-o".into(),
        output.as_os_str().into(),
    ]);
    arguments
}

fn managed_machine_arguments(
    tools: &Tools,
    input: &Path,
    output: &Path,
    optimization: Optimization,
) -> Vec<OsString> {
    let mut arguments = machine_arguments(tools, input, output, optimization);
    match tools.target.split('-').next() {
        Some("aarch64" | "arm64") => {
            // The producer records RCpc loads in the image's ISA requirement.
            arguments.push("-mattr=+lse,-rcpc-immo".into());
        }
        Some("x86_64") if tools.target.contains("-apple-") => {
            arguments.push("-mcpu=x86-64".into());
        }
        _ => {}
    }
    arguments
}

fn platform_link_flags(target: &str) -> Vec<OsString> {
    if target.contains("apple") {
        vec!["-pthread".into(), "-Wl,-export_dynamic".into()]
    } else if target.contains("linux") {
        [
            "-pthread",
            "-luring",
            "-ldl",
            "-Wl,--build-id=uuid",
            "-Wl,-z,separate-code,-z,relro,-z,now",
            "-Wl,--export-dynamic-symbol=__llam_managed_anchor_*",
        ]
        .map(OsString::from)
        .to_vec()
    } else if target.contains("windows") && target.contains("gnu") {
        [
            "-fuse-ld=lld",
            "-Wl,--build-id",
            "-lws2_32",
            "-lmswsock",
            "-lsynchronization",
            "-ladvapi32",
        ]
        .map(OsString::from)
        .to_vec()
    } else {
        vec!["-Wl,--build-id".into()]
    }
}

fn seal_image(tools: &Tools, sdk: &sdk::Sdk, image: &Path) -> Result<(), Error> {
    let report = verify_build_artifact(tools, sdk, image, "--seal-and-verify")?;
    managed_entry_count(&report).map(|_| ())
}

fn verify_build_artifact(
    tools: &Tools,
    sdk: &sdk::Sdk,
    artifact: &Path,
    mode: &str,
) -> Result<String, Error> {
    run_verifier(sdk, artifact, Some(mode)).map_err(|mut error| {
        image_metadata::annotate_section_limit(
            tools,
            artifact,
            sdk.pin.image_metadata_limit(),
            &mut error,
        );
        error
    })
}

pub(super) fn check_image(sdk: &sdk::Sdk, image: &Path) -> Result<u64, Error> {
    managed_entry_count(&run_verifier(sdk, image, None)?)
}

fn run_verifier(sdk: &sdk::Sdk, input: &Path, mode: Option<&str>) -> Result<String, Error> {
    let arguments = mode
        .into_iter()
        .map(OsString::from)
        .chain([input.as_os_str().to_owned()]);
    tools::run(&sdk.verifier(), arguments, false)
        .map_err(|error| failure("E-LLAM-VERIFY", error.message))
}

fn managed_entry_count(report: &str) -> Result<u64, Error> {
    let crate::external::json::Json::Object(report) =
        crate::external::json::parse_bounded(report, 1024 * 1024, 128)
            .map_err(|error| failure("E-LLAM-VERIFY", error))?
    else {
        return Err(failure(
            "E-LLAM-VERIFY",
            "invalid final-image verification report",
        ));
    };
    let count = report
        .get("managed_entries")
        .and_then(|count| match count {
            crate::external::json::Json::Number(count) => Some(*count),
            _ => None,
        })
        .filter(|&count| count > 0);
    count.ok_or_else(|| {
        failure(
            "E-LLAM-VERIFY",
            "the final image contains no admitted managed entries",
        )
    })
}

#[cfg(test)]
mod tests {
    const X86_BIT_EXTRACTION: &str = "\
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @bit32(i32 %word, i32 %index) {
  %shift = lshr i32 %word, %index
  %bit = trunc i32 %shift to i1
  %result = zext i1 %bit to i32
  ret i32 %result
}
define i32 @bit64(i64 %word, i64 %index) {
  %shift = ashr i64 %word, %index
  %bit = trunc i64 %shift to i1
  %result = zext i1 %bit to i32
  ret i32 %result
}
define i32 @mask128(i128 %word, i128 %index) {
  %mask = shl i128 1, %index
  %masked = and i128 %word, %mask
  %bit = icmp ne i128 %masked, 0
  %result = zext i1 %bit to i32
  ret i32 %result
}
define i32 @bit128(i128 %word, i128 %index) {
  %shift = lshr i128 %word, %index
  %bit = trunc i128 %shift to i1
  %result = zext i1 %bit to i32
  ret i32 %result
}
";

    #[test]
    fn direct_bit_extraction_passes_managed_x86_object_verification() {
        use super::{Optimization, Path, Tools, compile_ir, run_verifier, scratch, sdk};
        use crate::native::Options;

        let options = Options::default();
        let discovered = Tools::discover(&options)
            .and_then(|tools| sdk::Sdk::load(&options).map(|sdk| (tools, sdk)));
        let (mut tools, sdk) = match discovered {
            Ok(pair) => pair,
            Err(error) => {
                assert!(
                    std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                        && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
                    "{error}"
                );
                return;
            }
        };
        let targets = tools
            .invoke("llc", vec!["--version".into()], false)
            .unwrap();
        if !targets
            .lines()
            .any(|line| line.trim_start().starts_with("x86-64 "))
        {
            return;
        }
        tools.target = "x86_64-unknown-linux-gnu".into();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../target");
        std::fs::create_dir_all(&root).unwrap();
        let scratch = scratch::Scratch::new(&root).unwrap();
        for optimization in [Optimization::O0, Optimization::O2] {
            let output = scratch.file("bits.o");
            compile_ir(
                &tools,
                Some(&sdk),
                &scratch,
                X86_BIT_EXTRACTION,
                &output,
                optimization,
            )
            .unwrap();
            run_verifier(&sdk, &output, Some("--verify-object")).unwrap();
        }
    }
}
