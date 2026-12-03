use super::*;
use std::ffi::OsString;

pub(super) fn build(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    ir: &str,
    kind: OutputKind,
    output: &Path,
    (optimization, exports): (Optimization, Option<&[String]>),
) -> Result<(), Error> {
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
    let scratch = scratch::Scratch::new(&parent)?;
    let input = scratch.write("program.ll", ir)?;
    let optimized = scratch.file("optimized.ll");
    optimize(tools, &input, &optimized, optimization)?;
    let object = scratch.file("program.o");
    let input = instrument_ir(tools, sdk, &scratch, optimized)?;
    let input = qualify_ir(tools, sdk, &scratch, input)?;
    object_file(tools, sdk, &scratch, &input, &object, optimization)?;
    let result = if kind == OutputKind::Object {
        object
    } else {
        let result = if exports.is_some() {
            scratch.path.join(name)
        } else {
            scratch.file(if cfg!(windows) {
                "program.exe"
            } else {
                "program"
            })
        };
        link(tools, sdk, &scratch, &object, &result, exports)?;
        if let Some(sdk) = sdk {
            seal_image(sdk, &result)?;
        }
        result
    };
    std::fs::rename(&result, &output).map_err(|error| {
        failure(
            "E-NATIVE-OUTPUT",
            format!(
                "{}: {error}; previous output was preserved",
                output.display()
            ),
        )
    })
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
    let output = scratch.file("instrumented.ll");
    let prepare = if sdk.is_some() {
        "llam-managed-abi,"
    } else {
        ""
    };
    let mut arguments = vec![
        format!("--force-attribute={attribute}").into(),
        format!("-passes={prepare}forceattrs,{passes},verify").into(),
        "-S".into(),
    ];
    if tools.sanitizer == Sanitizer::Address {
        arguments.push("-asan-stack-dynamic-alloca=false".into());
    } else {
        // Cavo propagates panic and cancellation through its status ABI.
        arguments.push("-tsan-handle-cxx-exceptions=false".into());
    }
    if let Some(sdk) = sdk {
        arguments.push(format!("-load-pass-plugin={}", sdk.plugin().display()).into());
    }
    arguments.extend([
        input.into_os_string(),
        "-o".into(),
        output.as_os_str().into(),
    ]);
    tools.invoke("opt", arguments, false)?;
    Ok(output)
}

fn optimize(
    tools: &Tools,
    input: &Path,
    output: &Path,
    optimization: Optimization,
) -> Result<(), Error> {
    let args = vec![
        format!(
            "-passes=verify,{}<{}>,verify",
            tools.ir_pipeline(),
            optimization.llvm()
        )
        .into(),
        "-S".into(),
        input.as_os_str().into(),
        "-o".into(),
        output.as_os_str().into(),
    ];
    tools.invoke("opt", args, false)?;
    Ok(())
}

fn qualify_ir(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    input: PathBuf,
) -> Result<PathBuf, Error> {
    let Some(sdk) = sdk else { return Ok(input) };
    let output = scratch.file("qualified.ll");
    // The named pass sees the instructions added by the optimizer and by
    // compiler-rt. SimplifyCFG removes unreachable tails of fatal guards.
    tools.invoke(
        "opt",
        vec![
            format!("-load-pass-plugin={}", sdk.plugin().display()).into(),
            "-passes=llam-managed,simplifycfg,verify".into(),
            "-S".into(),
            input.into_os_string(),
            "-o".into(),
            output.as_os_str().into(),
        ],
        true,
    )?;
    Ok(output)
}

fn object_file(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    input: &Path,
    output: &Path,
    optimization: Optimization,
) -> Result<(), Error> {
    if let Some(sdk) = sdk {
        let machine = scratch.file("program.mir");
        let labelled = scratch.file("labelled.mir");
        let mut args = machine_arguments(tools, input, &machine, true);
        args.extend([
            format!("-{}", optimization.llvm()).into(),
            "-stop-after=unpack-mi-bundles".into(),
        ]);
        tools.invoke("llc", args, true)?;
        let mut args = machine_arguments(tools, &machine, &labelled, true);
        args.extend([
            format!("-load={}", sdk.plugin().display()).into(),
            format!("-{}", optimization.llvm()).into(),
            "-run-pass=llam-managed-machine".into(),
            "-verify-machineinstrs".into(),
        ]);
        tools.invoke("llc", args, true)?;
        let mut args = machine_arguments(tools, &labelled, output, true);
        args.extend([
            "-start-after=unpack-mi-bundles".into(),
            format!("-{}", optimization.llvm()).into(),
            "-verify-machineinstrs".into(),
            "-filetype=obj".into(),
        ]);
        tools.invoke("llc", args, true)?;
        run_verifier(sdk, output, Some("--verify-object-if-managed"))?;
    } else {
        let mut args = machine_arguments(tools, input, output, false);
        args.extend([
            format!("-{}", optimization.llvm()).into(),
            "-filetype=obj".into(),
        ]);
        tools.invoke("llc", args, false)?;
    }
    Ok(())
}

fn machine_arguments(tools: &Tools, input: &Path, output: &Path, managed: bool) -> Vec<OsString> {
    // The SDK proves register provenance for immutable guard bindings, not
    // arbitrary spill memory. Keep its selector/allocator profile explicit
    // while retaining the selected O0/O2 IR and machine optimization levels.
    let mut arguments = [
        "--enable-new-pm=0",
        "-relocation-model=pic",
        "-optimize-regalloc=true",
        "-regalloc=greedy",
    ]
    .map(OsString::from)
    .to_vec();
    if managed && tools.target.contains("windows") {
        // LLAM certifies the fatal call as the terminator of the block. Keep
        // LLVM from emitting an additional debugger trap after it on COFF.
        arguments.push("--no-trap-after-noreturn".into());
    }
    arguments.extend(tools.selector.arguments().map(OsString::from));
    arguments.extend([
        input.as_os_str().into(),
        "-o".into(),
        output.as_os_str().into(),
    ]);
    arguments
}

fn link(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    object: &Path,
    output: &Path,
    exports: Option<&[String]>,
) -> Result<(), Error> {
    scratch.write("cavo.h", include_str!("../../runtime/cavo.h"))?;
    let support = scratch.write("support.c", include_str!("../../runtime/support.c"))?;
    let mut args = vec![
        "-std=c11".into(),
        "-O2".into(),
        "-Wall".into(),
        "-Wextra".into(),
        "-Werror".into(),
        "-fno-crash-diagnostics".into(),
    ];
    args.extend(tools.system_flags.iter().cloned());
    args.extend(tools.sanitizer.flags().iter().map(OsString::from));
    if let Some(linker) = &tools.linker {
        linker.add_c_flags(&mut args);
        linker.add_link_flags(&mut args);
    }
    if let Some(sdk) = sdk {
        args.extend([
            "-DCAVO_WITH_LLAM".into(),
            "-I".into(),
            sdk.root.join("include").into_os_string(),
        ]);
    }
    args.push(support.into_os_string());
    if let Some(exports) = exports {
        managed::link_exports(tools, scratch, output, exports, &mut args)?;
    } else {
        args.push(
            scratch
                .write("host.c", include_str!("../../runtime/host.c"))?
                .into_os_string(),
        );
    }
    args.push(object.as_os_str().into());
    if let Some(sdk) = sdk {
        if exports.is_some() || !tools.managed_libraries.is_empty() {
            managed::link_libraries(tools, sdk, &mut args)?;
        } else {
            args.push(sdk.library(tools.sanitizer)?.into_os_string());
        }
        args.extend(platform_link_flags(&tools.target));
    }
    args.extend(["-o".into(), output.as_os_str().into()]);
    tools.invoke("clang", args, false)?;
    Ok(())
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

fn seal_image(sdk: &sdk::Sdk, image: &Path) -> Result<(), Error> {
    managed_entry_count(&run_verifier(sdk, image, Some("--seal-and-verify"))?).map(|_| ())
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
