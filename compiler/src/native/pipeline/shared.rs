use super::*;

pub(super) fn build(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    artifact: &codegen::Artifact,
    output: &Path,
    options: &Options,
) -> Result<Option<crate::external::Digest>, Error> {
    let sdk = sdk
        .filter(|_| {
            super::super::managed_libraries::supported(&tools.target)
                && options.sanitizer == Sanitizer::None
        })
        .ok_or_else(|| {
            failure(
                "E-NATIVE-SHARED",
                "managed shared emission requires a Linux, macOS or Windows x64 LLAM SDK",
            )
        })?;
    if !options.c_objects.is_empty() {
        return Err(failure(
            "E-NATIVE-SHARED",
            "managed shared emission requires Cavo definitions for its exports",
        ));
    }
    sdk.shared_library()?;
    let progress = tools.progress.batch("Compiling native objects", 1);
    let input = input_ir(tools, scratch, artifact)?;
    let object = scratch.file("provider.o");
    let support = compile_input(
        tools,
        Some(sdk),
        scratch,
        &input,
        &object,
        options.optimization,
    )?;
    progress.completed(false);
    let image = scratch
        .path
        .join(output.file_name().expect("validated output filename"));
    let runtime = runtime::RuntimeInputs {
        support: &support,
        host: None,
    };
    tools.progress.phase("Preparing link inputs");
    let mut command =
        runtime::prepare(tools, Some(sdk), scratch, &[object], &image, runtime, None)?;
    add_exports(
        &tools.target,
        &artifact.c_abi,
        scratch,
        output,
        &mut command.args,
    )?;
    tools.progress.phase("Linking shared library");
    tools.invoke("clang", command.args, false)?;
    tools.progress.phase("Verifying LLAM image");
    seal_image(tools, sdk, &image)?;
    publish(
        Linked {
            path: Some(image),
            key: None,
        },
        output,
    )
}

fn add_exports(
    target: &str,
    abi: &crate::c_abi::Interface,
    scratch: &scratch::Scratch,
    output: &Path,
    args: &mut Vec<OsString>,
) -> Result<(), Error> {
    let name = output.file_name().expect("validated output filename");
    if target.contains("windows") {
        use std::fmt::Write as _;
        let mut symbols = String::from("EXPORTS\n");
        for function in abi
            .functions
            .iter()
            .filter(|function| function.implementation.is_some())
        {
            let _ = writeln!(symbols, "    {}", function.name);
        }
        let definition = scratch.write("provider.def", &symbols)?;
        args.extend(["-shared".into(), definition.into_os_string()]);
        return Ok(());
    }
    let darwin = target.contains("apple");
    let exports = scratch.write("exports.txt", &export_list(darwin, abi))?;
    args.push("-fPIC".into());
    if darwin {
        let mut install_name = OsString::from("@rpath/");
        install_name.push(name);
        args.extend([
            "-dynamiclib".into(),
            "-Xlinker".into(),
            "-install_name".into(),
            "-Xlinker".into(),
            install_name,
        ]);
        args.extend([
            "-Xlinker".into(),
            "-exported_symbols_list".into(),
            "-Xlinker".into(),
            exports.into_os_string(),
        ]);
    } else {
        args.extend([
            "-shared".into(),
            "-Wl,--no-undefined".into(),
            "-Xlinker".into(),
            "-soname".into(),
            "-Xlinker".into(),
            name.into(),
        ]);
        args.extend([
            "-Xlinker".into(),
            "--version-script".into(),
            "-Xlinker".into(),
            exports.into_os_string(),
        ]);
    }
    Ok(())
}

fn export_list(darwin: bool, abi: &crate::c_abi::Interface) -> String {
    use std::fmt::Write as _;
    let mut symbols = if darwin {
        "___llam_managed_anchor_*\n".to_owned()
    } else {
        "{ global: __llam_managed_anchor_*;\n".to_owned()
    };
    for function in abi
        .functions
        .iter()
        .filter(|function| function.implementation.is_some())
    {
        let name = &function.name;
        if darwin {
            let _ = writeln!(symbols, "_{name}\n___llam_managed_export.{name}");
        } else {
            let _ = writeln!(symbols, "  {name}; __llam_managed_export.{name};");
        }
    }
    if !darwin {
        symbols.push_str("  local: *; };\n");
    }
    symbols
}
