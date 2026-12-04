use super::*;

const HOST: &str = "host.c";
const SUPPORT: &str = include_str!("../../../runtime/support.c");

pub(super) struct RuntimeInputs<'a> {
    pub support: &'a RuntimeSupport,
    pub host: Option<&'a str>,
}

pub(super) struct LinkCommand {
    pub args: Vec<OsString>,
    pub key: Option<crate::external::Digest>,
}

pub(super) fn prepare(
    tools: &Tools,
    sdk: Option<&sdk::Sdk>,
    scratch: &scratch::Scratch,
    objects: &[PathBuf],
    output: &Path,
    runtime: RuntimeInputs<'_>,
    cache: Option<&objects::Objects<'_>>,
) -> Result<LinkCommand, Error> {
    let RuntimeInputs { support, host } = runtime;
    let flags = c_flags(tools, sdk, support);
    let sources = sources(support, host, tools.target.contains("windows"));
    let mut args = flags.clone();
    if let Some(linker) = &tools.linker {
        linker.add_link_flags(&mut args);
    }
    let mut runtime_paths = Vec::new();
    if let Some(cache) = cache {
        let cache = objects::Objects {
            profile: "runtime",
            ..*cache
        };
        let mut headers_written = false;
        for (file, input) in sources {
            let name = format!("c-{}-{file}", u8::from(support.io));
            let source = scratch.file(file);
            let object = cache.cached(objects::Unit { name: &name, input }, scratch, |object| {
                if !headers_written {
                    headers(scratch, support)?;
                    headers_written = true;
                }
                scratch.write(file, input)?;
                let mut compile = flags.clone();
                compile.extend([
                    "-c".into(),
                    source.as_os_str().into(),
                    "-o".into(),
                    object.as_os_str().into(),
                ]);
                tools.invoke("clang", compile, false)?;
                Ok(0)
            })?;
            object.trace(&name);
            args.push(object.path.as_os_str().into());
            runtime_paths.push(object.path);
        }
    } else {
        headers(scratch, support)?;
        for (file, input) in sources {
            args.push(scratch.write(file, input)?.into_os_string());
        }
    }
    let key = cache.and_then(|cache| link_key(cache, support, runtime_paths.iter().chain(objects)));
    args.extend(objects.iter().map(|object| object.as_os_str().into()));
    add_managed_dependencies(tools, &mut args);
    if let Some(sdk) = sdk {
        sdk_link_flags(
            tools,
            sdk,
            host.is_none() || !tools.managed_libraries.is_empty(),
            &mut args,
        )?;
    }
    if tools.target.contains("windows") {
        if support.sys_io {
            args.push("-lbcrypt".into());
        }
        if support.std_system {
            args.push("-lntdll".into());
        }
        if (support.sys_io || support.std_system || support.tls) && sdk.is_none() {
            args.push("-lws2_32".into());
        }
    }
    if support.std_math && !tools.target.contains("windows") {
        args.push("-lm".into());
    }
    if support.tls && sdk.is_none() && tools.target.contains("linux") {
        args.push("-ldl".into());
    }
    args.extend(["-o".into(), output.as_os_str().into()]);
    Ok(LinkCommand { args, key })
}

fn add_managed_dependencies(tools: &Tools, args: &mut Vec<OsString>) {
    let mut directories = std::collections::BTreeSet::new();
    for path in &tools.managed_libraries {
        args.push(path.as_os_str().to_owned());
        if !tools.target.contains("windows")
            && let Some(directory) = path.parent()
            && directories.insert(directory)
        {
            args.extend([
                "-Xlinker".into(),
                "-rpath".into(),
                "-Xlinker".into(),
                directory.as_os_str().to_owned(),
            ]);
        }
    }
}

fn sdk_link_flags(
    tools: &Tools,
    sdk: &sdk::Sdk,
    shared: bool,
    args: &mut Vec<OsString>,
) -> Result<(), Error> {
    if !shared {
        args.push(sdk.library(tools.sanitizer)?.into_os_string());
        args.extend(platform_link_flags(&tools.target));
        return Ok(());
    }
    let library = sdk.shared_library()?;
    if tools.target.contains("windows") {
        args.push(library.into_os_string());
        args.extend(platform_link_flags(&tools.target));
        return Ok(());
    }
    let directory = sdk.root.join("lib");
    args.extend([
        library.into_os_string(),
        "-pthread".into(),
        "-Xlinker".into(),
        "-rpath".into(),
        "-Xlinker".into(),
        directory.into_os_string(),
    ]);
    if tools.target.contains("linux") {
        args.extend([
            "-Wl,--build-id=uuid,-z,separate-code,-z,relro,-z,now".into(),
            "-Wl,--export-dynamic-symbol=__llam_managed_anchor_*".into(),
            "-ldl".into(),
        ]);
    }
    Ok(())
}

fn link_key<'a>(
    cache: &objects::Objects<'_>,
    support: &RuntimeSupport,
    files: impl Iterator<Item = &'a PathBuf>,
) -> Option<crate::external::Digest> {
    use crate::{
        build_cache::{identity, read},
        external::digest::sha256,
    };
    let digests = files
        .map(|path| read(path, 64 * 1024 * 1024).map(|data| sha256(&data)))
        .collect::<Option<Vec<_>>>()?;
    let flags = support.bits().to_le_bytes();
    let runtime = if cache.runtime == Runtime::Llam {
        b"llam".as_slice()
    } else {
        b"none".as_slice()
    };
    let mut fields = vec![
        cache.toolchain.0.as_slice(),
        cache.profile.as_bytes(),
        runtime,
        &flags,
    ];
    fields.extend(digests.iter().map(|digest| digest.0.as_slice()));
    Some(identity("cavo.native.link.v1", &fields))
}
fn c_flags(tools: &Tools, sdk: Option<&sdk::Sdk>, support: &RuntimeSupport) -> Vec<OsString> {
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
    }
    if let Some(sdk) = sdk {
        args.extend([
            "-DCAVO_WITH_LLAM".into(),
            "-I".into(),
            sdk.root.join("include").into_os_string(),
        ]);
    }
    if support.io {
        args.push("-DCAVO_WITH_IO".into());
    }
    if (support.io || support.std_math || support.sys_io || support.tls)
        && sdk.is_none()
        && !tools.target.contains("windows")
    {
        args.push("-pthread".into());
    }
    args
}

fn headers(scratch: &scratch::Scratch, support: &RuntimeSupport) -> Result<(), Error> {
    scratch.write("cavo.h", include_str!("../../../runtime/cavo.h"))?;
    if support.supervised {
        scratch.write(
            "supervised.h",
            include_str!("../../../runtime/supervised.h"),
        )?;
    }
    Ok(())
}

fn sources<'a>(
    support: &RuntimeSupport,
    host: Option<&'a str>,
    windows: bool,
) -> Vec<(&'static str, &'a str)> {
    let mut sources = vec![("support.c", SUPPORT)];
    sources.extend(host.map(|host| (HOST, host)));
    let optional = [
        (
            support.supervised,
            "supervised.c",
            include_str!("../../../runtime/supervised.c"),
        ),
        (
            support.task_local,
            "task_local.c",
            include_str!("../../../runtime/task_local.c"),
        ),
        (
            support.time,
            "time.c",
            include_str!("../../../runtime/time.c"),
        ),
        (
            support.channel,
            "channel.c",
            include_str!("../../../runtime/channel.c"),
        ),
        (
            support.shared,
            "shared.c",
            include_str!("../../../runtime/shared.c"),
        ),
        (
            support.cell,
            "cell.c",
            include_str!("../../../runtime/cell.c"),
        ),
        (
            support.atomic,
            "atomic.c",
            include_str!("../../../runtime/atomic.c"),
        ),
        (
            support.wide,
            "wide.c",
            include_str!("../../../runtime/wide.c"),
        ),
        (
            support.format,
            "format.c",
            include_str!("../../../runtime/format.c"),
        ),
        (
            support.format,
            "format_float.c",
            include_str!("../../../runtime/format_float.c"),
        ),
        (support.io, "io.c", include_str!("../../../runtime/io.c")),
        (
            support.std_math,
            "std_math.c",
            include_str!("../../../runtime/std_math.c"),
        ),
        (
            support.std_system,
            "std_system.c",
            include_str!("../../../runtime/std_system.c"),
        ),
        (
            support.sys_io,
            "sys_io.c",
            include_str!("../../../runtime/sys_io.c"),
        ),
        (
            support.sys_io && windows,
            "win_sys_io.c",
            concat!(
                include_str!("../../../runtime/win_sys_io.h"),
                include_str!("../../../runtime/win_sys_net.c"),
                include_str!("../../../runtime/win_sys_fs.c"),
                include_str!("../../../runtime/win_sys_process.c"),
                include_str!("../../../runtime/win_sys_io.c"),
            ),
        ),
        (support.tls, "tls.c", include_str!("../../../runtime/tls.c")),
    ];
    sources.extend(
        optional
            .into_iter()
            .filter_map(|(used, file, input)| used.then_some((file, input))),
    );
    sources
}
