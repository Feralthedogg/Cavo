use super::*;
use std::fmt::Write as _;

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

struct HostSource {
    text: String,
    variant: u8,
}

impl HostSource {
    fn new(input: &str, support: &RuntimeSupport, managed: bool) -> Self {
        let mut text = String::new();
        let mut variant = 0;
        let definitions = [
            ("CAVO_WITH_IO", support.io),
            ("CAVO_WITH_CHANNEL", managed && support.channel),
            (
                "CAVO_ONE_PORTABLE_WORKER",
                managed && !support.parallel_tasks,
            ),
        ];
        for (index, (name, enabled)) in definitions.into_iter().enumerate() {
            if enabled {
                writeln!(text, "#define {name} 1").expect("write to String");
                variant |= 1 << index;
            }
        }
        text.push_str(input);
        Self { text, variant }
    }
}

struct Source<'a> {
    file: &'static str,
    text: &'a str,
    host_variant: u8,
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
    let windows = tools.target.contains("windows");
    let pthread = sdk.is_none()
        && !windows
        && (support.io || support.std_math || support.sys_io || support.tls);
    let flags = c_flags(tools, sdk, pthread);
    let host = host.map(|input| HostSource::new(input, support, sdk.is_some()));
    let sources = sources(support, host.as_ref(), windows);
    let mut args = flags.clone();
    if let Some(linker) = &tools.linker {
        linker.add_link_flags(&mut args);
    }
    let runtime_paths = if let Some(cache) = cache {
        let paths = cached_objects(tools, scratch, support, &sources, &flags, pthread, cache)?;
        args.extend(paths.iter().map(|path| path.as_os_str().to_owned()));
        paths
    } else {
        headers(scratch, support)?;
        for source in sources {
            args.push(scratch.write(source.file, source.text)?.into_os_string());
        }
        Vec::new()
    };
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
    add_system_libraries(&tools.target, support, sdk.is_some(), &mut args);
    args.extend(["-o".into(), output.as_os_str().into()]);
    Ok(LinkCommand { args, key })
}

fn cached_objects(
    tools: &Tools,
    scratch: &scratch::Scratch,
    support: &RuntimeSupport,
    sources: &[Source<'_>],
    flags: &[OsString],
    pthread: bool,
    cache: &objects::Objects<'_>,
) -> Result<Vec<PathBuf>, Error> {
    let cache = objects::Objects {
        profile: "runtime",
        ..*cache
    };
    let mut headers_written = false;
    sources
        .iter()
        .map(|input| {
            // Keep different host configurations in separate slots. A cached
            // object can be linked while another build uses different flags.
            let variant = input.host_variant | (u8::from(pthread) << 3);
            let name = format!("c-{variant}-{}", input.file);
            let unit = objects::Unit {
                name: &name,
                input: input.text,
            };
            let object = cache.cached(unit, scratch, |object| {
                if !headers_written {
                    headers(scratch, support)?;
                    headers_written = true;
                }
                let source = scratch.write(input.file, input.text)?;
                let mut compile = flags.to_vec();
                compile.extend([
                    "-c".into(),
                    source.into_os_string(),
                    "-o".into(),
                    object.as_os_str().into(),
                ]);
                tools.invoke("clang", compile, false)?;
                Ok(0)
            })?;
            object.trace(&name);
            Ok(object.path)
        })
        .collect()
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

fn add_system_libraries(
    target: &str,
    support: &RuntimeSupport,
    managed: bool,
    args: &mut Vec<OsString>,
) {
    if target.contains("windows") {
        if support.sys_io {
            args.push("-lbcrypt".into());
        }
        if support.std_system {
            args.push("-lntdll".into());
        }
        if !managed && (support.sys_io || support.std_system || support.tls) {
            args.push("-lws2_32".into());
        }
    } else if support.std_math {
        args.push("-lm".into());
    }
    if support.tls && !managed && target.contains("linux") {
        args.push("-ldl".into());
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
fn c_flags(tools: &Tools, sdk: Option<&sdk::Sdk>, pthread: bool) -> Vec<OsString> {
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
    if pthread {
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
    host: Option<&'a HostSource>,
    windows: bool,
) -> Vec<Source<'a>> {
    let common = |file, text| Source {
        file,
        text,
        host_variant: 0,
    };
    let mut sources = vec![common("support.c", SUPPORT)];
    sources.extend(host.map(|host| Source {
        file: HOST,
        text: &host.text,
        host_variant: host.variant,
    }));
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
            .filter_map(|(used, file, input)| used.then_some(common(file, input))),
    );
    sources
}
