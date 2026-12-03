use super::*;
use crate::external::{Digest, SummaryReport, SummaryStatus, digest::sha256};
use std::{collections::BTreeSet, ffi::OsString, fmt::Write as _};

pub(super) fn paths(libraries: &[PathBuf]) -> Result<Vec<PathBuf>, Error> {
    let mut names = BTreeSet::new();
    libraries
        .iter()
        .map(|path| {
            let path = tools::canonical_path(path).map_err(|error| {
                failure("E-MANAGED-LIBRARY", format!("{}: {error}", path.display()))
            })?;
            let name = path
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or_else(|| {
                    failure(
                        "E-MANAGED-LIBRARY",
                        "a managed library needs a UTF-8 file name",
                    )
                })?;
            if !names.insert(if cfg!(windows) {
                name.to_ascii_lowercase()
            } else {
                name.to_owned()
            }) {
                return Err(failure(
                    "E-MANAGED-LIBRARY",
                    format!("duplicate provider name: {name}"),
                ));
            }
            Ok(path)
        })
        .collect()
}

pub(super) fn verify(
    paths: &[PathBuf],
    sdk: Option<&sdk::Sdk>,
    reports: &[SummaryReport],
) -> Result<Vec<Digest>, Error> {
    if paths.is_empty() {
        return Ok(Vec::new());
    }
    let sdk =
        sdk.ok_or_else(|| failure("E-MANAGED-LIBRARY", "direct calls require a managed SDK"))?;
    sdk.shared_library()?;
    paths
        .iter()
        .map(|path| {
            let bytes = sdk::read(path, 64 * 1024 * 1024)
                .map_err(|error| failure("E-MANAGED-LIBRARY", error.message))?;
            let digest = sha256(&bytes);
            if !reports.iter().any(|report| {
                report.status == SummaryStatus::Assumed && report.declared_artifact == digest
            }) {
                return Err(failure(
                    "E-MANAGED-LIBRARY",
                    format!("{} has no matching trusted summary", path.display()),
                ));
            }
            pipeline::check_image(sdk, path)?;
            Ok(digest)
        })
        .collect()
}

pub(super) fn loader_path(libraries: &[PathBuf], runtime: &Path) -> Result<OsString, Error> {
    let directories = libraries
        .iter()
        .map(PathBuf::as_path)
        .chain([runtime])
        .filter_map(Path::parent);
    let current = std::env::var_os("PATH").unwrap_or_default();
    std::env::join_paths(
        directories
            .map(Path::to_path_buf)
            .chain(std::env::split_paths(&current)),
    )
    .map_err(|error| failure("E-MANAGED-LIBRARY", error.to_string()))
}

pub(super) fn link_libraries(
    tools: &Tools,
    sdk: &sdk::Sdk,
    args: &mut Vec<OsString>,
) -> Result<(), Error> {
    let runtime = sdk.shared_library()?;
    for path in tools
        .managed_libraries
        .iter()
        .map(PathBuf::as_path)
        .chain([runtime.as_path()])
    {
        args.push(path.as_os_str().into());
        if !tools.target.contains("windows")
            && let Some(dir) = path.parent()
        {
            args.extend([
                "-Xlinker".into(),
                "-rpath".into(),
                "-Xlinker".into(),
                dir.as_os_str().into(),
            ]);
        }
    }
    Ok(())
}

pub(super) fn link_exports(
    tools: &Tools,
    scratch: &scratch::Scratch,
    output: &Path,
    exports: &[String],
    args: &mut Vec<OsString>,
) -> Result<(), Error> {
    let name = output.file_name().expect("validated link output");
    if tools.target.contains("windows") {
        let mut definitions = String::from("EXPORTS\n");
        for symbol in exports {
            let _ = writeln!(definitions, "    {symbol}");
        }
        args.extend([
            "-shared".into(),
            scratch
                .write("provider.def", &definitions)?
                .into_os_string(),
        ]);
    } else if tools.target.contains("apple") {
        let mut identity = OsString::from("@rpath/");
        identity.push(name);
        let mut symbols = String::from("___llam_managed_anchor_*\n");
        for symbol in exports {
            let _ = writeln!(symbols, "_{symbol}\n___llam_managed_export.{symbol}");
        }
        args.extend([
            "-dynamiclib".into(),
            "-Xlinker".into(),
            "-install_name".into(),
            "-Xlinker".into(),
            identity,
        ]);
        args.extend([
            "-Xlinker".into(),
            "-exported_symbols_list".into(),
            "-Xlinker".into(),
            scratch.write("exports.txt", &symbols)?.into_os_string(),
        ]);
    } else if tools.target.contains("linux") {
        let mut symbols = String::from("{ global: __llam_managed_anchor_*;\n");
        for symbol in exports {
            let _ = writeln!(symbols, "  {symbol}; __llam_managed_export.{symbol};");
        }
        symbols.push_str("  local: *; };\n");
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
            scratch.write("exports.map", &symbols)?.into_os_string(),
        ]);
    } else {
        return Err(failure(
            "E-MANAGED-LIBRARY",
            "managed shared images require ELF, Mach-O or Windows x64",
        ));
    }
    Ok(())
}
