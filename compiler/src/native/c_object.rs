//! Embedded metadata and object bytes are atomically published together. Link
//! consumes a bounded immutable copy, checked against the reviewed artifact pin.
use super::*;
use crate::{
    c_abi,
    external::{
        Digest,
        digest::sha256,
        json::{self, Json},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    io::Read,
};

const MAX_OBJECT: u64 = 64 * 1024 * 1024;
const MAX_SOURCE: u64 = 8 * 1024 * 1024;
const MAX_METADATA: u64 = 262_144;

pub(super) fn compile(
    source: c_abi::TypedSource<'_>,
    tools: &Tools,
    path: &Path,
    output: &Path,
) -> Result<CObject, Error> {
    let interface = c_abi::source_interface(source, &tools.target).map_err(|problem| Error {
        code: "E-C-ABI",
        span: Some(problem.span),
        message: problem.message,
        notes: Vec::new(),
        helps: Vec::new(),
        stack_frame: None,
    })?;
    let source = bounded(path, MAX_SOURCE)?;
    let text = std::str::from_utf8(&source)
        .map_err(|_| failure("E-C-ABI-SOURCE", "C source must be UTF-8"))?;
    let output = ordinary_output(output)?;
    let scratch = scratch::Scratch::new(output.parent().expect("absolute output parent"))?;
    scratch.write("cavo_abi.h", &interface.header)?;
    let filename =
        std::path::absolute(path).map_err(|error| failure("E-C-ABI-SOURCE", error.to_string()))?;
    let text = format!(
        "#line 1 {}\n{text}",
        json::quote(&filename.to_string_lossy())
    );
    let input = scratch.write("source.c", &text)?;
    let object = scratch.file("source.o");
    compile_object(
        tools,
        &input,
        &object,
        path.parent().unwrap_or(Path::new(".")),
    )?;
    let names = symbols(tools, &object)?;
    let descriptor = metadata(&interface, sha256(&source), &names);
    let marked = mark_object(tools, &scratch, &object, &descriptor)?;
    let identity = sha256(&bounded(&marked, MAX_OBJECT)?);
    std::fs::rename(marked, &output).map_err(|error| {
        failure(
            "E-C-ABI-OUTPUT",
            format!("{error}; previous output was preserved"),
        )
    })?;
    Ok(CObject {
        identity,
        interface: interface.identity,
        target: tools.target.clone(),
    })
}

fn mark_object(
    tools: &Tools,
    scratch: &scratch::Scratch,
    object: &Path,
    descriptor: &str,
) -> Result<PathBuf, Error> {
    let metadata = scratch.write("metadata.json", descriptor)?;
    let marked = scratch.file("qualified.o");
    tools.invoke(
        "llvm-objcopy",
        vec![
            format!(
                "--add-section={}={}",
                section(&tools.target),
                metadata.display()
            )
            .into(),
            object.as_os_str().into(),
            marked.as_os_str().into(),
        ],
        false,
    )?;
    Ok(marked)
}

fn compile_object(tools: &Tools, input: &Path, object: &Path, include: &Path) -> Result<(), Error> {
    let mut arguments: Vec<OsString> = [
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fno-builtin",
        "-fno-stack-protector",
        "-fno-crash-diagnostics",
        "-Xclang",
        "-fstack-clash-protection",
        "-c",
    ]
    .map(OsString::from)
    .to_vec();
    arguments.extend(tools.system_flags.iter().cloned());
    arguments.extend(tools.sanitizer.flags().iter().map(OsString::from));
    arguments.extend([
        "-iquote".into(),
        include.as_os_str().into(),
        input.as_os_str().into(),
        "-o".into(),
        object.as_os_str().into(),
    ]);
    tools.invoke("clang", arguments, false)?;
    Ok(())
}

fn metadata(interface: &c_abi::Interface, source: Digest, symbols: &BTreeSet<String>) -> String {
    let symbols = symbols
        .iter()
        .map(|name| json::quote(name))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "{{\"format\":\"cavo-c-object\",\"schema\":1,\"compiler\":{},\"llvm\":{},\"target\":{},\"internal_abi\":{},\"interface\":{},\"source\":{},\"symbols\":[{symbols}]}}\n",
        json::quote(env!("CARGO_PKG_VERSION")),
        json::quote(LLVM_VERSION),
        json::quote(&interface.target),
        c_abi::INTERNAL_ABI,
        json::quote(&interface.identity.to_string()),
        json::quote(&source.to_string())
    )
}

pub(super) fn validate(
    tools: &Tools,
    scratch: &scratch::Scratch,
    paths: &[PathBuf],
    interface: &c_abi::Interface,
    external: &[crate::external::SummaryReport],
) -> Result<Vec<PathBuf>, Error> {
    if paths.len() > 128 {
        return Err(failure(
            "E-C-ABI-OBJECT",
            "at most 128 C objects may be linked",
        ));
    }
    let mut objects = Vec::new();
    let mut providers = BTreeSet::new();
    for (index, path) in paths.iter().enumerate() {
        let bytes = bounded(path, MAX_OBJECT)?;
        let digest = sha256(&bytes);
        let object = scratch.file(&format!("c-object-{index}.o"));
        std::fs::write(&object, bytes)
            .map_err(|error| failure("E-C-ABI-OBJECT", error.to_string()))?;
        let metadata = scratch.file(&format!("c-object-{index}.json"));
        let copy = scratch.file(&format!("c-object-{index}-checked.o"));
        tools
            .invoke(
                "llvm-objcopy",
                vec![
                    format!(
                        "--dump-section={}={}",
                        section(&tools.target),
                        metadata.display()
                    )
                    .into(),
                    object.as_os_str().into(),
                    copy.into_os_string(),
                ],
                false,
            )
            .map_err(|error| {
                failure(
                    "E-C-ABI-OBJECT",
                    format!(
                        "{}: missing or invalid Cavo ABI marker: {error}",
                        path.display()
                    ),
                )
            })?;
        let names = decode_metadata(&bounded(&metadata, MAX_METADATA)?, interface)?;
        if names != symbols(tools, &object)? {
            return Err(failure(
                "E-C-ABI-OBJECT",
                "C object symbol inventory changed",
            ));
        }
        validate_artifacts(&names, digest, interface, external)?;
        for name in names {
            if !providers.insert(name) {
                return Err(failure(
                    "E-C-ABI-OBJECT",
                    "two linked C objects define the same public symbol",
                ));
            }
        }
        objects.push(object);
    }
    Ok(objects)
}

fn validate_artifacts(
    names: &BTreeSet<String>,
    digest: Digest,
    interface: &c_abi::Interface,
    external: &[crate::external::SummaryReport],
) -> Result<(), Error> {
    for function in interface
        .functions
        .iter()
        .filter(|function| names.contains(&function.name))
    {
        let Some(summary) = external.iter().find(|summary| {
            summary.function == function.definition
                && summary.status == crate::external::SummaryStatus::Assumed
        }) else {
            return Err(failure(
                "E-C-ABI-ARTIFACT",
                "a linked C definition requires its explicit trusted external summary",
            ));
        };
        if summary.declared_artifact != digest {
            return Err(failure(
                "E-C-ABI-ARTIFACT",
                format!(
                    "the actual C object for `{}` does not match its trusted artifact hash",
                    function.name
                ),
            ));
        }
    }
    Ok(())
}

fn decode_metadata(bytes: &[u8], interface: &c_abi::Interface) -> Result<BTreeSet<String>, Error> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| failure("E-C-ABI-OBJECT", "ABI marker is not UTF-8"))?;
    let Json::Object(mut object) = json::parse_bounded(text, MAX_METADATA as usize, 8192)
        .map_err(|error| failure("E-C-ABI-OBJECT", error))?
    else {
        return Err(failure("E-C-ABI-OBJECT", "ABI marker must be an object"));
    };
    if take_string(&mut object, "format")? != "cavo-c-object"
        || !matches!(object.remove("schema"), Some(Json::Number(1)))
        || take_string(&mut object, "compiler")? != env!("CARGO_PKG_VERSION")
        || take_string(&mut object, "llvm")? != LLVM_VERSION
        || take_string(&mut object, "target")? != interface.target
        || !matches!(object.remove("internal_abi"), Some(Json::Number(value)) if value == u64::from(c_abi::INTERNAL_ABI))
        || take_string(&mut object, "interface")? != interface.identity.to_string()
    {
        return Err(failure(
            "E-C-ABI-MISMATCH",
            "C object target, producer or interface does not match this compilation",
        ));
    }
    if Digest::parse(&take_string(&mut object, "source")?).is_none() {
        return Err(failure("E-C-ABI-OBJECT", "invalid C source digest"));
    }
    let Some(Json::Array(symbols)) = object.remove("symbols") else {
        return Err(failure("E-C-ABI-OBJECT", "missing C object symbols"));
    };
    let mut names = BTreeSet::new();
    for symbol in symbols {
        let Json::String(symbol) = symbol else {
            return Err(failure("E-C-ABI-OBJECT", "invalid C object symbol"));
        };
        if !names.insert(symbol) {
            return Err(failure("E-C-ABI-OBJECT", "duplicate C object symbol"));
        }
    }
    if !object.is_empty() {
        return Err(failure("E-C-ABI-OBJECT", "unknown C object marker field"));
    }
    Ok(names)
}

fn take_string(object: &mut BTreeMap<String, Json>, key: &str) -> Result<String, Error> {
    if let Some(Json::String(value)) = object.remove(key) {
        Ok(value)
    } else {
        Err(failure(
            "E-C-ABI-OBJECT",
            format!("missing ABI marker string `{key}`"),
        ))
    }
}

fn symbols(tools: &Tools, object: &Path) -> Result<BTreeSet<String>, Error> {
    let output = tools.invoke(
        "llvm-nm",
        vec![
            "--defined-only".into(),
            "--extern-only".into(),
            "--format=posix".into(),
            object.as_os_str().into(),
        ],
        false,
    )?;
    let mut symbols = BTreeSet::new();
    for line in output.lines() {
        let Some(name) = line.split_whitespace().next() else {
            continue;
        };
        symbols.insert(
            if tools.target.contains("apple") {
                name.strip_prefix('_').unwrap_or(name)
            } else {
                name
            }
            .to_owned(),
        );
    }
    Ok(symbols)
}

fn bounded(path: &Path, limit: u64) -> Result<Vec<u8>, Error> {
    let metadata = std::fs::symlink_metadata(path)
        .map_err(|error| failure("E-C-ABI-INPUT", error.to_string()))?;
    if !metadata.is_file() || metadata.file_type().is_symlink() || metadata.len() > limit {
        return Err(failure(
            "E-C-ABI-INPUT",
            "C inputs must be bounded ordinary files",
        ));
    }
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .and_then(|file| file.take(limit + 1).read_to_end(&mut bytes))
        .map_err(|error| failure("E-C-ABI-INPUT", error.to_string()))?;
    if bytes.len() as u64 > limit {
        return Err(failure("E-C-ABI-INPUT", "C input exceeds its byte budget"));
    }
    Ok(bytes)
}

fn ordinary_output(path: &Path) -> Result<PathBuf, Error> {
    let path =
        std::path::absolute(path).map_err(|error| failure("E-C-ABI-OUTPUT", error.to_string()))?;
    if std::fs::symlink_metadata(&path)
        .is_ok_and(|metadata| !metadata.is_file() || metadata.file_type().is_symlink())
    {
        return Err(failure(
            "E-C-ABI-OUTPUT",
            "C output must be an ordinary file",
        ));
    }
    Ok(path)
}
fn section(target: &str) -> &'static str {
    if target.contains("apple") {
        "__CAVO,__abi"
    } else {
        ".cavo.abi"
    }
}
