use super::*;
use crate::{
    c_abi::{self, TypedSource},
    external::{digest::sha256, json::quote},
};
use std::{ffi::OsStr, fs, path::Path};

mod clang;
mod fixture;
mod header;

const USAGE: &str = "Usage: cavoite bindgen HEADER --target TRIPLE --library-object FILE.o [-I DIR] [--sysroot DIR] [--llvm-bin DIR] -o DIR";

struct Options {
    header: PathBuf,
    object: PathBuf,
    directory: PathBuf,
    target: String,
    bin: Option<PathBuf>,
    sysroot: Option<PathBuf>,
    includes: Vec<PathBuf>,
}

pub(super) fn run(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if arguments == ["--help"] || arguments == ["-h"] {
        writeln!(output, "{USAGE}")?;
        return Ok(0);
    }
    let Some(options) = parse(arguments)? else {
        writeln!(error, "{USAGE}")?;
        return Ok(2);
    };
    generate(&options, error)?;
    writeln!(output, "generated {}", options.directory.display())?;
    Ok(0)
}

fn parse(arguments: &[OsString]) -> io::Result<Option<Options>> {
    let mut args = arguments.iter();
    let Some(header) = args
        .next()
        .filter(|p| !p.to_string_lossy().starts_with('-'))
    else {
        return Ok(None);
    };
    let (mut target, mut object, mut directory, mut bin, mut sysroot) =
        (None, None, None, None, None);
    let mut includes = Vec::new();
    while let Some(flag) = args.next() {
        let Some(value) = args.next() else {
            return Ok(None);
        };
        match flag.to_str() {
            Some("--target") if target.is_none() => target = value.to_str().map(str::to_owned),
            Some("--library-object") if object.is_none() => object = Some(PathBuf::from(value)),
            Some("-o") if directory.is_none() => directory = Some(PathBuf::from(value)),
            Some("--llvm-bin") if bin.is_none() => bin = Some(PathBuf::from(value)),
            Some("--sysroot") if sysroot.is_none() => sysroot = Some(PathBuf::from(value)),
            Some("-I") => includes.push(PathBuf::from(value)),
            _ => return Ok(None),
        }
    }
    let (Some(target), Some(object), Some(directory)) = (target, object, directory) else {
        return Ok(None);
    };
    if target.is_empty()
        || !target
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
    {
        return Err(io::Error::other("invalid target triple"));
    }
    let header = fs::canonicalize(header)?;
    let meta = fs::metadata(&header)?;
    if !meta.is_file() || meta.len() > 1024 * 1024 || header.to_str().is_none() {
        return Err(io::Error::other(
            "header must be a regular UTF-8 path naming a file of at most 1 MiB",
        ));
    }
    Ok(Some(Options {
        header,
        object,
        directory,
        target,
        bin,
        sysroot,
        includes,
    }))
}

fn generate(options: &Options, error: &mut dyn Write) -> io::Result<()> {
    let clang = clang::Clang::find(options)?;
    let expanded = clang.probe(&["-E", "-dD"], options.header.as_os_str())?;
    let macros = clang.probe(&["-dM", "-E"], OsStr::new("-"))?;
    let ast = clang.probe(
        &["-Xclang", "-ast-dump=json", "-fsyntax-only"],
        options.header.as_os_str(),
    )?;
    let header = header::Header::read(&ast, &macros, &options.header)?;
    let source = header.cavo();
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("bindings.cavo", source.clone())
        .map_err(io::Error::other)?;
    compilation.parse(file);
    let hir = compilation.check_types();
    if emit_diagnostics(&compilation, error)? {
        return Err(io::Error::other("generated C declarations were rejected"));
    }
    let mut hir =
        hir.ok_or_else(|| io::Error::other("could not check generated C declarations"))?;
    let abi = c_abi::source_interface(
        TypedSource {
            hir: &mut hir,
            symbols: &compilation.symbols,
            sources: &compilation.sources,
        },
        &options.target,
    )
    .map_err(io::Error::other)?;
    let check = fixture::render(&header, &abi, &hir, &compilation.symbols);
    clang.verify(&options.header, &check)?;
    let summary = super::summary::draft_document(&compilation, &hir, &options.object)?;
    if expanded != clang.probe(&["-E", "-dD"], options.header.as_os_str())? {
        return Err(io::Error::other(
            "preprocessed header changed while generating bindings",
        ));
    }
    let metadata = manifest(options, &clang, &abi, &source, &summary, &expanded);
    publish(
        &options.directory,
        [
            ("bindings.cavo", source),
            ("verify.c", check),
            ("summary.json", summary),
            ("manifest.json", metadata),
        ],
    )
}

fn manifest(
    options: &Options,
    clang: &clang::Clang,
    abi: &c_abi::Interface,
    source: &str,
    summary: &str,
    expanded: &str,
) -> String {
    let path = |path: &Path| quote(&path.to_string_lossy());
    let includes = options
        .includes
        .iter()
        .map(|p| path(p))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        concat!(
            "{{\n  \"schema\": 1,\n  \"target\": {},\n  \"clang\": {},\n  \"header\": {},",
            "\n  \"object\": {},\n  \"sysroot\": {},\n  \"includes\": [{}],",
            "\n  \"preprocessed_header\": {},\n  \"abi\": {},\n  \"bindings\": {},\n  \"summary\": {}\n}}\n"
        ),
        quote(&options.target),
        quote(&clang.version),
        path(&options.header),
        path(&options.object),
        options
            .sysroot
            .as_deref()
            .map_or_else(|| "null".into(), path),
        includes,
        quote(&sha256(expanded.as_bytes()).to_string()),
        quote(&abi.identity.to_string()),
        quote(&sha256(source.as_bytes()).to_string()),
        quote(&sha256(summary.as_bytes()).to_string())
    )
}

fn publish<const N: usize>(directory: &Path, files: [(&str, String); N]) -> io::Result<()> {
    fs::create_dir(directory)?;
    for (index, (name, content)) in files.iter().enumerate() {
        if let Err(problem) =
            crate::artifact::atomic_bytes(&directory.join(name), content.as_bytes())
        {
            for (written, _) in &files[..index] {
                let _ = fs::remove_file(directory.join(written));
            }
            let _ = fs::remove_dir(directory);
            return Err(io::Error::other(problem));
        }
    }
    Ok(())
}
