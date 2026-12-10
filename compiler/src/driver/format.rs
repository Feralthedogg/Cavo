mod indentation;

use super::*;
use crate::{source::FileId, syntax::parser};
use std::{borrow::Cow, fs, path::Path};

pub(super) struct IndentEdit {
    pub(super) line: usize,
    offset: usize,
    pub(super) before: usize,
    pub(super) spaces: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Output {
    Stdout,
    Check,
    Write,
}

const FMT_USAGE: &str = "Usage: cavoite fmt [--check|--write] [FILE|DIR...]";
const MAX_WALK_DEPTH: usize = 64;

pub(super) fn run(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let (mode, paths) = match arguments.split_first() {
        Some((option, _)) if option == "--help" || option == "-h" => {
            writeln!(output, "{FMT_USAGE}")?;
            return Ok(0);
        }
        Some((option, paths)) if option == "--check" => (Output::Check, paths),
        Some((option, paths)) if option == "--write" => (Output::Write, paths),
        _ => (Output::Stdout, arguments),
    };
    let literal = paths.first().is_some_and(|option| option == "--");
    let paths = if literal { &paths[1..] } else { paths };
    let bad_flag = !literal
        && paths
            .iter()
            .any(|path| path.as_encoded_bytes().starts_with(b"-"));
    if bad_flag || (mode == Output::Stdout && paths.len() != 1) {
        writeln!(error, "{FMT_USAGE}")?;
        return Ok(2);
    }
    let files = match collect_targets(mode, paths) {
        Ok(Some(files)) => files,
        Ok(None) => {
            writeln!(error, "{FMT_USAGE}")?;
            return Ok(2);
        }
        Err(problem) => {
            writeln!(error, "cavoite: {problem}")?;
            return Ok(2);
        }
    };
    let mut status = 0;
    for path in files {
        status = status.max(format_file(&path, mode, output, error)?);
    }
    Ok(status)
}

fn collect_targets(mode: Output, inputs: &[OsString]) -> Result<Option<Vec<PathBuf>>, String> {
    if mode == Output::Stdout {
        return Ok(Some(vec![PathBuf::from(&inputs[0])]));
    }
    if inputs.is_empty() {
        let Some(root) = default_package_root() else {
            return Ok(None);
        };
        let mut files = Vec::new();
        walk_directory(&root, 0, &mut files)?;
        files.sort_unstable();
        return Ok(Some(files));
    }
    let mut files = Vec::new();
    for raw in inputs {
        let path = Path::new(raw);
        if path.is_dir() {
            walk_directory(path, 0, &mut files)?;
        } else {
            files.push(path.to_path_buf());
        }
    }
    files.sort_unstable();
    files.dedup();
    Ok(Some(files))
}

fn default_package_root() -> Option<PathBuf> {
    let cwd = std::env::current_dir().ok()?;
    let manifest = super::target::find_manifest_upward(&cwd)?;
    manifest.parent().map(Path::to_path_buf)
}

fn walk_directory(directory: &Path, depth: usize, output: &mut Vec<PathBuf>) -> Result<(), String> {
    if depth > MAX_WALK_DEPTH {
        return Err(format!(
            "{}: directory nesting exceeds limit ({MAX_WALK_DEPTH})",
            directory.display()
        ));
    }
    let entries =
        fs::read_dir(directory).map_err(|problem| format!("{}: {problem}", directory.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|problem| format!("{}: {problem}", directory.display()))?
            .path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|problem| format!("{}: {problem}", path.display()))?;
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let skip = path
                .file_name()
                .is_some_and(|name| name == "target" || name == ".git");
            if !skip {
                walk_directory(&path, depth + 1, output)?;
            }
        } else if path.extension().is_some_and(|ext| ext == "cavo") {
            output.push(path);
        }
    }
    Ok(())
}

fn format_file(
    path: &Path,
    mode: Output,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let mut compilation = Compilation::default();
    let source = fs::read_to_string(path).and_then(|source| {
        compilation
            .sources
            .add(path, source)
            .map_err(io::Error::other)
    });
    let file = match source {
        Ok(file) => file,
        Err(problem) => {
            writeln!(error, "{}: {problem}", path.display())?;
            return Ok(2);
        }
    };
    let Some(edits) = format_input(&mut compilation, file) else {
        emit_diagnostics(&compilation, error)?;
        return Ok(1);
    };
    let text = compilation.sources.file(file).text();
    match mode {
        Output::Stdout => output.write_all(apply(text, &edits).as_bytes())?,
        Output::Check if !edits.is_empty() => {
            writeln!(error, "{} needs formatting", path.display())?;
            return Ok(1);
        }
        Output::Write if !edits.is_empty() => {
            let formatted = apply(text, &edits);
            if let Err(problem) = crate::artifact::rewrite_source(path, text, &formatted) {
                writeln!(error, "{}: {problem}", path.display())?;
                return Ok(2);
            }
        }
        _ => {}
    }
    Ok(0)
}

pub(super) fn formatting_edits(text: &str) -> Option<Vec<IndentEdit>> {
    let mut compilation = Compilation::default();
    let file = compilation.sources.add("<editor>", text.to_owned()).ok()?;
    format_input(&mut compilation, file)
}

fn format_input(compilation: &mut Compilation, file: FileId) -> Option<Vec<IndentEdit>> {
    let source = compilation.sources.file(file);
    let tokens = lexer::lex(
        source,
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    parser::parse(
        file,
        &tokens,
        &mut compilation.symbols,
        &mut compilation.ast,
        &mut compilation.diagnostics,
    );
    compilation
        .diagnostics
        .is_empty()
        .then(|| indentation::edits(source, &tokens, &compilation.ast))
}

fn apply<'a>(source: &'a str, edits: &[IndentEdit]) -> Cow<'a, str> {
    if edits.is_empty() {
        return Cow::Borrowed(source);
    }
    let mut output = String::with_capacity(source.len());
    let mut copied = 0;
    for edit in edits {
        output.push_str(&source[copied..edit.offset]);
        output.extend(std::iter::repeat_n(' ', edit.spaces));
        copied = edit.offset + edit.before;
    }
    output.push_str(&source[copied..]);
    Cow::Owned(output)
}
