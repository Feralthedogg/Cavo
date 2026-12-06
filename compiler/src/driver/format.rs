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

pub(super) fn run(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let (mode, paths) = match arguments.split_first() {
        Some((option, _)) if option == "--help" || option == "-h" => {
            writeln!(output, "Usage: cavoite fmt [--check|--write] FILE...")?;
            return Ok(0);
        }
        Some((option, paths)) if option == "--check" => (Output::Check, paths),
        Some((option, paths)) if option == "--write" => (Output::Write, paths),
        _ => (Output::Stdout, arguments),
    };
    let literal = paths.first().is_some_and(|option| option == "--");
    let paths = if literal { &paths[1..] } else { paths };
    if paths.is_empty()
        || mode == Output::Stdout && paths.len() != 1
        || !literal
            && paths
                .iter()
                .any(|path| path.as_encoded_bytes().starts_with(b"-"))
    {
        writeln!(error, "Usage: cavoite fmt [--check|--write] FILE...")?;
        return Ok(2);
    }

    let mut status = 0;
    for path in paths {
        status = status.max(format_file(Path::new(path), mode, output, error)?);
    }
    Ok(status)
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
