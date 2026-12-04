use super::*;
use crate::{
    source::FileId,
    syntax::{
        parser,
        token::{Token, TokenKind},
    },
};
use std::{fs, path::Path};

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
    let Some(formatted) = format_input(&mut compilation, file) else {
        emit_diagnostics(&compilation, error)?;
        return Ok(1);
    };
    let text = compilation.sources.file(file).text();
    match mode {
        Output::Stdout => output.write_all(formatted.as_bytes())?,
        Output::Check if text != formatted => {
            writeln!(error, "{} needs formatting", path.display())?;
            return Ok(1);
        }
        Output::Write if text != formatted => {
            if let Err(problem) = crate::artifact::rewrite_source(path, text, &formatted) {
                writeln!(error, "{}: {problem}", path.display())?;
                return Ok(2);
            }
        }
        _ => {}
    }
    Ok(0)
}

pub(super) fn format_text(text: &str) -> Option<String> {
    let mut compilation = Compilation::default();
    let file = compilation.sources.add("<editor>", text.to_owned()).ok()?;
    format_input(&mut compilation, file)
}

fn format_input(compilation: &mut Compilation, file: FileId) -> Option<String> {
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
        .then(|| indent(source.text(), &tokens))
}

fn indent(source: &str, tokens: &[Token]) -> String {
    let mut output = String::with_capacity(source.len());
    let mut copied = 0;
    let mut line_start = 0;
    let mut next_newline = source.find('\n');
    let mut depth = 0usize;
    let mut formats = 0usize;
    for token in tokens {
        let kind = token.kind;
        if kind == TokenKind::Eof {
            break;
        }
        let start = token.span.start as usize;
        while let Some(newline) = next_newline.filter(|&newline| newline < start) {
            line_start = newline + 1;
            next_newline = source[line_start..]
                .find('\n')
                .map(|offset| line_start + offset);
        }
        if formats == 0 {
            if kind == TokenKind::RightBrace {
                depth = depth.saturating_sub(1);
            }
            if line_start >= copied
                && source.as_bytes()[line_start..start]
                    .iter()
                    .all(|byte| matches!(byte, b' ' | b'\t'))
            {
                output.push_str(&source[copied..line_start]);
                for _ in 0..depth {
                    output.push_str("    ");
                }
                copied = start;
            }
            if kind == TokenKind::LeftBrace {
                depth += 1;
            }
        }
        match kind {
            TokenKind::FormatStart => formats += 1,
            TokenKind::FormatEnd => formats = formats.saturating_sub(1),
            _ => {}
        }
    }
    output.push_str(&source[copied..]);
    output
}
