//! Preparation supplies identities, never effect claims or trust.
use super::*;
use crate::external::{digest::sha256, interface, json::quote};
use std::{fmt::Write as _, io::Read, path::Path};

pub(super) fn draft(
    compilation: &mut Compilation,
    artifact: &Path,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let hir = compilation.check_types();
    if emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    let hir = hir.expect("successful type checking");
    let text = draft_document(compilation, &hir, artifact)?;
    output.write_all(text.as_bytes())?;
    Ok(0)
}

pub(super) fn draft_document(
    compilation: &Compilation,
    hir: &crate::hir::Program,
    artifact: &Path,
) -> io::Result<String> {
    let functions = interface::interfaces(hir, &compilation.symbols, &compilation.sources)
        .ok_or_else(|| io::Error::other("cannot fingerprint every external declaration"))?;
    let functions: Vec<_> = functions
        .into_iter()
        .filter(|function| function.abi == "C")
        .collect();
    if functions.is_empty() || functions.len() > 128 {
        return Err(io::Error::other(
            "a summary draft requires between 1 and 128 external C declarations",
        ));
    }
    let digest = artifact_digest(artifact)?;
    let text = document(&functions, digest);
    if text.len() > 262_144 {
        return Err(io::Error::other(
            "summary draft exceeds the document byte limit",
        ));
    }
    Ok(text)
}

fn artifact_digest(path: &Path) -> io::Result<crate::external::Digest> {
    const LIMIT: u64 = 64 * 1024 * 1024;
    let file = std::fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("summary artifact must be a regular file"));
    }
    let mut bytes = Vec::new();
    file.take(LIMIT + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > LIMIT {
        return Err(io::Error::other("summary artifact exceeds 64 MiB"));
    }
    Ok(sha256(&bytes))
}

fn document(
    functions: &[interface::InterfaceFunction],
    artifact: crate::external::Digest,
) -> String {
    let mut text = format!(
        "{{\n  \"schema\": 3,\n  \"id\": \"unreviewed-c-abi-draft\",\n  \"version\": \"0\",\n  \"artifact\": {},\n  \"functions\": [\n",
        quote(&artifact.to_string())
    );
    for (index, function) in functions.iter().enumerate() {
        if index != 0 {
            text.push_str(",\n");
        }
        let _ = write!(
            text,
            "    {{\"name\": {}, \"abi\": \"C\", \"signature\": {}, \"effects\": {{\n      ",
            quote(&function.name),
            quote(&function.signature.to_string())
        );
        for (index, field) in [
            "no_cancel",
            "bounded",
            "no_retain",
            "no_free",
            "no_callback",
            "no_unwind",
            "no_suspend",
            "no_block",
            "no_allocate",
            "preserves_validity",
            "reads",
            "writes",
            "stores",
        ]
        .iter()
        .enumerate()
        {
            if index != 0 {
                text.push_str(", ");
            }
            let _ = write!(text, "{}: null", quote(field));
        }
        text.push_str("\n    }, \"returns\": []}");
    }
    text.push_str("\n  ]\n}\n");
    text
}
