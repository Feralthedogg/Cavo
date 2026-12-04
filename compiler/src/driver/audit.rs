use super::*;
use std::path::Path;

mod report;
pub(super) use report::run as report_io;

pub(super) fn json(compilation: &Compilation) -> String {
    compilation.contract_audit.json(
        compilation
            .mir_analysis
            .as_ref()
            .map(|analysis| &analysis.contracts),
        &compilation.sources,
        &compilation.contract_context,
    )
}

pub(super) fn write(compilation: &Compilation, path: Option<&Path>) -> io::Result<()> {
    let Some(path) = path else {
        return Ok(());
    };
    let absolute = std::path::absolute(path)?;
    let canonical = absolute.canonicalize().unwrap_or_else(|_| absolute.clone());
    for source in compilation.sources.files() {
        let source = source
            .path
            .canonicalize()
            .unwrap_or_else(|_| source.path.clone());
        if canonical == source {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "contract report would overwrite a compilation input",
            ));
        }
    }
    outputs::atomic_text(&absolute, &json(compilation)).map_err(io::Error::other)
}

pub(super) fn explain(
    code: &Path,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let Some(code) = code.to_str() else {
        writeln!(error, "cavoite: diagnostic codes must be UTF-8")?;
        return Ok(2);
    };
    let Some(explanation) = explanation(code) else {
        writeln!(error, "cavoite: no explanation is registered for {code:?}")?;
        return Ok(2);
    };
    writeln!(output, "cavoite / {code}\n\n{explanation}")?;
    Ok(0)
}

fn explanation(code: &str) -> Option<&'static str> {
    Some(match code {
        "E-CONTRACT-003" => {
            "The evidence required by this operation is not established. This does not prove that the pointer is invalid. Inspect the missing lifetime, range, initialization and permission conditions. Derive raw pointers from valid references or state the external owner's justified contract. A contract block alone grants no permission."
        }
        "E-CONTRACT-004" => {
            "A required condition has a reachable violation witness, such as a definite free or consumed ownership permission. Follow the related source locations and inspect any assumptions on which that witness depends. Reestablish ownership or use a current allocation; adding assume cannot revive consumed authority."
        }
        "E-CONTRACT-ASSUME" => {
            "An assumption needs a logical predicate and a nonempty because reason inside a contract boundary. Assumed evidence remains visible as trust and never becomes independently proven evidence. An assumption cannot contradict a definite violation or bypass a live loan."
        }
        "E-CONTRACT-BOUNDARY" => {
            "This operation requires an explicit contract boundary. The boundary makes the low-level obligation visible; it does not establish readability, initialization, lifetime or exclusive access. Supply checked evidence or a justified assumption at the actual ownership boundary."
        }
        "E-CONTRACT-OLD" => {
            "old observes scalar entry-state values in an ensures clause. It takes one scalar expression, has no generic arguments and cannot be used in ordinary executable code or a requires clause."
        }
        "E-CONTRACT-REFINE" => {
            "The implementation must refine the public contract. It may not strengthen the caller's requirements, weaken promised results or erase required safety obligations through a callback or wrapper. Keep the declared boundary stable and check its body separately."
        }
        "E-CONTRACT-LIMIT" => {
            "Contract analysis exhausted a bounded resource or could not represent a required proof. The operation is not approved as safe. Simplify the proof or implementation, and retain the full report when reporting an analyzer limitation."
        }
        "E-CONTRACT-LOCAL-ASSUME" => {
            "--deny-local-assume forbids assumptions and trusted contract impls introduced by this compilation's local sources. Independently checked imported module premises and explicitly trusted external summaries stay visible in the report but are governed by their separate trust policy. Prove the obligation or review the local trust before removing this option."
        }
        "E-IMPL-TRUST" => {
            "A manual transfer guarantee requires a supported structural marker, an owning nominal type and a nonempty reason. The audit report records the target type, reason and dependencies. A trusted impl is an assumption, not a proof of Send or Sync."
        }
        "E-FRONTEND-STAGE" => {
            "A required safety analysis is unavailable for this program. This is distinct from an unknown proof query or a witnessed violation. Native code generation remains closed until every required analysis covers the executed path."
        }
        _ => return None,
    })
}
