//! Declared trust is inventoried before reachability or optimization. An unused
//! premise still belongs in an audit, and an imported premise stays imported.
use super::{Report, Trust};
use crate::{
    diagnostic::Diagnostic,
    external::{
        Digest, SummaryReport, SummaryStatus,
        digest::{Sha256, sha256},
        json::quote,
    },
    hir,
    source::{FileId, SourceMap, Span},
    symbol::Interner,
};
use std::{collections::BTreeSet, fmt::Write};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuditKind {
    Assume,
    ContractImpl,
    ImportedPremise,
    ExternalSummary,
}
impl AuditKind {
    fn name(self) -> &'static str {
        match self {
            Self::Assume => "assume",
            Self::ContractImpl => "contract_impl",
            Self::ImportedPremise => "imported_premise",
            Self::ExternalSummary => "external_summary",
        }
    }
}

#[derive(Clone, Debug)]
pub struct AuditEntry {
    pub kind: AuditKind,
    pub key: Digest,
    pub owner: String,
    pub target: Option<String>,
    pub span: Span,
    pub local: bool,
    pub reason: String,
    pub dependencies: BTreeSet<Trust>,
}

#[derive(Debug, Default)]
pub struct Audit {
    pub entries: Vec<AuditEntry>,
}

#[derive(Clone, Debug)]
pub struct VerificationContext {
    pub target: String,
    pub profile: String,
    pub(crate) snapshot: Option<Digest>,
}
impl Default for VerificationContext {
    fn default() -> Self {
        Self {
            target: "unqualified".into(),
            profile: "analysis".into(),
            snapshot: None,
        }
    }
}

impl Audit {
    pub(crate) fn collect(
        hir: &hir::Program,
        symbols: &Interner,
        imported: &BTreeSet<FileId>,
    ) -> Self {
        let mut result = Self::default();
        result.source_assumptions(hir, symbols, imported);
        result.trusted_implementations(hir, symbols, imported);
        let mut premises = BTreeSet::new();
        for trust in hir.modular.assumptions.values().flatten() {
            if !premises.insert(trust.clone()) {
                continue;
            }
            if let Trust::Module {
                digest,
                source,
                start,
                reason,
            } = trust
            {
                result.entries.push(AuditEntry {
                    kind: AuditKind::ImportedPremise,
                    key: sha256(format!("module/{digest}/{source}/{start}/{reason}").as_bytes()),
                    owner: source.to_string(),
                    target: None,
                    span: Span::new(FileId(0), 0, 0),
                    local: false,
                    reason: reason.to_string(),
                    dependencies: BTreeSet::from([trust.clone()]),
                });
            }
        }
        result.sort();
        result
    }

    fn source_assumptions(
        &mut self,
        hir: &hir::Program,
        symbols: &Interner,
        imported: &BTreeSet<FileId>,
    ) {
        for function in &hir.functions {
            let owner = qualified(hir, function.definition, symbols);
            let mut ordinal = 0;
            for statement in &function.statements {
                let hir::StmtKind::Assume(assumption) = &statement.kind else {
                    continue;
                };
                self.entries.push(AuditEntry {
                    kind: AuditKind::Assume,
                    key: site_key(&owner, "assume", ordinal),
                    owner: owner.clone(),
                    target: None,
                    span: statement.span,
                    local: !imported.contains(&statement.span.file),
                    reason: assumption.reason.to_string(),
                    dependencies: BTreeSet::new(),
                });
                ordinal += 1;
            }
        }
    }

    fn trusted_implementations(
        &mut self,
        hir: &hir::Program,
        symbols: &Interner,
        imported: &BTreeSet<FileId>,
    ) {
        for (&definition, reason) in &hir.tasks.trusted {
            let Some(item) = hir
                .implementations
                .iter()
                .find(|item| item.definition == definition)
            else {
                continue;
            };
            let target = hir.types.display(item.target, symbols, &hir.definitions);
            let trait_name = item
                .trait_ref
                .as_ref()
                .map(|reference| qualified(hir, reference.definition, symbols))
                .unwrap_or_default();
            let owner = format!("{trait_name} for {target}");
            let span = hir.definitions[definition].span;
            self.entries.push(AuditEntry {
                kind: AuditKind::ContractImpl,
                key: site_key(&owner, "contract_impl", 0),
                owner,
                target: Some(target),
                span,
                local: !imported.contains(&span.file),
                reason: reason.to_string(),
                dependencies: BTreeSet::new(),
            });
        }
    }

    pub(crate) fn external(
        &mut self,
        reports: &[SummaryReport],
        hir: &hir::Program,
        symbols: &Interner,
    ) {
        self.entries
            .retain(|entry| entry.kind != AuditKind::ExternalSummary);
        for report in reports
            .iter()
            .filter(|report| report.status == SummaryStatus::Assumed)
        {
            let owner = qualified(hir, report.function, symbols);
            self.entries.push(AuditEntry {
                kind: AuditKind::ExternalSummary,
                key: sha256(format!("external/{}/{owner}", report.digest).as_bytes()),
                owner,
                target: Some(report.declared_artifact.to_string()),
                span: report.source,
                local: false,
                reason: format!("explicitly trusted {} {}", report.id, report.version),
                dependencies: BTreeSet::from([Trust::External(report.digest)]),
            });
        }
        self.sort();
    }

    fn sort(&mut self) {
        self.entries.sort_by_key(|entry| entry.key);
    }

    pub(crate) fn dependencies(&mut self, report: &Report, hir: &hir::Program, symbols: &Interner) {
        for (&definition, trust) in &report.dependencies {
            let owner = qualified(hir, definition, symbols);
            for entry in self.entries.iter_mut().filter(|entry| entry.owner == owner) {
                entry.dependencies.extend(trust.iter().cloned());
            }
        }
    }

    pub fn deny_local(&self) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        for entry in &self.entries {
            if !entry.local || !matches!(entry.kind, AuditKind::Assume | AuditKind::ContractImpl) {
                continue;
            }
            let diagnostic = Diagnostic::error("E-CONTRACT-LOCAL-ASSUME", "local trust is denied by this compilation's audit policy", entry.span)
                .primary_label(format!("this {} introduces a local assumption", entry.kind.name()))
                .note(format!("declared reason: {}", entry.reason))
                .help("establish this obligation from checked evidence, or review and remove --deny-local-assume");
            diagnostics.push(diagnostic);
        }
        diagnostics
    }

    pub fn json(
        &self,
        analysis: Option<&Report>,
        sources: &SourceMap,
        context: &VerificationContext,
    ) -> String {
        let base = analysis.unwrap_or(&Report::default()).json(sources);
        let mut entries: Vec<_> = self
            .entries
            .iter()
            .map(|entry| entry_json(entry, sources))
            .collect();
        entries.sort();
        let snapshot = context.snapshot;
        let mut verification = Sha256::default();
        write!(
            verification,
            "cavo.verification.1/{snapshot:?}/{}/{}/{base}/{entries:?}",
            context.target, context.profile
        )
        .expect("writing to a digest is infallible");
        let verification = verification.finish();
        format!(
            "{},\"comparison_key_major\":1,\"analysis\":{},\"verification\":{{\"key\":{},\"target\":{},\"profile\":{}}},\"audit\":[{}]}}\n",
            base.trim_end()
                .strip_suffix('}')
                .expect("report JSON object"),
            quote(if analysis.is_some() {
                "analyzed"
            } else {
                "unavailable"
            }),
            quote(&verification.to_string()),
            quote(&context.target),
            quote(&context.profile),
            entries.join(",")
        )
    }
}

pub(crate) fn snapshot(
    mir: &crate::mir::Program,
    hir: &hir::Program,
    sources: &SourceMap,
    symbols: &Interner,
    external: &[SummaryReport],
) -> Digest {
    // Debug formatting HIR HashMaps is intentionally excluded: randomized map
    // iteration is not an external identity. Source bytes include declarations,
    // effects and clauses; the MIR dump binds the actual verified CFG as well.
    let mut inputs: Vec<_> = sources
        .files()
        .iter()
        .map(|source| {
            (
                source.path.to_string_lossy().into_owned(),
                sha256(source.text().as_bytes()),
            )
        })
        .collect();
    inputs.sort();
    let summaries: BTreeSet<_> = external.iter().map(|summary| summary.digest).collect();
    let mut hash = Sha256::default();
    write!(
        hash,
        "{}/{}/{inputs:?}/{summaries:?}/",
        super::source::SEMANTICS,
        env!("CARGO_PKG_VERSION"),
    )
    .expect("writing to a digest is infallible");
    mir.write_dump(hir, symbols, &mut hash)
        .expect("writing to a digest is infallible");
    hash.finish()
}

fn qualified(hir: &hir::Program, definition: hir::DefId, symbols: &Interner) -> String {
    let declaration = &hir.definitions[definition];
    hir.modules[declaration.module]
        .path
        .iter()
        .copied()
        .chain([declaration.name])
        .map(|name| symbols.get(name))
        .collect::<Vec<_>>()
        .join("::")
}
fn site_key(owner: &str, kind: &str, ordinal: usize) -> Digest {
    sha256(format!("cavo.audit.1/{owner}/{kind}/{ordinal}").as_bytes())
}
fn entry_json(entry: &AuditEntry, sources: &SourceMap) -> String {
    let dependencies = super::json::trust_list(&entry.dependencies, sources);
    let source = entry_location(entry, sources);
    format!(
        "{{\"key\":{},\"kind\":{},\"owner\":{},\"target\":{},\"local\":{},\"reason\":{},\"source\":{},\"dependencies\":[{}]}}",
        quote(&entry.key.to_string()),
        quote(entry.kind.name()),
        quote(&entry.owner),
        entry
            .target
            .as_ref()
            .map(|target| quote(target))
            .unwrap_or_else(|| "null".into()),
        entry.local,
        quote(&entry.reason),
        source,
        dependencies
    )
}

fn entry_location(entry: &AuditEntry, sources: &SourceMap) -> String {
    if entry.kind == AuditKind::ImportedPremise
        && let Some(Trust::Module { source, start, .. }) = entry.dependencies.iter().next()
    {
        return format!("{{\"file\":{},\"byte\":{start}}}", quote(source));
    }
    let source = sources.file(entry.span.file);
    let (line, column) = source.location(entry.span.start);
    format!(
        "{{\"file\":{},\"line\":{line},\"column\":{column}}}",
        quote(&source.path.to_string_lossy())
    )
}
