use super::*;
use crate::{diagnostic::Diagnostic, symbol::Interner};
use std::collections::BTreeMap;

impl Report {
    pub(in crate::mir) fn refine_diagnostics(
        &mut self,
        mir: &Program,
        hir: &hir::Program,
        context: &crate::mono::Context<'_>,
        references: Option<&super::super::references::ProgramReferences>,
    ) {
        self.specialized = specialization::check(mir, hir, context, self, references);
    }

    /// Diagnose a resource limit against the HIR that produced this report.
    pub fn limit_diagnostic(&self, hir: &hir::Program, symbols: &Interner) -> Option<Diagnostic> {
        for function in &self.functions {
            if function
                .gaps
                .iter()
                .any(|gap| gap.kind == GapKind::ResourceLimit)
            {
                let definition = &hir.definitions[function.definition];
                return Some(Diagnostic::error(
                    "E-FRONTEND-LIMIT",
                    format!(
                        "borrow summary for `{}` exceeded the memory-analysis resource budget",
                        symbols.get(definition.name)
                    ),
                    definition.span,
                ));
            }
        }
        None
    }

    pub(crate) fn diagnostics(
        &self,
        mir: &Program,
        symbols: &Interner,
        sources: &crate::source::SourceMap,
    ) -> Vec<Diagnostic> {
        let mut output = self.diagnostics_for(mir, symbols, sources, |function| {
            !self.has_specialized_diagnostics(function.definition)
        });
        if !self.specialized.errors.is_empty() {
            let mut seen: HashSet<_> = output.iter().collect();
            let additions: Vec<_> = self
                .specialized
                .errors
                .iter()
                .filter(|&error| seen.insert(error))
                .cloned()
                .collect();
            output.extend(additions);
        }
        output.sort_by_key(|diagnostic| {
            (
                diagnostic.primary.file,
                diagnostic.primary.start,
                diagnostic.code,
            )
        });
        output
    }

    pub(super) fn diagnostics_for(
        &self,
        mir: &Program,
        symbols: &Interner,
        sources: &crate::source::SourceMap,
        include: impl Fn(&FunctionReport) -> bool,
    ) -> Vec<Diagnostic> {
        let mut selected = self
            .functions
            .iter()
            .filter(|function| !function.findings.is_empty() && include(function))
            .peekable();
        if selected.peek().is_none() {
            return Vec::new();
        }
        let mut output = Vec::new();
        let bodies: BTreeMap<_, _> = mir
            .functions
            .iter()
            .map(|body| (body.definition, body))
            .collect();
        for function in selected {
            let Some(body) = bodies.get(&function.definition) else {
                continue;
            };
            function_diagnostics(function, body, symbols, sources, &mut output);
        }
        output
    }
}

fn returning(body: &Body, finding: &Finding) -> bool {
    let block = &body.blocks[finding.block];
    if let Some(index) = finding.statement {
        matches!(&block.statements[index as usize].kind, StatementKind::Assign { destination, .. } if destination.local == body.return_local)
    } else {
        matches!(block.terminator, Terminator::Return)
    }
}

fn function_diagnostics(
    function: &FunctionReport,
    body: &Body,
    symbols: &Interner,
    sources: &crate::source::SourceMap,
    output: &mut Vec<Diagnostic>,
) {
    let escapes = escaping_returns(function, body);
    for (&owner, finding) in &escapes {
        output.push(escape_diagnostic(body, owner, finding, symbols, sources));
    }
    let expirations = storage_expirations(function, body, &escapes);
    for (&owner, finding) in &expirations {
        output.push(if body.local(owner).kind == LocalKind::Temporary {
            temporary_diagnostic(finding, function, sources)
        } else {
            local_diagnostic(body, finding, function, symbols, sources)
        });
    }
    let region_returns = preferred_region_returns(function, body);
    let mut emitted = HashSet::new();
    for finding in &function.findings {
        // The end and the later invalid read remain separate analysis facts.
        // Merge their presentation only for the same concrete expired owner.
        if finding.kind == FindingKind::DanglingReference
            && finding
                .owner
                .is_some_and(|owner| expirations.contains_key(&owner))
        {
            continue;
        }
        if finding.kind == FindingKind::LocalEscape
            && returning(body, finding)
            && finding.owner.is_some()
        {
            continue;
        }
        if redundant_storage_end(body, finding, &escapes) {
            continue;
        }
        if let Some(preferred) = region_returns.get(&(finding.kind, finding.loan))
            && returning(body, finding)
            && (preferred.block != finding.block || preferred.statement != finding.statement)
        {
            continue;
        }
        let code = finding_code(finding.kind);
        if !emitted.insert((finding.span, code, finding.loan)) {
            continue;
        }
        let diagnostic = Diagnostic::error(code, finding_title(finding.kind), finding.span)
            .primary_label(finding_label(finding.kind));
        let mut diagnostic = borrow_labels(diagnostic, finding, function, sources);
        diagnostic.helps.push(finding_help(finding.kind).into());
        output.push(diagnostic);
    }
}

fn borrow_labels(
    mut diagnostic: Diagnostic,
    finding: &Finding,
    function: &FunctionReport,
    sources: &crate::source::SourceMap,
) -> Diagnostic {
    if let Some(loan) = finding
        .loan
        .and_then(|id| function.loans.get(id.0 as usize))
    {
        if finding.kind == FindingKind::LoopConflict {
            diagnostic = diagnostic.note("this source location runs again while a borrow from its previous execution may still be retained");
        } else {
            diagnostic = diagnostic.label(loan.span, "related reference or borrow starts here");
        }
    }
    later_borrow_labels(diagnostic, finding, sources)
}

fn later_borrow_labels(
    mut diagnostic: Diagnostic,
    finding: &Finding,
    sources: &crate::source::SourceMap,
) -> Diagnostic {
    if let Some(span) = finding.later_use {
        diagnostic = diagnostic.label(span, "borrow may be used later here");
    }
    if let Some(drop) = finding.drop_use
        && let Some(span) = scope_end(drop.scope, sources)
    {
        let label = match drop.kind {
            DropKind::Capture => "capture is dropped here and may access this borrow",
            DropKind::Value => "value is dropped here and may access this borrow",
        };
        diagnostic = diagnostic.label(span, label);
    }
    diagnostic
}

fn storage_expirations<'a>(
    function: &'a FunctionReport,
    body: &Body,
    escapes: &BTreeMap<LocalId, &Finding>,
) -> BTreeMap<LocalId, &'a Finding> {
    let mut result = BTreeMap::new();
    for finding in &function.findings {
        if finding.kind != FindingKind::DanglingReference {
            continue;
        }
        let point = Point {
            block: finding.block,
            statement: finding.statement,
            span: finding.span,
        };
        let Some(owner) = ending_storage(body, point) else {
            continue;
        };
        if finding.owner != Some(owner) || escapes.contains_key(&owner) {
            continue;
        }
        let previous = result.entry(owner).or_insert(finding);
        if previous.loan.is_none() && finding.loan.is_some() {
            *previous = finding;
        }
    }
    result
}

fn temporary_diagnostic(
    finding: &Finding,
    function: &FunctionReport,
    sources: &crate::source::SourceMap,
) -> Diagnostic {
    let primary = finding
        .loan
        .and_then(|loan| function.loans.get(loan.0 as usize))
        .map_or(finding.span, |loan| loan.span);
    let diagnostic = Diagnostic::error("E-BORROW-LIFETIME", "borrowed temporary does not live long enough", primary)
        .primary_label("this borrow refers to a temporary value")
        .note("temporary storage is released at the end of the enclosing expression; borrowing it does not extend its lifetime")
        .help("store the value in a local variable, then borrow that variable");
    later_borrow_labels(diagnostic, finding, sources)
}

fn local_diagnostic(
    body: &Body,
    finding: &Finding,
    function: &FunctionReport,
    symbols: &Interner,
    sources: &crate::source::SourceMap,
) -> Diagnostic {
    let local = body.local(finding.owner.expect("storage expiration owner"));
    let name = local_name(local, symbols, sources).unwrap_or_else(|| "this local value".into());
    let primary = finding
        .loan
        .and_then(|loan| function.loans.get(loan.0 as usize))
        .map_or(finding.span, |loan| loan.span);
    let mut diagnostic = Diagnostic::error(
        "E-BORROW-LIFETIME",
        format!("{name} does not live long enough"),
        primary,
    )
    .primary_label(format!("this borrow may outlive {name}"))
    .help(
        "declare the owner outside this block, or finish using the reference before the block ends",
    );
    if let Some(end) = scope_end(body.scopes[local.scope.0 as usize].span, sources) {
        diagnostic = diagnostic.label(end, format!("{name} is released here"));
    }
    later_borrow_labels(diagnostic, finding, sources)
}

fn local_name(
    local: &Local,
    symbols: &Interner,
    sources: &crate::source::SourceMap,
) -> Option<String> {
    let name = symbols.get(local.name?);
    let written = sources
        .files()
        .get(local.span.file.0 as usize)?
        .text()
        .get(local.span.start as usize..local.span.end as usize)?;
    (written == name).then(|| format!("`{name}`"))
}

fn scope_end(scope: Span, sources: &crate::source::SourceMap) -> Option<Span> {
    let text = sources.file(scope.file).slice(scope).trim_end();
    let before_brace = text.strip_suffix('}')?;
    let start = scope.start + before_brace.len() as u32;
    Some(Span::new(scope.file, start, start + 1))
}

fn escaping_returns<'a>(
    function: &'a FunctionReport,
    body: &Body,
) -> BTreeMap<LocalId, &'a Finding> {
    let mut escapes = BTreeMap::<LocalId, &Finding>::new();
    for finding in &function.findings {
        if finding.kind == FindingKind::LocalEscape
            && returning(body, finding)
            && let Some(owner) = finding.owner
        {
            let retained = escapes.entry(owner).or_insert(finding);
            if retained.statement.is_none() && finding.statement.is_some() {
                *retained = finding;
            }
        }
    }
    escapes
}

fn preferred_region_returns<'a>(
    function: &'a FunctionReport,
    body: &Body,
) -> std::collections::HashMap<(FindingKind, Option<LoanId>), &'a Finding> {
    let mut result = std::collections::HashMap::<_, &Finding>::new();
    for finding in &function.findings {
        if !matches!(
            finding.kind,
            FindingKind::RegionMismatch | FindingKind::UnknownRegion
        ) || !returning(body, finding)
        {
            continue;
        }
        let preferred = result
            .entry((finding.kind, finding.loan))
            .or_insert(finding);
        if preferred.statement.is_none() && finding.statement.is_some() {
            *preferred = finding;
        }
    }
    result
}

fn escape_diagnostic(
    body: &Body,
    owner: LocalId,
    finding: &Finding,
    symbols: &Interner,
    sources: &crate::source::SourceMap,
) -> Diagnostic {
    let local = &body.locals[owner];
    let name = local_name(local, symbols, sources).unwrap_or_else(|| "this temporary".into());
    Diagnostic::error(
        "E-BORROW-RETURN",
        "returned reference would outlive its local owner",
        finding.span,
    )
    .primary_label(format!("returns a reference to {name}"))
    .label(local.span, format!("{name} is local to this function"))
    .help("return an input reference or an owned value whose storage outlives the call")
}

fn redundant_storage_end(
    body: &Body,
    finding: &Finding,
    escapes: &BTreeMap<LocalId, &Finding>,
) -> bool {
    let Some(index) = finding.statement else {
        return false;
    };
    matches!(&body.blocks[finding.block].statements[index as usize].kind, StatementKind::StorageDead(local) if escapes.contains_key(local))
        && matches!(
            finding.kind,
            FindingKind::Conflict | FindingKind::DanglingReference
        )
}

fn finding_code(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::Conflict | FindingKind::LoopConflict => "E-BORROW-CONFLICT",
        FindingKind::SharedWrite => "E-BORROW-MUTABILITY",
        FindingKind::LocalEscape | FindingKind::DanglingReference => "E-BORROW-LIFETIME",
        FindingKind::RegionMismatch | FindingKind::UnknownRegion => "E-REGION-RETURN",
        FindingKind::CallRegionBound => "E-REGION-BOUND",
        FindingKind::UntrackedOwner => "E-BORROW-ORIGIN",
        FindingKind::TaskEscape => "E-TASK-ESCAPE",
    }
}
fn finding_title(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::Conflict => "this access conflicts with an active borrow",
        FindingKind::LoopConflict => "a borrow from a previous loop iteration may still be active",
        FindingKind::LocalEscape | FindingKind::DanglingReference => {
            "this reference would outlive its owner"
        }
        FindingKind::RegionMismatch | FindingKind::UnknownRegion => {
            "the reference does not satisfy the required lifetime"
        }
        FindingKind::UntrackedOwner => "the reference has no established owner lifetime",
        FindingKind::CallRegionBound => {
            "these arguments do not satisfy the callable's lifetime precondition"
        }
        FindingKind::SharedWrite => "this write requires a mutable reference",
        FindingKind::TaskEscape => "a scoped task would outlive its owning scope",
    }
}
fn finding_label(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::Conflict => "this place overlaps a borrow that is still active",
        FindingKind::LoopConflict => "this new borrow may overlap the previous iteration's borrow",
        FindingKind::LocalEscape | FindingKind::DanglingReference => {
            "the owner does not remain alive for this reference"
        }
        FindingKind::RegionMismatch | FindingKind::UnknownRegion => {
            "this reference cannot satisfy the declared return or storage lifetime"
        }
        FindingKind::UntrackedOwner => {
            "a raw address alone does not establish a reference lifetime"
        }
        FindingKind::CallRegionBound => {
            "this argument's storage does not satisfy the required outlives relation"
        }
        FindingKind::SharedWrite => "this access has no exclusive write permission",
        FindingKind::TaskEscape => {
            "the owning scope must retain this task and its captured storage"
        }
    }
}
fn finding_help(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::Conflict => "finish using the reference before accessing this place again",
        FindingKind::LoopConflict => {
            "end the earlier borrow before the next iteration; for scoped tasks, join the child or release the failed-admission capture"
        }
        FindingKind::LocalEscape | FindingKind::DanglingReference => {
            "keep the owner alive for every use, or return an owned value"
        }
        FindingKind::RegionMismatch | FindingKind::UnknownRegion => {
            "tie the result to an input lifetime that covers every possible returned reference"
        }
        FindingKind::UntrackedOwner => {
            "derive the reference from a tracked owner with a matching lifetime contract"
        }
        FindingKind::CallRegionBound => {
            "pass references whose owners satisfy the declared lifetime bounds; an annotation cannot extend local storage"
        }
        FindingKind::SharedWrite => "obtain an exclusive mutable reference before writing",
        FindingKind::TaskEscape => {
            "complete the scope lifetime barrier before releasing captured storage"
        }
    }
}
