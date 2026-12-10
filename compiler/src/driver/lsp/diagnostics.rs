use super::{
    projects::{Affected, Documents, Projects},
    quote,
    workspace::{Workspace, disk_matches},
    write_frame,
};
use crate::{
    diagnostic::{Diagnostic, Label},
    source::{FileId, SourceFile},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    fmt::Write as _,
    io::{self, Write},
};

#[derive(Default)]
pub(super) struct Publisher {
    published: BTreeMap<String, Published>,
    pending: BTreeSet<String>,
}

enum Published {
    Open { nonempty_version: Option<i64> },
    Closed(String),
}

impl Publisher {
    pub fn update(
        &mut self,
        affected: Affected,
        projects: &Projects,
        documents: &Documents,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        for uri in affected {
            let Some(document) = documents.get(&uri) else {
                self.pending.insert(uri);
                continue;
            };
            self.pending.remove(&uri);
            self.publish_open(uri, document.version, projects, output)?;
        }
        if self.pending.is_empty() {
            return Ok(());
        }
        let workspaces: Vec<_> = projects.open_workspaces().collect();
        for uri in std::mem::take(&mut self.pending) {
            self.publish_closed(uri, projects, workspaces.iter().copied(), output)?;
        }
        Ok(())
    }

    fn publish_open(
        &mut self,
        uri: String,
        version: i64,
        projects: &Projects,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        if projects.waiting_for(&uri) {
            return Ok(());
        }
        // A preview can omit MIR findings for an untouched buffer. Keep its
        // last report until the pending check can replace it.
        let same_version = matches!(
            self.published.get(&uri),
            Some(Published::Open { nonempty_version: Some(previous) }) if *previous == version
        );
        if same_version && projects.waiting_for_idle(&uri) {
            return Ok(());
        }
        let diagnostics = collect(projects.analyses(&uri));
        publish(output, &uri, Some(version), &diagnostics)?;
        self.published.insert(
            uri,
            Published::Open {
                nonempty_version: (!diagnostics.is_empty()).then_some(version),
            },
        );
        Ok(())
    }

    pub fn close(
        &mut self,
        uri: &str,
        projects: &Projects,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        self.pending.remove(uri);
        self.published.insert(
            uri.to_owned(),
            Published::Open {
                nonempty_version: None,
            },
        );
        self.publish_closed(uri.to_owned(), projects, projects.open_workspaces(), output)
    }

    fn publish_closed<'a>(
        &mut self,
        uri: String,
        projects: &Projects,
        workspaces: impl Iterator<Item = &'a Workspace>,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        // Keep the previous complete report during a partial edit check. A close
        // still replaces the open buffer's diagnostics with its disk view.
        let previous = self.published.get(&uri);
        if projects.waiting_for(&uri)
            || (!matches!(previous, Some(Published::Open { .. }))
                && projects.waiting_for_idle(&uri))
        {
            self.pending.insert(uri);
            return Ok(());
        }
        let diagnostics = closed_reports(&uri, workspaces);
        match previous {
            None if diagnostics.is_empty() => return Ok(()),
            Some(Published::Closed(previous)) if *previous == diagnostics => return Ok(()),
            _ => {}
        }
        publish(output, &uri, None, &diagnostics)?;
        if diagnostics.is_empty() {
            self.published.remove(&uri);
        } else {
            self.published.insert(uri, Published::Closed(diagnostics));
        }
        Ok(())
    }
}

fn closed_reports<'a>(uri: &str, workspaces: impl Iterator<Item = &'a Workspace>) -> String {
    let mut verified: Option<&SourceFile> = None;
    let analyses = workspaces.filter_map(|workspace| {
        let file = workspace.file(uri)?;
        let source = workspace.source(file)?;
        let current = verified.map_or_else(
            || disk_matches(source),
            |current| current.path == source.path && current.text() == source.text(),
        );
        if !current {
            return None;
        }
        verified = Some(source);
        Some((workspace, file))
    });
    collect(analyses)
}

fn collect<'a>(analyses: impl Iterator<Item = (&'a Workspace, FileId)>) -> String {
    let mut diagnostics = String::new();
    let mut analyses = analyses.peekable();
    let Some(first) = analyses.next() else {
        return diagnostics;
    };
    let mut seen = analyses.peek().is_some().then(HashSet::new);
    for (workspace, id) in std::iter::once(first).chain(analyses) {
        for diagnostic in diagnostic_entries(workspace, id) {
            if seen
                .as_mut()
                .is_some_and(|seen| !seen.insert(diagnostic.clone()))
            {
                continue;
            }
            if !diagnostics.is_empty() {
                diagnostics.push(',');
            }
            diagnostics.push_str(&diagnostic);
        }
    }
    diagnostics
}

fn diagnostic_entries(workspace: &Workspace, id: FileId) -> impl Iterator<Item = String> + '_ {
    let compilation = &workspace.compilation;
    [(&compilation.diagnostics, 1), (&compilation.warnings, 2)]
        .into_iter()
        .flat_map(move |(reports, severity)| {
            reports
                .iter()
                .filter(move |d| d.primary.file == id)
                .filter_map(move |d| render(workspace, d, severity))
        })
}

fn render(workspace: &Workspace, diagnostic: &Diagnostic, severity: u8) -> Option<String> {
    let (_, range) = workspace.location(diagnostic.primary)?;
    let code = quote(diagnostic.code);
    let message = quote(&diagnostic.message);
    let related = related_information(workspace, &diagnostic.labels);
    Some(format!(
        r#"{{"range":{range},"severity":{severity},"code":{code},"source":"cavoite","message":{message},"relatedInformation":[{related}]}}"#
    ))
}

fn related_information(workspace: &Workspace, labels: &[Label]) -> String {
    let mut related = String::new();
    for label in labels {
        let Some((uri, range)) = workspace.location(label.span) else {
            continue;
        };
        if !related.is_empty() {
            related.push(',');
        }
        let uri = quote(uri);
        let message = quote(&label.message);
        let _ = write!(
            related,
            r#"{{"location":{{"uri":{uri},"range":{range}}},"message":{message}}}"#
        );
    }
    related
}

fn publish(
    output: &mut dyn Write,
    uri: &str,
    version: Option<i64>,
    diagnostics: &str,
) -> io::Result<()> {
    let uri = quote(uri);
    let version = version.map_or_else(String::new, |n| format!(r#","version":{n}"#));
    write_frame(
        output,
        &format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{{"uri":{uri}{version},"diagnostics":[{diagnostics}]}}}}"#
        ),
    )
}
