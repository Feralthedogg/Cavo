use super::*;
use crate::{
    external::json::{Json, parse_rpc, quote},
    source::{EditBuffer, FileId, SourceFile, Span},
};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    io::{BufRead, Read},
    sync::{
        Arc,
        mpsc::{self, Receiver, SyncSender},
    },
};
mod completion;
mod completion_kind;
mod diagnostics;
mod editing;
mod incremental;
mod members;
mod navigation;
mod projects;
mod rename;
mod signature;
mod symbols;
mod workspace;
mod workspace_symbols;
use incremental::{Background, Completed};
use projects::{Affected, Documents, FileChange, ProjectId, Projects};
use workspace::{SourceSnapshot, Workspace};
use workspace_symbols::FolderSymbols;

const MAX_MESSAGE: usize = 8 * 1024 * 1024;
const MAX_HEADER: usize = 8192;
const MAX_DOCUMENTS: usize = 128;
const MAX_OPEN_BYTES: usize = 16 * 1024 * 1024;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Session {
    #[default]
    Initial,
    Ready,
    Shutdown,
}

#[derive(Default)]
struct Server {
    session: Session,
    // Background checks hold a stable view of this map across editor changes.
    documents: Arc<Documents>,
    projects: Projects,
    folders: FolderSymbols,
    diagnostics: diagnostics::Publisher,
}

enum Event {
    Input(io::Result<Option<Vec<u8>>>),
    Checked(ProjectId, Box<Completed>),
}

#[derive(Clone)]
struct Document {
    // Sharing an unchanged document keeps its original string allocation.
    source: Arc<String>,
    version: i64,
}

pub(super) fn run(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if arguments == ["--help"] || arguments == ["-h"] {
        writeln!(output, "Usage: cavoite lsp --stdio")?;
        return Ok(0);
    }
    if arguments != ["--stdio"] {
        writeln!(error, "Usage: cavoite lsp --stdio")?;
        return Ok(2);
    }
    let (sender, events) = mpsc::sync_channel(2);
    let input = sender.clone();
    std::thread::Builder::new()
        .name("cavo-lsp-input".into())
        .spawn(move || read_input(input))?;
    event_loop(&mut Server::default(), &sender, &events, output)
}

fn read_input(events: SyncSender<Event>) {
    let mut input = io::stdin().lock();
    loop {
        let packet = read_frame(&mut input);
        let done = !matches!(packet, Ok(Some(_)));
        if events.send(Event::Input(packet)).is_err() || done {
            return;
        }
    }
}

fn event_loop(
    server: &mut Server,
    sender: &SyncSender<Event>,
    events: &Receiver<Event>,
    output: &mut dyn Write,
) -> io::Result<u8> {
    loop {
        let next = server.projects.next_check();
        let Some(event) = Background::receive(next.map(|(at, _)| at), events)? else {
            let (_, project) = next.expect("elapsed project deadline");
            server.projects.start(project, sender, &server.documents)?;
            continue;
        };
        let body = match event {
            Event::Input(body) => match body? {
                Some(body) => body,
                None => return Ok(0),
            },
            Event::Checked(project, completed) => {
                let affected = server.projects.finish(
                    project,
                    *completed,
                    server.session == Session::Ready,
                    &server.documents,
                );
                server.publish_diagnostics(affected, output)?;
                continue;
            }
        };
        let request = std::str::from_utf8(&body)
            .ok()
            .and_then(|text| parse_rpc(text, MAX_MESSAGE, 32_768).ok());
        let Some(request) = request else {
            rpc_error(output, "null", -32700, "Parse error")?;
            continue;
        };
        if let Some(status) = server.message(&request, output)? {
            return Ok(status);
        }
    }
}

impl Server {
    fn message(&mut self, request: &Json, output: &mut dyn Write) -> io::Result<Option<u8>> {
        let method = text(request, "method");
        let id = field(request, "id");
        if text(request, "jsonrpc") != Some("2.0") || method.is_none() {
            rpc_error(output, "null", -32600, "Invalid request")?;
            return Ok(None);
        }
        let method = method.expect("validated method");
        let params = field(request, "params");
        if let Some(id) = id {
            let id = match id {
                Json::Number(n) => n.to_string(),
                Json::OtherNumber(n) if n.parse::<i64>().is_ok() => n.to_owned(),
                Json::String(s) => quote(s),
                _ => {
                    rpc_error(output, "null", -32600, "Invalid request ID")?;
                    return Ok(None);
                }
            };
            self.request(method, &id, params, output)?;
        } else if method == "exit" {
            return Ok(Some(u8::from(self.session != Session::Shutdown)));
        } else if self.session == Session::Ready
            && let Some(params) = params
        {
            self.notification(method, params, output)?;
        }
        Ok(None)
    }

    fn request(
        &mut self,
        method: &str,
        id: &str,
        params: Option<&Json>,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        let mut affected = Affected::new();
        let result = match (self.session, method) {
            (Session::Initial, "initialize") => {
                self.session = Session::Ready;
                if let Some(params) = params {
                    let folders = field(params, "workspaceFolders");
                    if matches!(folders, Some(Json::Array(_))) {
                        for uri in folder_uris(folders) {
                            self.folders.add(uri);
                        }
                    } else if let Some(uri) = text(params, "rootUri") {
                        self.folders.add(uri);
                    }
                }
                Ok(capabilities())
            }
            (Session::Initial, _) => Err((-32002, "Server not initialized")),
            (Session::Ready, "shutdown") => {
                self.session = Session::Shutdown;
                Ok("null".into())
            }
            (Session::Shutdown, _) | (_, "initialize") => Err((-32600, "Invalid request")),
            (Session::Ready, method) => {
                affected = self.projects.refresh_dirty(&self.documents);
                self.ready_request(method, params, &mut affected)
            }
        };
        self.publish_diagnostics(affected, output)?;
        match result {
            Ok(result) => write_frame(
                output,
                &format!(r#"{{"jsonrpc":"2.0","id":{id},"result":{result}}}"#),
            ),
            Err((code, message)) => rpc_error(output, id, code, message),
        }
    }

    fn ready_request(
        &mut self,
        method: &str,
        params: Option<&Json>,
        affected: &mut Affected,
    ) -> Result<String, (i32, &'static str)> {
        let reply = match method {
            "textDocument/definition"
            | "textDocument/hover"
            | "textDocument/completion"
            | "textDocument/prepareRename"
            | "textDocument/signatureHelp"
            | "textDocument/implementation"
            | "textDocument/references" => {
                let params = params.ok_or((-32602, "Missing document parameters"))?;
                let (uri, position) =
                    position_params(params).ok_or((-32602, "Invalid document position"))?;
                self.point_query(uri, position, method, params, affected)
            }
            "textDocument/rename" => params
                .and_then(|params| self.rename(params, affected))
                .ok_or((-32602, "No safe rename for that name and symbol"))?,
            "workspace/symbol" => self.folders.search(
                &self.projects,
                &self.documents,
                params.and_then(|p| text(p, "query")).unwrap_or(""),
            ),
            "cavo/standardSource" => params
                .and_then(|p| text(p, "uri"))
                .and_then(workspace::standard_source)
                .map_or_else(|| "null".into(), quote),
            "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full"
            | "textDocument/formatting" => {
                let uri = params
                    .and_then(query_uri)
                    .ok_or((-32602, "Invalid document URI"))?;
                self.document_query(uri, method, affected)
            }
            "textDocument/inlayHint" | "textDocument/codeAction" => {
                let params = params.ok_or((-32602, "Missing document parameters"))?;
                let (uri, start, end) =
                    range_params(params).ok_or((-32602, "Invalid document range"))?;
                self.range_query(uri, (start, end), method, params, affected)
            }
            _ => return Err((-32601, "Method not found")),
        };
        Ok(reply)
    }

    /// Find the current source and indicate whether its workspace was reloaded.
    fn open_workspace(&mut self, uri: &str, affected: &mut Affected) -> Option<(FileId, bool)> {
        if self.projects.select(uri) {
            let workspace = self.projects.workspace()?;
            let file = workspace.file(uri)?;
            if !self.unopened_source_changed(uri, workspace.source(file)) {
                return Some((file, false));
            }
            affected.extend(self.projects.refresh(uri, false, &self.documents));
            if self.projects.select(uri) {
                return Some((self.projects.workspace()?.file(uri)?, true));
            }
        }
        self.set_workspace(Workspace::load_live(uri, &self.documents), affected);
        Some((self.projects.workspace()?.file(uri)?, true))
    }

    fn offsets(
        &mut self,
        uri: &str,
        at: Position,
        end: Position,
        affected: &mut Affected,
    ) -> Option<Span> {
        let (file, _) = self.open_workspace(uri, affected)?;
        let workspace = self.projects.workspace()?;
        let start = workspace.offset(file, at.0, at.1)?;
        let end = workspace.offset(file, end.0, end.1)?;
        (start <= end).then_some(Span::new(file, start, end))
    }

    fn point_query(
        &mut self,
        uri: &str,
        at: Position,
        method: &str,
        params: &Json,
        affected: &mut Affected,
    ) -> String {
        if method == "textDocument/definition" {
            return self
                .definition(uri, at, affected)
                .unwrap_or_else(|| "null".into());
        }
        if method == "textDocument/prepareRename" {
            return self
                .snapshot_cursor(uri, at, affected)
                .and_then(|(_, span)| self.projects.workspace()?.prepare_rename(span))
                .unwrap_or_else(|| "null".into());
        }
        if method == "textDocument/references" {
            return self
                .references(uri, at, params, affected)
                .unwrap_or_else(|| "null".into());
        }
        let query = self.offsets(uri, at, at, affected).and_then(|span| {
            let workspace = self.projects.workspace()?;
            match method {
                "textDocument/completion" => Some(workspace.completion(span)),
                "textDocument/signatureHelp" => workspace.signature_help(span),
                "textDocument/implementation" => workspace.implementations(span),
                _ => workspace.hover(span),
            }
        });
        query.unwrap_or_else(|| "null".into())
    }

    fn definition(&mut self, uri: &str, at: Position, affected: &mut Affected) -> Option<String> {
        let (file, reloaded) = self.open_workspace(uri, affected)?;
        let workspace = self.projects.workspace()?;
        let offset = workspace.offset(file, at.0, at.1)?;
        let refresh = match workspace.definition(Span::new(file, offset, offset)) {
            Some(target)
                if target.uri.as_ref() != uri
                    && self.unopened_source_changed(&target.uri, target.source) =>
            {
                target.uri.into_owned()
            }
            Some(target) => return Some(target.reply()),
            // An unopened dependency may now define a previously unresolved name.
            None if !reloaded && workspace.package_key.is_some() => uri.to_owned(),
            None => return None,
        };
        affected.extend(self.projects.refresh(&refresh, false, &self.documents));
        let cursor = self.offsets(uri, at, at, affected)?;
        Some(self.projects.workspace()?.definition(cursor)?.reply())
    }

    fn unopened_source_changed(&self, uri: &str, source: Option<&SourceFile>) -> bool {
        !self.documents.contains_key(uri)
            && source.is_some_and(|source| !workspace::disk_matches(source))
    }

    fn references(
        &mut self,
        uri: &str,
        at: Position,
        params: &Json,
        affected: &mut Affected,
    ) -> Option<String> {
        let (_, cursor) = self.snapshot_cursor(uri, at, affected)?;
        let workspace = self.projects.workspace()?;
        let target = workspace.target_at(cursor).and_then(|(view, target)| {
            let (uri, _, declaration) = workspace.project(view, target.definition?)?;
            Some((uri.to_owned(), declaration))
        });
        let Some((uri, declaration)) = target else {
            return Some("[]".into());
        };
        affected.extend(
            self.projects
                .refresh_reference_projects(&uri, &self.documents),
        );
        let include_declaration = matches!(
            field(params, "context").and_then(|c| field(c, "includeDeclaration")),
            Some(Json::Bool(true))
        );
        Some(
            navigation::references(&self.projects, &uri, declaration, include_declaration)
                .unwrap_or_else(|| "[]".into()),
        )
    }

    fn rename(&mut self, params: &Json, affected: &mut Affected) -> Option<String> {
        let (uri, at) = position_params(params)?;
        let name = text(params, "newName")?;
        let (snapshot, span) = self.snapshot_cursor(uri, at, affected)?;
        rename::rename(&self.projects, snapshot, span, name, &self.documents)
    }

    fn snapshot_cursor(
        &mut self,
        uri: &str,
        at: Position,
        affected: &mut Affected,
    ) -> Option<(SourceSnapshot, Span)> {
        self.projects.select(uri);
        let anchor = self
            .projects
            .workspace()
            .map_or(uri, |workspace| workspace.anchor.as_str());
        let snapshot = SourceSnapshot::read(anchor, &self.documents);
        if !self
            .projects
            .workspace()
            .is_some_and(|workspace| snapshot.matches(workspace, &self.documents))
        {
            self.set_workspace(snapshot.check(&self.documents), affected);
        }
        let workspace = self.projects.workspace()?;
        let file = workspace.file(uri)?;
        let offset = workspace.offset(file, at.0, at.1)?;
        Some((snapshot, Span::new(file, offset, offset)))
    }

    fn document_query(&mut self, uri: &str, method: &str, affected: &mut Affected) -> String {
        if method == "textDocument/formatting" {
            return self
                .documents
                .get(uri)
                .and_then(format_document)
                .unwrap_or_else(|| "[]".into());
        }
        let Some((file, _)) = self.open_workspace(uri, affected) else {
            return "null".into();
        };
        let workspace = self.projects.workspace().expect("loaded workspace");
        if method == "textDocument/documentSymbol" {
            workspace.document_symbols(file)
        } else {
            workspace.semantic_tokens(file)
        }
    }

    fn range_query(
        &mut self,
        uri: &str,
        (start, end): (Position, Position),
        method: &str,
        params: &Json,
        affected: &mut Affected,
    ) -> String {
        let Some(span) = self.offsets(uri, start, end, affected) else {
            return "[]".into();
        };
        let workspace = self.projects.workspace().expect("loaded workspace");
        if method == "textDocument/inlayHint" {
            workspace.inlay_hints(span)
        } else {
            workspace.code_actions(span, uri, params, &self.documents)
        }
    }

    fn notification(
        &mut self,
        method: &str,
        params: &Json,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        if method == "workspace/didChangeWatchedFiles" {
            self.watched_files_changed(params);
            return Ok(());
        }
        if method == "workspace/didChangeWorkspaceFolders" {
            if let Some(event) = field(params, "event") {
                for uri in folder_uris(field(event, "removed")) {
                    self.folders.remove(uri);
                }
                for uri in folder_uris(field(event, "added")) {
                    self.folders.add(uri);
                }
            }
            return Ok(());
        }
        let Some(document) = field(params, "textDocument") else {
            return Ok(());
        };
        let Some(uri) = text(document, "uri").filter(|uri| !uri.is_empty() && uri.len() <= 4096)
        else {
            return Ok(());
        };
        if method == "textDocument/didClose" {
            if self.documents.contains_key(uri) {
                Arc::make_mut(&mut self.documents).remove(uri);
                self.folders.buffer_changed(uri);
                let mut affected = self.projects.close(uri, &self.documents);
                self.diagnostics.close(uri, &self.projects, output)?;
                affected.remove(uri);
                self.publish_diagnostics(affected, output)?;
            }
            return Ok(());
        }
        if method == "textDocument/didSave" {
            return self.refresh(uri, false, output);
        }
        self.apply_document(method, params, document, uri, output)
    }

    fn watched_files_changed(&mut self, params: &Json) {
        let Some(Json::Array(changes)) = field(params, "changes") else {
            return;
        };
        let changes: Vec<_> = changes
            .iter()
            .map(|change| {
                FileChange::new(
                    text(change, "uri"),
                    field(change, "type").and_then(integer) == Some(2),
                )
            })
            .collect();
        self.projects.watched_files_changed(&changes);
        self.folders.files_changed(&changes);
    }

    fn apply_document(
        &mut self,
        method: &str,
        params: &Json,
        document: &Json,
        uri: &str,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        let Some(version) = field(document, "version").and_then(integer) else {
            return Ok(());
        };
        let source = match method {
            "textDocument/didOpen" if !self.documents.contains_key(uri) => {
                if self.documents.len() == MAX_DOCUMENTS {
                    return write_frame(
                        output,
                        r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":1,"message":"cavoite has reached its open document limit"}}"#,
                    );
                }
                text(document, "text").map(str::to_owned)
            }
            "textDocument/didChange"
                if self
                    .documents
                    .get(uri)
                    .is_some_and(|old| version > old.version) =>
            {
                let previous = self.documents[uri].source.as_str();
                changed_source(params, previous, || {
                    self.projects.analyses(uri).find_map(|(workspace, file)| {
                        workspace
                            .source(file)
                            .filter(|source| source.text() == previous)
                    })
                })
            }
            _ => return Ok(()),
        };
        let Some(source) = source else {
            return Ok(());
        };
        self.update_document(uri, source, version, output)
    }

    fn update_document(
        &mut self,
        uri: &str,
        source: String,
        version: i64,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        let others: usize = self
            .documents
            .iter()
            .filter(|(open, _)| open.as_str() != uri)
            .map(|(_, doc)| doc.source.len())
            .sum();
        if others + source.len() > MAX_OPEN_BYTES {
            return write_frame(
                output,
                r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":1,"message":"cavoite has reached its open document byte limit"}}"#,
            );
        }
        let opened = !self.documents.contains_key(uri);
        Arc::make_mut(&mut self.documents).insert(
            uri.into(),
            Document {
                source: Arc::new(source),
                version,
            },
        );
        self.folders.buffer_changed(uri);
        if opened {
            let affected = self.projects.open(uri, &self.documents);
            self.publish_diagnostics(affected, output)
        } else {
            self.refresh(uri, true, output)
        }
    }

    fn refresh(&mut self, uri: &str, edited: bool, output: &mut dyn Write) -> io::Result<()> {
        let affected = self.projects.refresh(uri, edited, &self.documents);
        self.publish_diagnostics(affected, output)
    }

    fn set_workspace(&mut self, workspace: Option<Box<Workspace>>, affected: &mut Affected) {
        affected.extend(self.projects.replace_selected(workspace, &self.documents));
    }

    fn publish_diagnostics(
        &mut self,
        affected: Affected,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        self.diagnostics
            .update(affected, &self.projects, &self.documents, output)
    }
}

fn capabilities() -> String {
    let mut result = String::from(concat!(
        r#"{"capabilities":{"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2,"save":true},"#,
        r#""definitionProvider":true,"hoverProvider":true,"completionProvider":{"triggerCharacters":[":","."]},"#,
        r#""referencesProvider":true,"renameProvider":{"prepareProvider":true},"#,
        r#""signatureHelpProvider":{"triggerCharacters":["(",","]},"#,
        r#""implementationProvider":true,"documentSymbolProvider":true,"workspaceSymbolProvider":true,"documentFormattingProvider":true,"#,
        r#""workspace":{"workspaceFolders":{"supported":true,"changeNotifications":true}},"#,
        r#""inlayHintProvider":true,"codeActionProvider":{"codeActionKinds":["quickfix"]},"semanticTokensProvider":{"full":true,"legend":"#,
    ));
    result.push_str(symbols::LEGEND);
    result.push_str(r#"}},"serverInfo":{"name":"cavoite"}}"#);
    result
}

fn folder_uris(folders: Option<&Json>) -> impl Iterator<Item = &str> {
    let folders = match folders {
        Some(Json::Array(folders)) => folders.as_slice(),
        _ => &[],
    };
    folders.iter().filter_map(|folder| text(folder, "uri"))
}

fn format_document(document: &Document) -> Option<String> {
    let edits = super::format::formatting_edits(&document.source)?;
    let mut result = String::from("[");
    for (index, edit) in edits.into_iter().enumerate() {
        if index > 0 {
            result.push(',');
        }
        let line = edit.line;
        // The prefix contains ASCII spaces or tabs, so its byte length is also its UTF-16 length.
        let before = edit.before;
        write!(
            result,
            r#"{{"range":{{"start":{{"line":{line},"character":0}},"end":{{"line":{line},"character":{before}}}}},"newText":""#,
        )
        .expect("writing to String");
        result.extend(std::iter::repeat_n(' ', edit.spaces));
        result.push_str(r#""}"#);
    }
    result.push(']');
    Some(result)
}

type Position = (usize, usize);

fn query_uri(params: &Json) -> Option<&str> {
    text(field(params, "textDocument")?, "uri").filter(|uri| uri.len() <= 4096)
}

fn position(at: &Json) -> Option<Position> {
    let line = integer(field(at, "line")?)?.try_into().ok()?;
    let character = integer(field(at, "character")?)?.try_into().ok()?;
    Some((line, character))
}

fn position_params(params: &Json) -> Option<(&str, Position)> {
    Some((query_uri(params)?, position(field(params, "position")?)?))
}

fn range_params(params: &Json) -> Option<(&str, Position, Position)> {
    let range = field(params, "range")?;
    Some((
        query_uri(params)?,
        position(field(range, "start")?)?,
        position(field(range, "end")?)?,
    ))
}

fn field<'a>(value: &'a Json, key: &str) -> Option<&'a Json> {
    match value {
        Json::Object(object) => object.get(key),
        _ => None,
    }
}

fn text<'a>(value: &'a Json, key: &str) -> Option<&'a str> {
    match field(value, key)? {
        Json::String(text) => Some(text),
        _ => None,
    }
}

fn integer(value: &Json) -> Option<i64> {
    match value {
        Json::Number(value) => (*value).try_into().ok(),
        Json::OtherNumber(value) => value.parse().ok(),
        _ => None,
    }
}

fn changed_source<'a>(
    params: &'a Json,
    previous: &'a str,
    indexed: impl FnOnce() -> Option<&'a SourceFile>,
) -> Option<String> {
    let Json::Array(changes) = field(params, "contentChanges")? else {
        return None;
    };
    let mut changes = changes.iter().peekable();
    let cached = field(changes.peek()?, "range").and_then(|_| indexed());
    let mut source = cached.map_or_else(|| EditBuffer::new(previous), EditBuffer::indexed);
    while let Some(change) = changes.next() {
        let replacement = text(change, "text")?;
        if let Some(range) = field(change, "range") {
            let start = position(field(range, "start")?)?;
            let end = position(field(range, "end")?)?;
            if changes.peek().is_none() {
                return source.replace_last(start, end, replacement, MAX_OPEN_BYTES);
            }
            source.replace(start, end, replacement, MAX_OPEN_BYTES)?;
        } else {
            source.reset(replacement);
        }
    }
    Some(source.into_text())
}

fn range(file: &SourceFile, span: Span) -> String {
    range_at(
        file.utf16_position(span.start),
        file.utf16_position(span.end),
    )
}

fn range_at(start: Position, end: Position) -> String {
    format!(
        r#"{{"start":{},"end":{}}}"#,
        position_json(start),
        position_json(end)
    )
}

fn lsp_position(file: &SourceFile, byte: u32) -> String {
    position_json(file.utf16_position(byte))
}

fn position_json((line, character): Position) -> String {
    format!(r#"{{"line":{line},"character":{character}}}"#)
}

fn rpc_error(output: &mut dyn Write, id: &str, code: i32, message: &str) -> io::Result<()> {
    let message = quote(message);
    write_frame(
        output,
        &format!(r#"{{"jsonrpc":"2.0","id":{id},"error":{{"code":{code},"message":{message}}}}}"#),
    )
}

fn read_frame(input: &mut dyn BufRead) -> io::Result<Option<Vec<u8>>> {
    let error = |message| io::Error::new(io::ErrorKind::InvalidData, message);
    let mut remaining = MAX_HEADER;
    let mut length = None;
    let mut header = Vec::new();
    loop {
        header.clear();
        let count = input
            .take((remaining + 1) as u64)
            .read_until(b'\n', &mut header)?;
        if count == 0 && remaining == MAX_HEADER {
            return Ok(None);
        }
        remaining = remaining
            .checked_sub(count)
            .ok_or_else(|| error("LSP header is too large"))?;
        if header == b"\r\n" {
            break;
        }
        let line = std::str::from_utf8(&header)
            .ok()
            .and_then(|line| line.strip_suffix("\r\n"))
            .ok_or_else(|| error("invalid LSP header line"))?;
        let (name, value) = line
            .split_once(':')
            .ok_or_else(|| error("malformed LSP header"))?;
        if name.eq_ignore_ascii_case("content-length") {
            let value = value
                .trim()
                .parse::<usize>()
                .ok()
                .filter(|&size| size <= MAX_MESSAGE)
                .ok_or_else(|| error("invalid LSP content length"))?;
            if length.replace(value).is_some() {
                return Err(error("duplicate LSP content length"));
            }
        }
    }
    let mut body = vec![0; length.ok_or_else(|| error("missing LSP content length"))?];
    input.read_exact(&mut body)?;
    Ok(Some(body))
}

fn write_frame(output: &mut dyn Write, body: &str) -> io::Result<()> {
    write!(output, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    output.flush()
}
