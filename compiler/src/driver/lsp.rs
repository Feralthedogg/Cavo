use super::*;
use crate::{
    external::json::{Json, parse_rpc, quote},
    source::{FileId, SourceFile, Span},
};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    io::{BufRead, Read},
    sync::mpsc::{self, Receiver, SyncSender},
};
mod completion;
mod editing;
mod incremental;
mod members;
mod navigation;
mod rename;
mod signature;
mod symbols;
mod workspace;
use incremental::{Background, Completed};
use workspace::Workspace;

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
    documents: BTreeMap<String, Document>,
    workspace: Option<Box<Workspace>>,
    folders: Vec<String>,
    background: Background,
}

enum Event {
    Input(io::Result<Option<Vec<u8>>>),
    Checked(Box<Completed>),
}

#[derive(Clone)]
struct Document {
    source: String,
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
        let Some(event) = server.background.receive(events)? else {
            server
                .background
                .start(sender, server.workspace.as_deref(), &server.documents)?;
            continue;
        };
        let body = match event {
            Event::Input(body) => match body? {
                Some(body) => body,
                None => return Ok(0),
            },
            Event::Checked(completed) => {
                server.accept_diagnostics(*completed, output)?;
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
        let result = match (self.session, method) {
            (Session::Initial, "initialize") => {
                self.session = Session::Ready;
                self.folders = params.map(workspace_folders).unwrap_or_default();
                Ok(capabilities())
            }
            (Session::Initial, _) => Err((-32002, "Server not initialized")),
            (Session::Ready, "shutdown") => {
                self.session = Session::Shutdown;
                Ok("null".into())
            }
            (Session::Shutdown, _) | (_, "initialize") => Err((-32600, "Invalid request")),
            (Session::Ready, method) => self.ready_request(method, params),
        };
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
                self.point_query(uri, position, method, params)
            }
            "textDocument/rename" => params
                .and_then(|params| self.rename(params))
                .ok_or((-32602, "No safe rename for that name and symbol"))?,
            "workspace/symbol" => {
                self.workspace_symbols(params.and_then(|p| text(p, "query")).unwrap_or(""))
            }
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
                self.document_query(uri, method)
            }
            "textDocument/inlayHint" | "textDocument/codeAction" => {
                let params = params.ok_or((-32602, "Missing document parameters"))?;
                let (uri, start, end) =
                    range_params(params).ok_or((-32602, "Invalid document range"))?;
                self.range_query(uri, start, end, method, params)
            }
            _ => return Err((-32601, "Method not found")),
        };
        Ok(reply)
    }

    fn open_workspace(&mut self, uri: &str) -> Option<FileId> {
        if self.workspace.as_ref().and_then(|w| w.file(uri)).is_none() {
            self.set_workspace(Workspace::load_live(uri, &self.documents));
        }
        self.workspace.as_ref()?.file(uri)
    }

    fn offsets(&mut self, uri: &str, at: Position, end: Position) -> Option<Span> {
        let file = self.open_workspace(uri)?;
        let workspace = self.workspace.as_ref()?;
        let start = workspace.offset(file, at.0, at.1)?;
        let end = workspace.offset(file, end.0, end.1)?;
        (start <= end).then_some(Span::new(file, start, end))
    }

    fn point_query(&mut self, uri: &str, at: Position, method: &str, params: &Json) -> String {
        if method == "textDocument/definition" {
            return self.definition(uri, at).unwrap_or_else(|| "null".into());
        }
        let query = self.offsets(uri, at, at).and_then(|span| {
            let workspace = self.workspace.as_ref()?;
            match method {
                "textDocument/completion" => Some(workspace.completion(span)),
                "textDocument/prepareRename" => workspace.prepare_rename(span),
                "textDocument/signatureHelp" => workspace.signature_help(span),
                "textDocument/implementation" => workspace.implementations(span),
                "textDocument/references" => {
                    let declaration = matches!(
                        field(params, "context").and_then(|c| field(c, "includeDeclaration")),
                        Some(Json::Bool(true))
                    );
                    Some(workspace.references(span, declaration))
                }
                _ => workspace.hover(span),
            }
        });
        query.unwrap_or_else(|| "null".into())
    }

    fn definition(&mut self, uri: &str, at: Position) -> Option<String> {
        let cursor = self.offsets(uri, at, at)?;
        let workspace = self.workspace.as_ref()?;
        let target = workspace.definition(cursor)?;
        // Disk notifications can be delayed or absent. Check only an unopened
        // definition target. Open buffers are authoritative, including unsaved edits.
        let stale = target.source.is_some_and(|source| {
            !self.documents.contains_key(target.uri.as_ref()) && !workspace::disk_matches(source)
        });
        if !stale {
            return Some(target.reply());
        }
        self.set_workspace(Workspace::load_live(&workspace.anchor, &self.documents));
        let cursor = self.offsets(uri, at, at)?;
        Some(self.workspace.as_ref()?.definition(cursor)?.reply())
    }

    fn rename(&mut self, params: &Json) -> Option<String> {
        let (uri, at) = position_params(params)?;
        let name = text(params, "newName")?;
        let span = self.offsets(uri, at, at)?;
        self.workspace.as_ref()?.rename(span, name, &self.documents)
    }

    fn workspace_symbols(&mut self, query: &str) -> String {
        if self.workspace.is_none() {
            let workspace = self.folders.iter().find_map(|folder| {
                let anchor = workspace::project_anchor(folder)?;
                Workspace::load_live(&anchor, &self.documents)
            });
            self.set_workspace(workspace);
        }
        self.workspace.as_ref().map_or_else(
            || "[]".into(),
            |workspace| workspace.workspace_symbols(query),
        )
    }

    fn document_query(&mut self, uri: &str, method: &str) -> String {
        if method == "textDocument/formatting" {
            return self
                .documents
                .get(uri)
                .and_then(format_document)
                .unwrap_or_else(|| "[]".into());
        }
        let Some(file) = self.open_workspace(uri) else {
            return "null".into();
        };
        let workspace = self.workspace.as_ref().expect("loaded workspace");
        if method == "textDocument/documentSymbol" {
            workspace.document_symbols(file)
        } else {
            workspace.semantic_tokens(file)
        }
    }

    fn range_query(
        &mut self,
        uri: &str,
        start: Position,
        end: Position,
        method: &str,
        params: &Json,
    ) -> String {
        let Some(span) = self.offsets(uri, start, end) else {
            return "[]".into();
        };
        let workspace = self.workspace.as_ref().expect("loaded workspace");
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
            self.set_workspace(None);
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
            if self.documents.remove(uri).is_some() {
                publish(output, uri, None, "")?;
                self.refresh(uri, false, output)?;
            }
            return Ok(());
        }
        if method == "textDocument/didSave" {
            return self.refresh(uri, false, output);
        }
        self.apply_document(method, params, document, uri, output)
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
                changed_source(params, &self.documents[uri].source)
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
        self.documents
            .insert(uri.into(), Document { source, version });
        self.refresh(uri, true, output)
    }

    fn refresh(&mut self, uri: &str, edited: bool, output: &mut dyn Write) -> io::Result<()> {
        let previous = self
            .workspace
            .take()
            .filter(|workspace| workspace.file(uri).is_some());
        let anchor = previous
            .as_ref()
            .map_or_else(|| uri.to_owned(), |workspace| workspace.anchor.clone());
        let workspace = if edited {
            Workspace::update(&anchor, uri, &self.documents, previous)
        } else {
            Workspace::load_live(&anchor, &self.documents)
        };
        self.set_workspace(workspace);
        self.publish_diagnostics(output)
    }

    fn set_workspace(&mut self, workspace: Option<Box<Workspace>>) {
        self.background.reschedule(
            workspace
                .as_ref()
                .is_some_and(|w| !w.full_analysis && w.compilation.diagnostics.is_empty()),
        );
        self.workspace = workspace;
    }

    fn accept_diagnostics(
        &mut self,
        completed: Completed,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        if let Some(mut workspace) = self
            .background
            .finish(completed, self.session == Session::Ready)
        {
            if !workspace.checked {
                workspace.reused = self.workspace.as_mut().and_then(|w| w.reused.take());
            }
            self.workspace = Some(workspace);
            self.publish_diagnostics(output)?;
        }
        Ok(())
    }

    fn publish_diagnostics(&self, output: &mut dyn Write) -> io::Result<()> {
        if let Some(workspace) = &self.workspace {
            for (uri, document) in &self.documents {
                if let Some(id) = workspace.file(uri) {
                    publish(
                        output,
                        uri,
                        Some(document.version),
                        &diagnostics(workspace, id),
                    )?;
                }
            }
        }
        Ok(())
    }
}

fn capabilities() -> String {
    let mut result = String::from(concat!(
        r#"{"capabilities":{"positionEncoding":"utf-16","textDocumentSync":{"openClose":true,"change":2,"save":true},"#,
        r#""definitionProvider":true,"hoverProvider":true,"completionProvider":{"triggerCharacters":[":","."]},"#,
        r#""referencesProvider":true,"renameProvider":{"prepareProvider":true},"#,
        r#""signatureHelpProvider":{"triggerCharacters":["(",","]},"#,
        r#""implementationProvider":true,"documentSymbolProvider":true,"workspaceSymbolProvider":true,"documentFormattingProvider":true,"#,
        r#""inlayHintProvider":true,"codeActionProvider":{"codeActionKinds":["quickfix"]},"semanticTokensProvider":{"full":true,"legend":"#,
    ));
    result.push_str(symbols::LEGEND);
    result.push_str(r#"}},"serverInfo":{"name":"cavoite"}}"#);
    result
}

fn workspace_folders(params: &Json) -> Vec<String> {
    match field(params, "workspaceFolders") {
        Some(Json::Array(folders)) if !folders.is_empty() => folders
            .iter()
            .filter_map(|folder| text(folder, "uri"))
            .take(32)
            .map(str::to_owned)
            .collect(),
        _ => text(params, "rootUri")
            .into_iter()
            .map(str::to_owned)
            .collect(),
    }
}

fn format_document(document: &Document) -> Option<String> {
    let formatted = super::format::format_text(&document.source)?;
    if formatted == document.source {
        return None;
    }
    let (line, last) = document.source.split('\n').enumerate().last()?;
    let character = last.encode_utf16().count();
    Some(format!(
        r#"[{{"range":{{"start":{{"line":0,"character":0}},"end":{{"line":{line},"character":{character}}}}},"newText":{}}}]"#,
        quote(&formatted),
    ))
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

fn changed_source(params: &Json, previous: &str) -> Option<String> {
    let Json::Array(changes) = field(params, "contentChanges")? else {
        return None;
    };
    let mut source = previous.to_owned();
    for change in changes {
        let replacement = text(change, "text")?;
        if let Some(range) = field(change, "range") {
            let (row, col) = position(field(range, "start")?)?;
            let (end_row, end_col) = position(field(range, "end")?)?;
            let mut map = crate::source::SourceMap::default();
            let file = map.add("<document>", source).ok()?;
            let file = map.file(file);
            let start = file.utf16_offset(row, col)? as usize;
            let end = file.utf16_offset(end_row, end_col)? as usize;
            if end < start || file.text().len() - (end - start) + replacement.len() > MAX_OPEN_BYTES
            {
                return None;
            }
            source = file.text().to_owned();
            source.replace_range(start..end, replacement);
        } else {
            source = replacement.to_owned();
        }
    }
    (!changes.is_empty()).then_some(source)
}

fn diagnostics(workspace: &Workspace, id: FileId) -> String {
    let compilation = &workspace.compilation;
    let mut diagnostics = String::new();
    for (reports, severity) in [(&compilation.diagnostics, 1), (&compilation.warnings, 2)] {
        for diagnostic in reports.iter().filter(|d| d.primary.file == id) {
            let Some((_, range)) = workspace.location(diagnostic.primary) else {
                continue;
            };
            if !diagnostics.is_empty() {
                diagnostics.push(',');
            }
            let code = quote(diagnostic.code);
            let message = quote(&diagnostic.message);
            let related = related_information(workspace, &diagnostic.labels);
            let _ = write!(
                diagnostics,
                r#"{{"range":{range},"severity":{severity},"code":{code},"source":"cavoite","message":{message},"relatedInformation":[{related}]}}"#
            );
        }
    }
    diagnostics
}

fn related_information(workspace: &Workspace, labels: &[crate::diagnostic::Label]) -> String {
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

fn range(file: &SourceFile, span: Span) -> String {
    format!(
        r#"{{"start":{},"end":{}}}"#,
        lsp_position(file, span.start),
        lsp_position(file, span.end)
    )
}

fn lsp_position(file: &SourceFile, byte: u32) -> String {
    let (line, character) = utf16_position(file, byte);
    format!(r#"{{"line":{line},"character":{character}}}"#)
}

fn utf16_position(file: &SourceFile, byte: u32) -> (usize, usize) {
    let (row, scalar_column) = file.location(byte);
    let character: usize = file
        .line(row)
        .chars()
        .take(scalar_column - 1)
        .map(char::len_utf16)
        .sum();
    (row - 1, character)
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
