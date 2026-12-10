//! Apply ordered buffer changes before refreshing the affected projects.
use super::{
    Document, Event, Json, MAX_OPEN_BYTES, Server, field, integer, position, text, write_frame,
};
use crate::source::{EditBuffer, SourceFile};
use std::{
    io::{self, Write},
    sync::{Arc, mpsc::Receiver},
};

const MAX_DOCUMENTS: usize = 128;
const MAX_EDIT_BATCH: usize = 16;

pub(super) fn change_params(request: &Json) -> Option<&Json> {
    if text(request, "jsonrpc") != Some("2.0")
        || text(request, "method") != Some("textDocument/didChange")
        || field(request, "id").is_some()
    {
        return None;
    }
    field(request, "params")
}

pub(super) fn document_params(params: &Json) -> Option<(&Json, &str)> {
    let document = field(params, "textDocument")?;
    let uri = text(document, "uri").filter(|uri| !uri.is_empty() && uri.len() <= 4096)?;
    Some((document, uri))
}

impl Server {
    pub(super) fn open_document(
        &mut self,
        document: &Json,
        uri: &str,
        output: &mut dyn Write,
    ) -> io::Result<()> {
        let Some(version) = field(document, "version").and_then(integer) else {
            return Ok(());
        };
        if self.documents.contains_key(uri) {
            return Ok(());
        }
        if self.documents.len() == MAX_DOCUMENTS {
            return write_frame(
                output,
                r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":1,"message":"cavoite has reached its open document limit"}}"#,
            );
        }
        if let Some(source) = text(document, "text")
            && self.store_document(uri, source.to_owned(), version, output)?
        {
            let affected = self.projects.open(uri, &self.documents);
            self.publish_diagnostics(affected, output)?;
        }
        Ok(())
    }

    pub(super) fn apply_document_changes(
        &mut self,
        first: &Json,
        events: &Receiver<Event>,
        output: &mut dyn Write,
    ) -> io::Result<Option<Event>> {
        let mut changed = Vec::new();
        changed.extend(self.edit_document(first, output)?);
        let mut queued = None;
        // Only drain ready edits. A request, lifecycle notification, or idle
        // completion must observe the preceding buffers before later edits.
        for _ in 1..MAX_EDIT_BATCH {
            let Ok(event) = events.try_recv() else {
                break;
            };
            if let Event::Message(request) = &event
                && let Some(params) = change_params(request)
            {
                changed.extend(self.edit_document(params, output)?);
            } else {
                queued = Some(event);
                break;
            }
        }
        if !changed.is_empty() {
            let affected = self.projects.edit_documents(&changed, &self.documents);
            self.publish_diagnostics(affected, output)?;
        }
        Ok(queued)
    }

    fn edit_document(
        &mut self,
        params: &Json,
        output: &mut dyn Write,
    ) -> io::Result<Option<String>> {
        let Some((document, uri)) = document_params(params) else {
            return Ok(None);
        };
        let Some(version) = field(document, "version").and_then(integer) else {
            return Ok(None);
        };
        let Some(old) = self.documents.get(uri).filter(|old| version > old.version) else {
            return Ok(None);
        };
        let previous = old.source.as_str();
        let source = changed_source(params, previous, || {
            self.projects.analyses(uri).find_map(|(workspace, file)| {
                workspace
                    .source(file)
                    .filter(|source| source.text() == previous)
            })
        });
        let Some(source) = source else {
            return Ok(None);
        };
        Ok(self
            .store_document(uri, source, version, output)?
            .then(|| uri.to_owned()))
    }

    fn store_document(
        &mut self,
        uri: &str,
        source: String,
        version: i64,
        output: &mut dyn Write,
    ) -> io::Result<bool> {
        let others: usize = self
            .documents
            .iter()
            .filter(|(open, _)| open.as_str() != uri)
            .map(|(_, doc)| doc.source.len())
            .sum();
        if others + source.len() > MAX_OPEN_BYTES {
            write_frame(
                output,
                r#"{"jsonrpc":"2.0","method":"window/logMessage","params":{"type":1,"message":"cavoite has reached its open document byte limit"}}"#,
            )?;
            return Ok(false);
        }
        Arc::make_mut(&mut self.documents).insert(
            uri.into(),
            Document {
                source: Arc::new(source),
                version,
            },
        );
        self.folders.buffer_changed(uri);
        Ok(true)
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

#[cfg(test)]
mod tests {
    use super::super::{MAX_MESSAGE, Session, event_loop, parse_rpc, quote};
    use super::*;
    use std::sync::mpsc;

    const URI: &str = "untitled:queued.cavo";

    fn message(json: &str) -> Event {
        Event::Message(parse_rpc(json, MAX_MESSAGE, 32_768).unwrap())
    }

    fn change(version: u8, changes: &str) -> Event {
        message(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{URI}","version":{version}}},"contentChanges":[{changes}]}}}}"#
        ))
    }

    #[test]
    fn lsp_batches_queued_edits_until_the_next_request() {
        let mut server = Server {
            session: Session::Ready,
            ..Server::default()
        };
        let document = parse_rpc(
            &format!(r#"{{"uri":"{URI}","version":1,"text":"i32 original() {{ return 0; }}"}}"#),
            MAX_MESSAGE,
            32_768,
        )
        .unwrap();
        server
            .open_document(&document, URI, &mut Vec::new())
            .unwrap();
        let broken = "/* 🦀 */\ni32 revised() { return missing; }";
        let (sender, events) = mpsc::sync_channel(8);
        sender
            .send(change(2, &format!(r#"{{"text":{}}}"#, quote(broken))))
            .unwrap();
        sender.send(change(3, r#"{"range":{"start":{"line":1,"character":23},"end":{"line":1,"character":30}},"text":"7"}"#)).unwrap();
        sender.send(change(2, r#"{"text":"stale"}"#)).unwrap();
        sender.send(message(&format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":"{URI}"}}}}}}"#
        ))).unwrap();
        sender
            .send(change(4, r#"{"text":"i32 later() { return 9; }"}"#))
            .unwrap();
        sender.send(Event::InputClosed(Ok(()))).unwrap();

        let mut output = Vec::new();
        assert_eq!(
            event_loop(&mut server, &sender, &events, &mut output).unwrap(),
            0
        );
        let output = String::from_utf8(output).unwrap();
        let (before, after) = output.split_once(r#""id":1"#).unwrap();
        assert_eq!(before.matches("publishDiagnostics").count(), 1, "{output}");
        assert!(
            before.contains(r#""version":3,"diagnostics":[]"#),
            "{output}"
        );
        assert!(after.contains(r#""name":"revised""#), "{output}");
        assert!(
            after.contains(r#""version":4,"diagnostics":[]"#),
            "{output}"
        );
        assert_eq!(
            server.documents[URI].source.as_str(),
            "i32 later() { return 9; }"
        );
    }
}
