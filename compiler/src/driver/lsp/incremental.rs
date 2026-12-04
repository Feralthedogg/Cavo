use super::{BTreeMap, Document, Event, FileId, SourceFile, Span, workspace::Workspace};
use crate::mir::editor::Cache;
use crate::syntax::ast::ItemKind;
use std::{
    io,
    ops::Range,
    sync::mpsc::{Receiver, RecvTimeoutError, SyncSender},
    time::{Duration, Instant},
};

const ANALYSIS_DELAY: Duration = Duration::from_millis(450);

#[derive(Default)]
pub(super) struct Background {
    generation: u64,
    deadline: Option<Instant>,
    running: bool,
    cache: Option<Stored>,
}

struct Stored {
    anchor: String,
    cache: Box<Cache>,
}

pub(super) struct Completed {
    generation: u64,
    workspace: Option<Box<Workspace>>,
    cache: Option<Stored>,
}

impl Background {
    pub fn reschedule(&mut self, needed: bool) {
        self.generation = self.generation.wrapping_add(1);
        self.deadline = needed.then(|| Instant::now() + ANALYSIS_DELAY);
    }

    pub fn receive(&self, events: &Receiver<Event>) -> io::Result<Option<Event>> {
        let deadline = self.deadline.filter(|_| !self.running);
        match deadline {
            Some(at) => match events.recv_timeout(at.saturating_duration_since(Instant::now())) {
                Ok(event) => Ok(Some(event)),
                Err(RecvTimeoutError::Timeout) => Ok(None),
                Err(error) => Err(io::Error::other(error)),
            },
            None => events.recv().map(Some).map_err(io::Error::other),
        }
    }

    pub fn start(
        &mut self,
        events: &SyncSender<Event>,
        workspace: Option<&Workspace>,
        documents: &BTreeMap<String, Document>,
    ) -> io::Result<()> {
        self.deadline = None;
        let Some(workspace) = workspace else {
            return Ok(());
        };
        let anchor = workspace.anchor.clone();
        let generation = self.generation;
        let documents = documents.clone();
        let events = events.clone();
        let mut cache = self
            .cache
            .take()
            .filter(|cached| cached.anchor == anchor)
            .map(|stored| stored.cache);
        std::thread::Builder::new()
            .name("cavo-lsp-check".into())
            .spawn(move || {
                if std::env::var_os("CAVO_LSP_TRACE").is_some() {
                    eprintln!("cavo-lsp idle-start revision={generation}");
                }
                let workspace = Workspace::load_background(&anchor, &documents, &mut cache);
                let cache = cache.map(|cache| Stored { anchor, cache });
                let _ = events.send(Event::Checked(Box::new(Completed {
                    generation,
                    workspace,
                    cache,
                })));
            })?;
        self.running = true;
        Ok(())
    }

    pub fn finish(&mut self, completed: Completed, ready: bool) -> Option<Box<Workspace>> {
        self.running = false;
        // A superseded computation can still seed the next check. Each reuse
        // proves its inputs again. Its diagnostics and navigation stay private.
        self.cache = completed.cache;
        let current = ready && completed.generation == self.generation;
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            eprintln!(
                "cavo-lsp idle-finish revision={} published={}",
                completed.generation,
                current && completed.workspace.is_some()
            );
        }
        current.then_some(completed.workspace).flatten()
    }
}

pub(super) struct Reuse {
    baseline: Box<Workspace>,
    edit: BodyEdit,
}

struct BodyEdit {
    uri: String,
    old: Range<u32>,
    new: Range<u32>,
}

impl Workspace {
    pub(super) fn update(
        anchor: &str,
        uri: &str,
        documents: &BTreeMap<String, Document>,
        previous: Option<Box<Self>>,
    ) -> Option<Box<Self>> {
        let baseline = previous.and_then(|mut previous| {
            previous
                .reused
                .take()
                .map(|reuse| reuse.baseline)
                .or_else(|| {
                    previous
                        .compilation
                        .diagnostics
                        .is_empty()
                        .then_some(previous)
                })
        });
        let mut current = Self::inputs(anchor, documents)?;
        let baseline = baseline.filter(|baseline| current.unchanged_inputs(baseline, uri));
        if baseline.as_ref().is_some_and(|baseline| {
            current
                .file(uri)
                .zip(baseline.file(uri))
                .is_some_and(|(file, old)| current.same_source(file, baseline, old))
        }) {
            return baseline;
        }
        let scope = baseline
            .as_ref()
            .and_then(|baseline| BodyEdit::detect(baseline, &current, uri));
        current.check(scope.as_ref().map(|(name, _)| *name), false);
        if let (Some(baseline), Some((_, edit))) = (baseline, scope) {
            current.reused = Some(Reuse { baseline, edit });
        }
        Some(current)
    }

    /// The edited body always uses current results, including partial results
    /// after an error. Unaffected bodies use their earlier typed results.
    pub(super) fn view(&self, point: Span) -> (&Self, Span) {
        if let Some(reuse) = &self.reused
            && let Some(old) = reuse.old_span(self, point)
        {
            return (&reuse.baseline, old);
        }
        (self, point)
    }

    pub(super) fn views(&self) -> impl Iterator<Item = &Self> {
        std::iter::once(self).chain(self.reused.iter().map(|reuse| reuse.baseline.as_ref()))
    }

    pub(super) fn point_for_current(
        &self,
        current: &Self,
        file: FileId,
        offset: u32,
    ) -> Option<u32> {
        let uri = self.uri(file)?;
        let current_file = current.file(uri)?;
        let point = current.mapped_span(current_file, offset, offset)?;
        if std::ptr::eq(self, current) {
            return Some(point.start);
        }
        Some(current.reused.as_ref()?.old_span(current, point)?.start)
    }

    /// Convert a result from either semantic snapshot to today's document.
    /// References into the old version of an edited body are discarded.
    pub(super) fn project<'a>(
        &'a self,
        view: &'a Self,
        span: Span,
    ) -> Option<(&'a str, &'a SourceFile, Span)> {
        let (uri, source, span) = view.original_span(span)?;
        if std::ptr::eq(self, view) {
            return Some((uri, source, span));
        }
        let reuse = self.reused.as_ref()?;
        let file = self.file(uri)?;
        let source = self.source(file)?;
        let offsets = if uri == reuse.edit.uri {
            translate(span.start..span.end, &reuse.edit.old, &reuse.edit.new)?
        } else {
            span.start..span.end
        };
        Some((
            uri,
            source,
            Span::new(source.id, offsets.start, offsets.end),
        ))
    }
}

impl Reuse {
    fn old_span(&self, current: &Workspace, span: Span) -> Option<Span> {
        let (uri, _, original) = current.original_span(span)?;
        let file = self.baseline.file(uri)?;
        let offsets = if uri == self.edit.uri {
            translate(original.start..original.end, &self.edit.new, &self.edit.old)?
        } else {
            original.start..original.end
        };
        self.baseline.mapped_span(file, offsets.start, offsets.end)
    }
}

impl BodyEdit {
    fn detect(old: &Workspace, new: &Workspace, uri: &str) -> Option<(Span, Self)> {
        let old_file = old.file(uri)?;
        let new_file = new.file(uri)?;
        let old_text = old.source(old_file)?.text();
        let new_text = new.source(new_file)?.text();
        let (start, end) = difference(old_text, new_text)?;
        let (name, old_body) =
            bodies(old, old_file).find(|(_, body)| body.start < start && end < body.end)?;
        let old_range = old_body.start..old_body.end;
        let new_end =
            u32::try_from(new_text.len() - (old_text.len() - old_body.end as usize)).ok()?;
        let new_range = old_body.start..new_end;
        let (new_name, _) =
            bodies(new, new_file).find(|(_, body)| (body.start..body.end) == new_range)?;
        if old.original_span(name)?.2.start != new.original_span(new_name)?.2.start {
            return None;
        }
        if outside_body(old, old_file, &old_range)? != outside_body(new, new_file, &new_range)? {
            return None;
        }
        Some((
            new_name,
            Self {
                uri: uri.into(),
                old: old_range,
                new: new_range,
            },
        ))
    }
}

fn outside_body<'a>(
    workspace: &'a Workspace,
    file: FileId,
    range: &Range<u32>,
) -> Option<(&'a str, &'a str)> {
    let span = workspace.mapped_span(file, range.start, range.end)?;
    let text = workspace.compilation.sources.file(file).text();
    Some((
        text.get(..span.start as usize)?,
        text.get(span.end as usize..)?,
    ))
}

fn bodies(workspace: &Workspace, file: FileId) -> impl Iterator<Item = (Span, Span)> + '_ {
    let ast = &workspace.compilation.ast;
    ast.items
        .iter()
        .filter(move |item| item.span.file == file)
        .filter_map(move |item| {
            let ItemKind::Function(f) = &item.kind else {
                return None;
            };
            // Const functions participate in declarations and evaluating a
            // contract can depend on more than a runtime call's signature.
            if f.constant || !f.clauses.is_empty() {
                return None;
            }
            let (_, _, body) = workspace.original_span(f.body.as_ref()?.span)?;
            Some((item.name?.span, body))
        })
}

fn difference(old: &str, new: &str) -> Option<(u32, u32)> {
    let prefix = old
        .bytes()
        .zip(new.bytes())
        .take_while(|(a, b)| a == b)
        .count();
    if prefix == old.len() && prefix == new.len() {
        return None;
    }
    let suffix = old.as_bytes()[prefix..]
        .iter()
        .rev()
        .zip(new.as_bytes()[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    Some((prefix as u32, (old.len() - suffix) as u32))
}

fn translate(span: Range<u32>, from: &Range<u32>, to: &Range<u32>) -> Option<Range<u32>> {
    if span.end <= from.start && span.start < from.start {
        return Some(span);
    }
    if span.start < from.end {
        return None;
    }
    Some((span.start - from.end + to.end)..(span.end - from.end + to.end))
}
