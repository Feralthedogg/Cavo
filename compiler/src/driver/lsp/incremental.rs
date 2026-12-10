use super::{
    BTreeMap, Document, Event, FileId, SourceFile, Span,
    projects::{Documents, ProjectId},
    workspace::{PackageInputCache, SourceSnapshot, Workspace},
};
use crate::{
    compilation::Cancelled,
    diagnostic,
    mir::editor::Cache,
    source::changes::{self, Revision, TextEdit},
};
use std::{
    collections::HashSet,
    io,
    ops::Range,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::{Receiver, RecvTimeoutError, SyncSender},
    },
    time::{Duration, Instant},
};

mod body_edits;
use body_edits::BodyEdits;

const ANALYSIS_DELAY: Duration = Duration::from_millis(450);

#[derive(Default)]
pub(super) struct Background {
    generation: u64,
    pending: Option<PendingCheck>,
    last_revision: Option<Instant>,
    running: Option<Running>,
    cache: Option<Stored>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Check {
    None,
    Debounced,
    CachedBody,
}

#[derive(Clone, Copy)]
enum PendingCheck {
    Workspace(Instant),
    Watched { deadline: Instant, can_lead: bool },
}

struct Stored {
    anchor: String,
    cache: Box<Cache>,
}

struct Running {
    cancel: Option<Arc<AtomicBool>>,
}

pub(super) struct Completed {
    generation: u64,
    workspace: Result<Option<Box<Workspace>>, Cancelled>,
    cache: Option<Stored>,
    elapsed: Duration,
}

pub(super) enum Finished {
    Ready(Option<Box<Workspace>>),
    InputsChanged,
    Superseded,
}

impl Completed {
    fn check(
        generation: u64,
        anchor: String,
        documents: Arc<Documents>,
        input_cache: Option<&PackageInputCache>,
        mut cache: Option<Box<Cache>>,
        cancel: Option<Arc<AtomicBool>>,
    ) -> Self {
        let start = Instant::now();
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            eprintln!("cavo-lsp idle-start revision={generation}");
        }
        let workspace = Workspace::load_background(
            &anchor,
            &documents,
            input_cache,
            &mut cache,
            cancel.as_deref(),
        );
        Self {
            generation,
            workspace,
            cache: cache.map(|cache| Stored { anchor, cache }),
            elapsed: start.elapsed(),
        }
    }
}

impl Background {
    pub fn workspace_changed(&mut self, workspace: Option<&Workspace>, resolves_watch: bool) {
        let check = match workspace {
            Some(workspace) if workspace.needs_idle_check() => {
                if workspace.reused.is_some()
                    && self
                        .cache
                        .as_ref()
                        .is_some_and(|previous| previous.anchor == workspace.anchor)
                {
                    Check::CachedBody
                } else {
                    Check::Debounced
                }
            }
            _ => Check::None,
        };
        self.schedule(check, resolves_watch, Instant::now());
    }

    pub fn files_changed(&mut self, now: Instant) {
        let pending = PendingCheck::Watched {
            deadline: now + ANALYSIS_DELAY,
            can_lead: self.can_start_leading(now),
        };
        self.last_revision = Some(now);
        self.set_pending(Some(pending), now);
    }

    pub fn cancel_incremental(&self) {
        if let Some(cancel) = self.running.as_ref().and_then(|job| job.cancel.as_deref()) {
            cancel.store(true, Ordering::Relaxed);
        }
    }

    fn schedule(&mut self, check: Check, resolves_watch: bool, now: Instant) {
        // Reading the notified files completes the pending revision. Keep its
        // deadline, or start a cached check when the notification was isolated.
        let watched = match self.pending {
            Some(PendingCheck::Watched { deadline, can_lead }) if resolves_watch => Some(
                if can_lead && check == Check::CachedBody && self.running.is_none() {
                    now
                } else {
                    deadline
                },
            ),
            _ => None,
        };
        let deadline = match check {
            Check::None => None,
            Check::CachedBody if self.can_start_leading(now) => Some(now),
            _ => Some(watched.unwrap_or(now + ANALYSIS_DELAY)),
        };
        if watched.is_none() {
            self.last_revision = Some(now);
        }
        self.set_pending(deadline.map(PendingCheck::Workspace), now);
    }

    fn can_start_leading(&self, now: Instant) -> bool {
        self.pending.is_none()
            && self.running.is_none()
            && self
                .last_revision
                .is_none_or(|previous| now.duration_since(previous) >= ANALYSIS_DELAY)
    }

    fn set_pending(&mut self, pending: Option<PendingCheck>, now: Instant) {
        self.cancel_incremental();
        self.generation = self.generation.wrapping_add(1);
        self.pending = pending;
        if let Some(deadline) = self.deadline()
            && std::env::var_os("CAVO_LSP_TRACE").is_some()
        {
            let immediate = deadline <= now;
            eprintln!(
                "cavo-lsp idle-schedule revision={} immediate={immediate}",
                self.generation
            );
        }
    }

    pub(super) fn deadline(&self) -> Option<Instant> {
        self.pending.map(|check| match check {
            PendingCheck::Workspace(at) => at,
            PendingCheck::Watched { deadline, .. } => deadline,
        })
    }

    pub(super) fn check_pending(&self) -> bool {
        self.pending.is_some() || self.running.is_some()
    }

    pub fn receive(
        deadline: Option<Instant>,
        events: &Receiver<Event>,
    ) -> io::Result<Option<Event>> {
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
        project: ProjectId,
        events: &SyncSender<Event>,
        workspace: &Workspace,
        documents: &Arc<Documents>,
    ) -> io::Result<()> {
        self.pending = None;
        let anchor = workspace.anchor.clone();
        let generation = self.generation;
        let documents = Arc::clone(documents);
        let input_cache = Arc::clone(&workspace.input_cache);
        let events = events.clone();
        let cache = self
            .cache
            .take()
            .filter(|cached| cached.anchor == anchor)
            .map(|stored| stored.cache);
        // A first complete check seeds incremental analysis for later edits.
        let cancel = cache.as_ref().map(|_| Arc::new(AtomicBool::new(false)));
        let running = Running {
            cancel: cancel.clone(),
        };
        std::thread::Builder::new()
            .name("cavo-lsp-check".into())
            .spawn(move || {
                let checked = Completed::check(
                    generation,
                    anchor,
                    documents,
                    Some(&input_cache),
                    cache,
                    cancel,
                );
                let _ = events.send(Event::Checked(project, Box::new(checked)));
            })?;
        self.running = Some(running);
        Ok(())
    }

    pub fn finish(
        &mut self,
        completed: Completed,
        ready: bool,
        verify_inputs: impl FnOnce(Option<&Workspace>) -> bool,
    ) -> Finished {
        self.running = None;
        // A superseded computation can still seed the next check. Each reuse
        // proves its inputs again. Its diagnostics and navigation stay private.
        self.cache = completed.cache;
        let current = ready && completed.generation == self.generation;
        let cancelled = completed.workspace.is_err();
        let validate_start = Instant::now();
        let finished = match completed.workspace {
            Ok(workspace) if current => {
                if verify_inputs(workspace.as_deref()) {
                    Finished::Ready(workspace)
                } else {
                    Finished::InputsChanged
                }
            }
            _ => Finished::Superseded,
        };
        let published = matches!(&finished, Finished::Ready(Some(_)));
        if published {
            self.last_revision = None;
        }
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            let inputs_changed = matches!(&finished, Finished::InputsChanged);
            eprintln!(
                "cavo-lsp idle-finish revision={} published={published} cancelled={cancelled} inputs_changed={inputs_changed} elapsed_ms={:.2} validation_ms={:.2}",
                completed.generation,
                completed.elapsed.as_secs_f64() * 1_000.0,
                validate_start.elapsed().as_secs_f64() * 1_000.0,
            );
        }
        finished
    }
}

pub(super) struct Reuse {
    baseline: Box<Workspace>,
    edits: BTreeMap<String, Vec<TextEdit>>,
}

impl Workspace {
    /// Preview only the edited body when the declarations and other source
    /// inputs still match the completely checked snapshot.
    pub(super) fn preview_body(&self, original: &Self, uri: &str) -> Option<HashSet<Span>> {
        let edits = BodyEdits::detect(original, self)?;
        (edits.roots.len() == 1 && edits.files.len() == 1 && edits.files.contains_key(uri))
            .then_some(edits.roots)
    }

    pub(super) fn update(
        snapshot: &SourceSnapshot,
        documents: &BTreeMap<String, Document>,
        previous: Option<Box<Self>>,
    ) -> Option<Box<Self>> {
        let input_cache = previous
            .as_ref()
            .map(|workspace| Arc::clone(&workspace.input_cache));
        let mut current = snapshot.inputs(documents, input_cache.as_deref())?;
        let Some((baseline, verified, edits)) =
            previous.and_then(|previous| Self::preview_baseline(previous, &current))
        else {
            current.check(None, false);
            return Some(current);
        };
        if edits.roots.is_empty() {
            return Some(baseline);
        }
        current.check(Some(&edits.roots), false);
        current.last_verified = verified;
        current.reused = Some(Reuse {
            baseline,
            edits: edits.files,
        });
        current.retain_warnings();
        Some(current)
    }

    fn preview_baseline(
        mut previous: Box<Self>,
        current: &Self,
    ) -> Option<(Box<Self>, Option<Box<Self>>, BodyEdits)> {
        let verified = previous.last_verified.take();
        let latest = if previous.can_preview_edit() {
            previous
        } else {
            previous.reused.take()?.baseline
        };
        let edited = BodyEdits::detect(&latest, current);
        // The last verified snapshot can be closer to an undo or a repair.
        if let Some(saved) = verified
            .as_ref()
            .and_then(|old| BodyEdits::detect(old, current))
            && edited
                .as_ref()
                .is_none_or(|edit| saved.roots.len() < edit.roots.len())
        {
            return Some((verified?, None, saved));
        }
        Some((latest, verified, edited?))
    }

    pub(super) fn carry_edit_baselines(&mut self, previous: &mut Self) {
        if self.checked() || (previous.reused.is_none() && previous.last_verified.is_none()) {
            return;
        }
        // A background check can reread a closed source that changed on disk.
        // A span projection belongs to the exact inputs of the previous view.
        let same_inputs = self.package_key == previous.package_key
            && self.source_files().len() == previous.source_files().len()
            && self.source_files().zip(previous.source_files()).all(
                |((file, uri), (old_file, old_uri))| {
                    uri == old_uri && self.same_source(file, previous, old_file)
                },
            );
        if !same_inputs {
            return;
        }
        self.last_verified = previous.last_verified.take();
        if !self.status.has_complete_types() {
            self.reused = previous.reused.take();
        } else if let Some(reuse) = previous.reused.take()
            && reuse.baseline.checked()
        {
            self.last_verified = Some(reuse.baseline);
        }
    }

    fn retain_warnings(&mut self) {
        let Some(reuse) = &self.reused else {
            return;
        };
        let baseline = &reuse.baseline;
        let mut warnings = std::mem::take(&mut self.compilation.warnings);
        for warning in &baseline.compilation.warnings {
            // These lints depend on the typed body and unchanged declarations.
            if !matches!(warning.code, "W-MATCH-VARIANT-BINDING" | "W-MUST-USE") {
                continue;
            }
            if let Some(warning) = warning
                .clone()
                .project(|span| self.project_warning_span(baseline, span))
                && !warnings.contains(&warning)
            {
                diagnostic::report(&mut warnings, warning);
            }
        }
        self.compilation.warnings = warnings;
    }

    fn project_warning_span(&self, baseline: &Self, span: Span) -> Option<Span> {
        if let Some((uri, _, original)) = self.project(baseline, span) {
            return self.mapped_span(self.file(uri)?, original.start, original.end);
        }
        if !baseline.compilation.stdlib_files.contains(&span.file) {
            return None;
        }
        let path = &baseline.compilation.sources.file(span.file).path;
        let file = self
            .compilation
            .stdlib_files
            .iter()
            .copied()
            .find(|&file| self.compilation.sources.file(file).path == *path)?;
        Some(Span::new(file, span.start, span.end))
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

    pub(super) fn span_in_view(&self, view: &Self, uri: &str, span: Span) -> Option<Span> {
        let current = self.mapped_span(self.file(uri)?, span.start, span.end)?;
        if std::ptr::eq(self, view) {
            return Some(current);
        }
        self.reused.as_ref()?.old_span(self, current)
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
        let offsets = reuse.translate(uri, span, Revision::Baseline)?;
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
        let offsets = self.translate(uri, original, Revision::Current)?;
        self.baseline.mapped_span(file, offsets.start, offsets.end)
    }

    fn translate(&self, uri: &str, span: Span, from: Revision) -> Option<Range<u32>> {
        let range = span.start..span.end;
        if let Some(edits) = self.edits.get(uri) {
            changes::translate(range, edits, from)
        } else {
            Some(range)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unfinished_edit_bursts_delay_followup_checks() {
        let mut background = Background::default();
        let first = Instant::now();
        background.schedule(Check::Debounced, false, first);
        assert_eq!(background.deadline(), Some(first + ANALYSIS_DELAY));

        background.pending = None;
        let isolated = first + ANALYSIS_DELAY;
        background.schedule(Check::CachedBody, false, isolated);
        assert_eq!(background.deadline(), Some(isolated));

        background.pending = None;
        let next = isolated + Duration::from_millis(1);
        background.schedule(Check::CachedBody, false, next);
        assert_eq!(background.deadline(), Some(next + ANALYSIS_DELAY));

        background.pending = None;
        background.running = Some(Running { cancel: None });
        let later = next + ANALYSIS_DELAY;
        background.schedule(Check::CachedBody, false, later);
        assert_eq!(background.deadline(), Some(later + ANALYSIS_DELAY));
    }

    #[test]
    fn an_isolated_watch_can_start_after_confirming_a_cached_body() {
        let notification = Instant::now();
        let checked = notification + Duration::from_millis(20);
        for (check, confirms_disk, deadline) in [
            (Check::CachedBody, true, Some(checked)),
            (Check::Debounced, true, Some(notification + ANALYSIS_DELAY)),
            (Check::CachedBody, false, Some(checked + ANALYSIS_DELAY)),
            (Check::None, true, None),
        ] {
            let mut background = Background::default();
            background.files_changed(notification);
            assert_eq!(background.deadline(), Some(notification + ANALYSIS_DELAY));
            background.schedule(check, confirms_disk, checked);
            assert_eq!(background.deadline(), deadline);
        }
    }

    #[test]
    fn a_watch_burst_uses_the_deadline_of_its_latest_notification() {
        let mut background = Background::default();
        let first = Instant::now();
        let next = first + Duration::from_millis(10);
        background.files_changed(first);
        background.files_changed(next);
        background.schedule(Check::CachedBody, true, next + Duration::from_millis(30));
        assert_eq!(background.deadline(), Some(next + ANALYSIS_DELAY));
    }

    #[test]
    fn a_watch_during_an_active_check_supersedes_its_diagnostics() {
        let cancel = Arc::new(AtomicBool::new(false));
        let mut background = Background {
            running: Some(Running {
                cancel: Some(Arc::clone(&cancel)),
            }),
            ..Background::default()
        };
        let obsolete = Completed {
            generation: background.generation,
            workspace: Ok(None),
            cache: None,
            elapsed: Duration::ZERO,
        };
        let notification = Instant::now();
        background.files_changed(notification);
        assert!(cancel.load(Ordering::Relaxed));
        background.schedule(
            Check::CachedBody,
            true,
            notification + Duration::from_millis(20),
        );
        assert!(matches!(
            background.finish(obsolete, true, |_| panic!(
                "superseded inputs do not need a read"
            )),
            Finished::Superseded
        ));
        assert_eq!(background.deadline(), Some(notification + ANALYSIS_DELAY));
    }

    #[test]
    fn a_published_check_allows_the_next_cached_edit_to_start_immediately() {
        let uri = "untitled:cavo-checked.cavo";
        let documents = Arc::new(BTreeMap::from([(
            uri.into(),
            Document {
                source: Arc::new("i32 value() { return 1; }".into()),
                version: 1,
            },
        )]));
        let mut background = Background::default();
        let first = Instant::now();
        background.schedule(Check::CachedBody, false, first);
        background.pending = None;
        background.running = Some(Running { cancel: None });
        let checked = Completed::check(
            background.generation,
            uri.into(),
            documents,
            None,
            None,
            None,
        );
        assert!(matches!(
            background.finish(checked, true, |_| true),
            Finished::Ready(Some(_))
        ));

        let next = first + Duration::from_millis(1);
        background.schedule(Check::CachedBody, false, next);
        assert_eq!(background.deadline(), Some(next));
    }

    #[test]
    fn recovered_navigation_uses_only_matching_source_inputs() {
        let uri = "untitled:recovered.cavo";
        let documents = |source: &str| {
            BTreeMap::from([(
                uri.to_owned(),
                Document {
                    source: Arc::new(source.into()),
                    version: 1,
                },
            )])
        };
        let original = Workspace::load(uri, &documents("i32 f() { return 1; }")).unwrap();
        let source = "i32 f() { return missing(); }";
        let edited = documents(source);
        let snapshot = SourceSnapshot::read(uri, &edited);
        let mut preview = Workspace::update(&snapshot, &edited, Some(original)).unwrap();
        assert!(preview.reused.is_some());

        let other = documents(&format!("// Disk edit\n{source}"));
        let mut recovered = Workspace::load(uri, &other).unwrap();
        recovered.carry_edit_baselines(&mut preview);
        assert!(recovered.reused.is_none());

        let mut recovered = Workspace::load(uri, &edited).unwrap();
        recovered.carry_edit_baselines(&mut preview);
        assert!(recovered.reused.is_some());
    }

    #[test]
    fn superseded_incremental_check_returns_the_previous_verified_cache() {
        let uri = "untitled:cavo-cancel.cavo";
        let documents = Arc::new(BTreeMap::from([(
            uri.into(),
            Document {
                source: Arc::new("module cancel; i32 value() { return 1; }".into()),
                version: 1,
            },
        )]));
        let seeded = Completed::check(1, uri.into(), documents.clone(), None, None, None);
        assert!(seeded.workspace.unwrap().unwrap().checked());
        let cache = seeded.cache.unwrap().cache;
        let original = std::ptr::from_ref(cache.as_ref());

        let cancel = Arc::new(AtomicBool::new(false));
        let mut background = Background {
            generation: 2,
            running: Some(Running {
                cancel: Some(Arc::clone(&cancel)),
            }),
            ..Background::default()
        };
        let latest = Instant::now();
        background.schedule(Check::Debounced, false, latest);
        let stopped = Completed::check(2, uri.into(), documents, None, Some(cache), Some(cancel));
        assert!(stopped.workspace.is_err());
        assert!(matches!(
            background.finish(stopped, true, |_| panic!(
                "cancelled inputs do not need a read"
            )),
            Finished::Superseded
        ));
        assert_eq!(background.last_revision, Some(latest));
        assert_eq!(
            std::ptr::from_ref(background.cache.unwrap().cache.as_ref()),
            original
        );
    }

    #[test]
    fn background_checks_keep_the_captured_source_when_documents_change() {
        let uri = "untitled:edited.cavo";
        let unrelated = "untitled:unchanged.cavo";
        let mut live = Arc::new(BTreeMap::from([
            (
                uri.into(),
                Document {
                    source: Arc::new("i32 value() { return true; }".into()),
                    version: 1,
                },
            ),
            (
                unrelated.into(),
                Document {
                    source: Arc::new("i32 other() { return 0; }".into()),
                    version: 1,
                },
            ),
        ]));
        let snapshot = Arc::clone(&live);
        let edited = Arc::make_mut(&mut live).get_mut(uri).unwrap();
        let text = Arc::make_mut(&mut edited.source);
        let start = text.find("true").unwrap();
        text.replace_range(start..start + 4, "42");
        edited.version = 2;

        assert_eq!(snapshot[uri].version, 1);
        assert!(Arc::ptr_eq(
            &live[unrelated].source,
            &snapshot[unrelated].source
        ));
        let old = Completed::check(1, uri.into(), snapshot, None, None, None);
        let old = old.workspace.unwrap().unwrap();
        assert!(
            old.compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-TYPE-MISMATCH")
        );

        let latest = Completed::check(2, uri.into(), live, None, None, None);
        assert!(latest.workspace.unwrap().unwrap().checked());
    }
}
