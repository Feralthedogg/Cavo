use super::{
    Document, Event, FileId,
    incremental::{Background, Completed, Finished},
    workspace::{SourceSnapshot, Workspace, path_from_uri, watched_path_from_uri},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    io,
    path::{Path, PathBuf},
    sync::{Arc, mpsc::SyncSender},
    time::Instant,
};

#[cfg(test)]
mod tests;

pub(super) type ProjectId = u64;
pub(super) type Documents = BTreeMap<String, Document>;
pub(super) type Affected = BTreeSet<String>;

pub(super) struct FileChange<'a> {
    uri: Option<&'a str>,
    path: Option<PathBuf>,
    discover: bool,
    modified: bool,
}

impl<'a> FileChange<'a> {
    pub fn new(uri: Option<&'a str>, modified: bool) -> Self {
        let path = uri.and_then(watched_path_from_uri);
        let discover = path
            .as_deref()
            .is_some_and(|path| path.extension().is_some_and(|ext| ext == "cavo") || path.is_dir());
        Self {
            uri,
            path,
            discover,
            modified,
        }
    }

    pub fn affects(&self, watches: impl FnOnce(&Path, bool) -> bool) -> bool {
        self.path
            .as_deref()
            .is_none_or(|path| watches(path, self.discover))
    }
}

/// Project lifetimes follow the open documents. A query may also select one
/// temporary project for a file that is not open.
#[derive(Default)]
pub(super) struct Projects {
    projects: BTreeMap<ProjectId, Project>,
    owners: BTreeMap<String, ProjectId>,
    selected: Option<ProjectId>,
    next_id: ProjectId,
    running: Option<ProjectId>,
}

struct Project {
    workspace: Option<Box<Workspace>>,
    dirty: bool,
    background: Background,
}

impl Projects {
    pub fn workspace(&self) -> Option<&Workspace> {
        self.projects.get(&self.selected?)?.workspace.as_deref()
    }

    pub fn select(&mut self, uri: &str) -> bool {
        self.selected = self.find(uri);
        self.selected.is_some()
    }

    fn find(&self, uri: &str) -> Option<ProjectId> {
        // Open documents keep their project even if another project also
        // contains the source and was selected more recently.
        let preferred = self.owners.get(uri).copied().or(self.selected);
        if let Some(id) = preferred
            && self
                .projects
                .get(&id)
                .is_some_and(|project| project.contains(uri))
        {
            return Some(id);
        }
        self.projects
            .iter()
            .rev()
            .find_map(|(&id, project)| project.contains(uri).then_some(id))
    }

    pub fn refresh_selected(
        &mut self,
        snapshot: &SourceSnapshot,
        documents: &Documents,
    ) -> (Affected, Option<&Workspace>) {
        let mut affected = Affected::new();
        let mut updated = self.selected;
        if let Some(project) = updated.and_then(|id| self.projects.get_mut(&id)) {
            affected = project.rebuild_snapshot(snapshot, false, documents);
        } else if let Some(workspace) = snapshot.check(documents, None) {
            let id = self.insert(workspace, documents);
            affected.extend(self.projects[&id].affected_files(documents));
            self.selected = Some(id);
            updated = Some(id);
        }
        self.reconcile(documents, &mut affected, true);
        let workspace = updated.and_then(|id| self.projects.get(&id)?.workspace.as_deref());
        (affected, workspace)
    }

    fn insert(&mut self, workspace: Box<Workspace>, documents: &Documents) -> ProjectId {
        self.next_id += 1;
        let id = self.next_id;
        let paths = if self.projects.is_empty() {
            BTreeSet::new()
        } else if let Some(package) = &workspace.package_key {
            package.directories().map(Path::to_owned).collect()
        } else {
            path_from_uri(&workspace.anchor).into_iter().collect()
        };
        let mut project = Project {
            workspace: None,
            dirty: false,
            background: Background::default(),
        };
        project.install(Some(workspace), false);
        self.projects.insert(id, project);
        self.schedule_shared_changes(&paths, documents, |peer| peer == id);
        id
    }

    pub fn close(&mut self, uri: &str, documents: &Documents) -> Affected {
        self.owners.remove(uri);
        let mut affected = Affected::new();
        self.retire_unused(documents, &mut affected, false);
        affected.extend(self.refresh(uri, false, documents));
        affected
    }

    pub fn open(&mut self, uri: &str, documents: &Documents) -> Affected {
        let path =
            path_from_uri(uri).filter(|path| path.extension().is_some_and(|ext| ext == "cavo"));
        self.refresh_sources(std::iter::once(uri), true, path.as_deref(), documents)
    }

    pub fn refresh(&mut self, uri: &str, edited: bool, documents: &Documents) -> Affected {
        self.refresh_sources(std::iter::once(uri), edited, None, documents)
    }

    pub fn edit_documents(&mut self, uris: &[String], documents: &Documents) -> Affected {
        self.refresh_sources(uris.iter().map(String::as_str), true, None, documents)
    }

    fn refresh_sources<'a>(
        &mut self,
        uris: impl Iterator<Item = &'a str> + Clone,
        edited: bool,
        new_source: Option<&Path>,
        documents: &Documents,
    ) -> Affected {
        let mut affected = Affected::new();
        let observe_shared = self.projects.len() > 1;
        let mut observed = BTreeSet::new();
        let mut refreshed = BTreeSet::new();
        for (&id, project) in self.projects.iter_mut().filter(|(_, project)| {
            uris.clone().any(|uri| project.contains(uri))
                || new_source.is_some_and(|path| project.accepts_new_source(path))
        }) {
            let changes = observe_shared.then_some(&mut observed);
            affected.extend(project.refresh(edited, documents, changes));
            if observe_shared {
                refreshed.insert(id);
            }
        }
        self.schedule_shared_changes(&observed, documents, |id| refreshed.contains(&id));
        affected.extend(
            uris.clone()
                .filter(|uri| documents.contains_key(*uri) && !self.owners.contains_key(*uri))
                .map(str::to_owned),
        );
        if !affected.is_empty() {
            self.reconcile(documents, &mut affected, false);
        }
        if edited && let Some(id) = uris.filter_map(|uri| self.find(uri)).last() {
            self.selected = Some(id);
        }
        affected
    }

    pub fn refresh_dirty(&mut self, documents: &Documents) -> Affected {
        self.refresh_matching(documents, |_, project| project.dirty)
    }

    pub fn refresh_dirty_for(&mut self, uri: &str, documents: &Documents) -> Affected {
        let unopened = !documents.contains_key(uri);
        let mut new_source = None;
        self.refresh_matching(documents, |_, project| {
            project.dirty
                && (project.contains(uri)
                    || unopened
                        && new_source
                            .get_or_insert_with(|| {
                                path_from_uri(uri).filter(|path| {
                                    path.extension().is_some_and(|ext| ext == "cavo")
                                })
                            })
                            .as_deref()
                            .is_some_and(|path| project.accepts_new_source(path)))
        })
    }

    pub fn refresh_changed_sources(
        &mut self,
        paths: &BTreeSet<PathBuf>,
        documents: &Documents,
    ) -> Affected {
        if paths.is_empty() {
            return Affected::new();
        }
        let selected = self.selected;
        self.refresh_matching(documents, |id, project| {
            Some(id) != selected
                && project
                    .workspace
                    .as_deref()
                    .is_some_and(|workspace| watches_paths(workspace, paths))
        })
    }

    fn refresh_matching(
        &mut self,
        documents: &Documents,
        mut matches: impl FnMut(ProjectId, &Project) -> bool,
    ) -> Affected {
        let mut affected = Affected::new();
        for (&id, project) in &mut self.projects {
            if matches(id, project) {
                affected.extend(project.refresh(false, documents, None));
            }
        }
        if !affected.is_empty() {
            self.reconcile(documents, &mut affected, true);
        }
        affected
    }

    pub fn refresh_reference_projects(
        &mut self,
        declaration: &str,
        documents: &Documents,
    ) -> Affected {
        let mut affected = Affected::new();
        // The selected workspace already resolved the declaration for this request.
        for (&id, project) in &mut self.projects {
            let Some(workspace) = project.workspace.as_deref() else {
                continue;
            };
            if Some(id) == self.selected {
                continue;
            }
            let snapshot = SourceSnapshot::read(&workspace.anchor, documents);
            if project.contains(declaration) || snapshot.source_uris().any(|uri| uri == declaration)
            {
                affected.extend(project.refresh_snapshot(&snapshot, false, documents, None));
            }
        }
        if !affected.is_empty() {
            self.reconcile(documents, &mut affected, true);
        }
        affected
    }

    fn reconcile(&mut self, documents: &Documents, affected: &mut Affected, keep_selected: bool) {
        let uncovered: Vec<_> = affected
            .iter()
            .filter(|uri| {
                documents.contains_key(*uri)
                    && !self
                        .owners
                        .get(*uri)
                        .and_then(|id| self.projects.get(id))
                        .is_some_and(|project| project.contains(uri))
            })
            .cloned()
            .collect();
        for uri in uncovered {
            self.owners.remove(&uri);
            let id = self.find(&uri).or_else(|| {
                let workspace = Workspace::load_live(&uri, documents)?;
                let id = self.insert(workspace, documents);
                affected.extend(self.projects[&id].affected_files(documents));
                Some(id)
            });
            if let Some(id) = id {
                self.owners.insert(uri, id);
            }
        }
        self.retire_unused(documents, affected, keep_selected);
    }

    fn retire_unused(
        &mut self,
        documents: &Documents,
        affected: &mut Affected,
        keep_selected: bool,
    ) {
        let owned: HashSet<_> = self.owners.values().copied().collect();
        let selected = self.selected;
        self.projects.retain(|id, project| {
            let keep = project.workspace.is_some()
                && (owned.contains(id) || keep_selected && selected == Some(*id));
            if !keep {
                affected.extend(project.affected_files(documents));
                project.background.cancel_incremental();
            }
            keep
        });
        if !self
            .selected
            .is_some_and(|id| self.projects.contains_key(&id))
        {
            self.selected = self.projects.keys().next_back().copied();
        }
    }

    pub fn watched_files_changed(&mut self, changes: &[FileChange<'_>]) {
        let now = Instant::now();
        for project in self.projects.values_mut() {
            if project.watches(changes) {
                project.mark_disk_dirty(now);
            }
        }
    }

    fn schedule_shared_changes(
        &mut self,
        paths: &BTreeSet<PathBuf>,
        documents: &Documents,
        refreshed: impl Fn(ProjectId) -> bool,
    ) {
        if paths.is_empty() {
            return;
        }
        // A peer can already have newer inputs. Confirm its snapshot before
        // queuing work so two overlapping projects do not keep waking each other.
        let now = Instant::now();
        for (&id, project) in &mut self.projects {
            if !refreshed(id) && !project.dirty && project.inputs_changed(paths, documents) {
                project.mark_disk_dirty(now);
            }
        }
    }

    pub fn next_check(&self) -> Option<(Instant, ProjectId)> {
        if self.running.is_some() {
            return None;
        }
        self.projects
            .iter()
            .filter_map(|(&id, project)| Some((project.background.deadline()?, id)))
            .min()
    }

    pub fn start(
        &mut self,
        id: ProjectId,
        events: &SyncSender<Event>,
        documents: &Arc<Documents>,
    ) -> io::Result<()> {
        let project = self.projects.get_mut(&id).expect("scheduled project");
        let workspace = project.workspace.as_deref().expect("scheduled workspace");
        project.background.start(id, events, workspace, documents)?;
        self.running = Some(id);
        Ok(())
    }

    pub fn finish(
        &mut self,
        id: ProjectId,
        completed: Completed,
        ready: bool,
        documents: &Documents,
    ) -> Affected {
        let running = self.running.take();
        debug_assert_eq!(running, Some(id));
        let observe_shared = self.projects.len() > 1;
        let Some(project) = self.projects.get_mut(&id) else {
            return Affected::new();
        };
        let Some(previous) = project.workspace.as_deref() else {
            return Affected::new();
        };
        let mut observed = BTreeSet::new();
        let finished = project.background.finish(completed, ready, |checked| {
            let changes = observe_shared.then_some(&mut observed);
            verify_completed_inputs(checked, previous, documents, changes)
        });
        let mut affected = match finished {
            Finished::Ready(workspace) => Some(project.install_checked(workspace, documents)),
            Finished::InputsChanged => {
                project.mark_disk_dirty(Instant::now());
                None
            }
            Finished::Superseded => return Affected::new(),
        };
        self.schedule_shared_changes(&observed, documents, |peer| peer == id);
        if let Some(affected) = &mut affected {
            self.reconcile(documents, affected, true);
        }
        affected.unwrap_or_default()
    }

    pub fn waiting_for(&self, uri: &str) -> bool {
        self.projects
            .values()
            .any(|project| project.dirty && project.contains(uri))
    }

    pub fn waiting_for_idle(&self, uri: &str) -> bool {
        self.projects.iter().any(|(&id, project)| {
            project.background.check_pending()
                && project.workspace.as_ref().is_some_and(|workspace| {
                    workspace.needs_idle_check() && workspace.file(uri).is_some()
                })
                && self.owners.values().any(|&owner| owner == id)
        })
    }

    pub fn analyses<'a>(&'a self, uri: &'a str) -> impl Iterator<Item = (&'a Workspace, FileId)> {
        self.workspaces()
            .filter_map(move |workspace| Some((workspace, workspace.file(uri)?)))
    }

    pub fn workspaces(&self) -> impl Iterator<Item = &Workspace> {
        self.projects
            .values()
            .filter_map(|project| project.workspace.as_deref())
    }

    pub fn open_workspaces(&self) -> impl Iterator<Item = &Workspace> {
        let owners: BTreeSet<_> = self.owners.values().copied().collect();
        owners
            .into_iter()
            .filter_map(|id| self.projects.get(&id)?.workspace.as_deref())
    }
}

fn watches_paths(workspace: &Workspace, paths: &BTreeSet<PathBuf>) -> bool {
    paths
        .iter()
        .any(|path| workspace.watches_disk_path(path, true))
}

fn verify_completed_inputs(
    checked: Option<&Workspace>,
    previous: &Workspace,
    documents: &Documents,
    observed: Option<&mut BTreeSet<PathBuf>>,
) -> bool {
    // Files outside the client's watch roots can change during the check.
    // Read the latest inputs before the event loop installs the result.
    let snapshot = SourceSnapshot::read(&previous.anchor, documents);
    let current = match checked {
        Some(workspace) => snapshot.matches(workspace, documents),
        None => snapshot
            .inputs(documents, Some(&previous.input_cache))
            .is_none(),
    };
    if let Some(observed) = observed {
        if !snapshot.matches(previous, documents) {
            observed.extend(snapshot.changed_paths(previous));
        }
        if !current && let Some(checked) = checked {
            observed.extend(snapshot.changed_paths(checked));
        }
    }
    current
}

impl Project {
    fn mark_disk_dirty(&mut self, now: Instant) {
        self.dirty = true;
        self.background.files_changed(now);
    }

    fn contains(&self, uri: &str) -> bool {
        self.workspace
            .as_ref()
            .is_some_and(|workspace| workspace.file(uri).is_some())
    }

    fn accepts_new_source(&self, path: &Path) -> bool {
        self.workspace
            .as_ref()
            .is_some_and(|workspace| workspace.accepts_new_source(path))
    }

    fn affected_files<'a>(&'a self, documents: &'a Documents) -> impl Iterator<Item = String> + 'a {
        let opened = documents
            .keys()
            .filter(move |uri| self.contains(uri))
            .map(String::as_str);
        let mut reported = HashSet::new();
        let closed = self
            .workspace
            .iter()
            .flat_map(|workspace| workspace.diagnostic_uris())
            .filter(move |uri| !documents.contains_key(*uri) && reported.insert(*uri));
        opened.chain(closed).map(str::to_owned)
    }

    fn install(&mut self, workspace: Option<Box<Workspace>>, edited: bool) {
        self.background
            .workspace_changed(workspace.as_deref(), self.dirty && !edited);
        self.workspace = workspace;
        self.dirty = false;
    }

    fn install_checked(
        &mut self,
        mut workspace: Option<Box<Workspace>>,
        documents: &Documents,
    ) -> Affected {
        if !self.dirty
            && let (Some(current), Some(previous)) = (&mut workspace, &mut self.workspace)
        {
            current.carry_edit_baselines(previous);
        }
        let mut affected: Affected = self.affected_files(documents).collect();
        self.workspace = workspace;
        self.dirty = false;
        affected.extend(self.affected_files(documents));
        affected
    }

    fn inputs_changed(&self, paths: &BTreeSet<PathBuf>, documents: &Documents) -> bool {
        let Some(workspace) = self.workspace.as_deref() else {
            return false;
        };
        watches_paths(workspace, paths)
            && !SourceSnapshot::read(&workspace.anchor, documents).matches(workspace, documents)
    }

    fn refresh(
        &mut self,
        edited: bool,
        documents: &Documents,
        observed: Option<&mut BTreeSet<PathBuf>>,
    ) -> Affected {
        let Some(workspace) = self.workspace.as_deref() else {
            return Affected::new();
        };
        let snapshot = SourceSnapshot::read(&workspace.anchor, documents);
        self.refresh_snapshot(&snapshot, edited, documents, observed)
    }

    fn refresh_snapshot(
        &mut self,
        snapshot: &SourceSnapshot,
        edited: bool,
        documents: &Documents,
        observed: Option<&mut BTreeSet<PathBuf>>,
    ) -> Affected {
        let workspace = self.workspace.as_deref().expect("active project workspace");
        if snapshot.matches(workspace, documents) {
            if self.dirty {
                self.background.workspace_changed(Some(workspace), !edited);
                self.dirty = false;
            }
            return if edited {
                self.affected_files(documents).collect()
            } else {
                Affected::new()
            };
        }
        if let Some(observed) = observed {
            observed.extend(snapshot.changed_paths(workspace));
        }
        self.rebuild_snapshot(snapshot, edited, documents)
    }

    fn rebuild_snapshot(
        &mut self,
        snapshot: &SourceSnapshot,
        edited: bool,
        documents: &Documents,
    ) -> Affected {
        let mut affected: Affected = self.affected_files(documents).collect();
        self.background.cancel_incremental();
        let previous = self.workspace.take();
        // Disk refreshes in small projects publish complete diagnostics synchronously.
        let preview = edited
            || previous
                .as_ref()
                .is_some_and(|workspace| !workspace.checks_small_workspace());
        let workspace = if preview {
            Workspace::update(snapshot, documents, previous)
        } else {
            let cache = previous.map(|workspace| workspace.input_cache);
            snapshot.check(documents, cache.as_deref())
        };
        self.install(workspace, edited);
        affected.extend(self.affected_files(documents));
        affected
    }

    fn watches(&self, changes: &[FileChange<'_>]) -> bool {
        let Some(workspace) = self.workspace.as_deref() else {
            return false;
        };
        let mut seen = HashSet::new();
        changes.iter().any(|change| {
            if !change.affects(|path, discover| workspace.watches_disk_path(path, discover)) {
                return false;
            }
            self.dirty
                || !change.modified
                || change.uri.is_none_or(|uri| {
                    seen.insert(uri) && !workspace.source_matches_disk(uri, change.path.as_deref())
                })
        })
    }
}
