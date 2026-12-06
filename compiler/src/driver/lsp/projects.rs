use super::{
    Document, Event, FileId,
    incremental::{Background, Completed},
    workspace::{SourceSnapshot, Workspace, path_from_uri, watched_path_from_uri},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    io,
    path::{Path, PathBuf},
    sync::{Arc, mpsc::SyncSender},
    time::Instant,
};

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

    pub fn replace_selected(
        &mut self,
        workspace: Option<Box<Workspace>>,
        documents: &Documents,
    ) -> Affected {
        let mut affected = Affected::new();
        if let Some(project) = self.selected.and_then(|id| self.projects.get_mut(&id)) {
            affected.extend(project.affected_files(documents));
            project.install(workspace);
            affected.extend(project.affected_files(documents));
        } else if let Some(workspace) = workspace {
            let id = self.insert(workspace);
            affected.extend(self.projects[&id].affected_files(documents));
            self.selected = Some(id);
        }
        self.reconcile(documents, &mut affected, true);
        affected
    }

    fn insert(&mut self, workspace: Box<Workspace>) -> ProjectId {
        self.next_id += 1;
        let id = self.next_id;
        let mut project = Project {
            workspace: None,
            dirty: false,
            background: Background::default(),
        };
        project.install(Some(workspace));
        self.projects.insert(id, project);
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
        self.refresh_source(uri, true, path.as_deref(), documents)
    }

    pub fn refresh(&mut self, uri: &str, edited: bool, documents: &Documents) -> Affected {
        self.refresh_source(uri, edited, None, documents)
    }

    fn refresh_source(
        &mut self,
        uri: &str,
        edited: bool,
        new_source: Option<&Path>,
        documents: &Documents,
    ) -> Affected {
        let mut affected = Affected::new();
        for project in self.projects.values_mut().filter(|project| {
            project.contains(uri)
                || new_source.is_some_and(|path| {
                    project
                        .workspace
                        .as_ref()
                        .is_some_and(|workspace| workspace.accepts_new_source(path))
                })
        }) {
            affected.extend(project.refresh(edited, documents));
        }
        if documents.contains_key(uri) && !self.owners.contains_key(uri) {
            affected.insert(uri.to_owned());
        }
        if !affected.is_empty() {
            self.reconcile(documents, &mut affected, false);
        }
        if edited && let Some(id) = self.find(uri) {
            self.selected = Some(id);
        }
        affected
    }

    pub fn refresh_dirty(&mut self, documents: &Documents) -> Affected {
        let mut affected = Affected::new();
        for project in self.projects.values_mut().filter(|project| project.dirty) {
            affected.extend(project.refresh(false, documents));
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
                affected.extend(project.refresh_snapshot(&snapshot, false, documents));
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
                let id = self.insert(workspace);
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
        for project in self.projects.values_mut() {
            if project.watches(changes) {
                project.dirty = true;
                project.background.files_changed();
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
        let Some(project) = self.projects.get_mut(&id) else {
            return Affected::new();
        };
        let Some(mut workspace) = project.background.finish(completed, ready) else {
            return Affected::new();
        };
        if let Some(current) = &mut workspace
            && !current.checked
            && !project.dirty
        {
            current.reused = project.workspace.as_mut().and_then(|old| old.reused.take());
        }
        let mut affected: Affected = project.affected_files(documents).collect();
        project.workspace = workspace;
        project.dirty = false;
        affected.extend(project.affected_files(documents));
        self.reconcile(documents, &mut affected, true);
        affected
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

impl Project {
    fn contains(&self, uri: &str) -> bool {
        self.workspace
            .as_ref()
            .is_some_and(|workspace| workspace.file(uri).is_some())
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

    fn install(&mut self, workspace: Option<Box<Workspace>>) {
        self.background.workspace_changed(workspace.as_deref());
        self.workspace = workspace;
        self.dirty = false;
    }

    fn refresh(&mut self, edited: bool, documents: &Documents) -> Affected {
        let Some(workspace) = self.workspace.as_deref() else {
            return Affected::new();
        };
        let snapshot = SourceSnapshot::read(&workspace.anchor, documents);
        self.refresh_snapshot(&snapshot, edited, documents)
    }

    fn refresh_snapshot(
        &mut self,
        snapshot: &SourceSnapshot,
        edited: bool,
        documents: &Documents,
    ) -> Affected {
        let workspace = self.workspace.as_deref().expect("active project workspace");
        if snapshot.matches(workspace, documents) {
            if self.dirty {
                self.background.workspace_changed(Some(workspace));
                self.dirty = false;
            }
            return if edited {
                self.affected_files(documents).collect()
            } else {
                Affected::new()
            };
        }

        let mut affected: Affected = self.affected_files(documents).collect();
        self.background.cancel_incremental();
        let workspace = if edited {
            Workspace::update(snapshot, documents, self.workspace.take())
        } else {
            self.workspace = None;
            snapshot.check(documents)
        };
        self.install(workspace);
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
