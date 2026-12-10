use super::*;
use std::{
    fs,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    time::Duration,
};

const MAIN: &str = concat!(
    "module worker;\n",
    "@pure u64 caller() { return leaf(); }\n",
    "i32 main() { return 0; }\n",
);

const LIBRARY: &str = concat!(
    "module worker;\nimport std::time;\n",
    "u64 quiet() { return 0; }\n",
    "u64 clock() { return time::Instant::now().as_nanos(); }\n",
    "u64 leaf() { return quiet(); }\n",
);

struct Fixture(PathBuf);

impl Fixture {
    fn directory() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let path = root.join(format!(
            "lsp-finish-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn new() -> Self {
        let fixture = Self::directory();
        let mut sources = vec!["main.cavo".to_owned(), "library.cavo".to_owned()];
        for index in 0..16 {
            let name = format!("module_{index}.cavo");
            fs::write(fixture.0.join(&name), format!("module module_{index};")).unwrap();
            sources.push(name);
        }
        fs::write(
            fixture.0.join("Cavo.toml"),
            format!(
                "[package]\nname = \"idle_inputs\"\nversion = \"0.1.0\"\nsources = {sources:?}\n"
            ),
        )
        .unwrap();
        fs::write(fixture.0.join("main.cavo"), MAIN).unwrap();
        fs::write(fixture.0.join("library.cavo"), LIBRARY).unwrap();
        fixture
    }

    fn open_document(&self) -> (String, Arc<Documents>) {
        let snapshot = SourceSnapshot::read_folder(&self.0, &Documents::new()).unwrap();
        let uri = snapshot
            .source_uris()
            .find(|uri| uri.ends_with("/main.cavo"))
            .unwrap()
            .to_owned();
        let document = Document {
            source: Arc::new(MAIN.into()),
            version: 1,
        };
        let documents = Arc::new(Documents::from([(uri.clone(), document)]));
        (uri, documents)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn complete_check(projects: &mut Projects, documents: &Arc<Documents>) -> (ProjectId, Completed) {
    let (_, id) = projects.next_check().expect("pending idle check");
    let (sender, receiver) = mpsc::sync_channel(1);
    projects.start(id, &sender, documents).unwrap();
    let Event::Checked(project, completed) =
        receiver.recv_timeout(Duration::from_secs(20)).unwrap()
    else {
        panic!("expected an idle result");
    };
    assert_eq!(project, id);
    (id, *completed)
}

#[test]
fn lsp_retries_when_closed_input_changes_before_publication() {
    let fixture = Fixture::new();
    let (uri, documents) = fixture.open_document();
    let mut projects = Projects::default();
    assert!(projects.open(&uri, &documents).contains(&uri));
    let (id, completed) = complete_check(&mut projects, &documents);

    let path = fixture.0.join("library.cavo");
    let changed = LIBRARY.replace("return quiet()", "return clock()");
    assert_eq!(changed.len(), LIBRARY.len());
    rewrite_preserving_mtime(&path, &changed);

    assert!(projects.finish(id, completed, true, &documents).is_empty());
    assert!(projects.waiting_for(&uri));
    let (id, completed) = complete_check(&mut projects, &documents);
    assert!(
        projects
            .finish(id, completed, true, &documents)
            .contains(&uri)
    );
    assert!(!projects.waiting_for(&uri));
    assert!(
        projects
            .workspace()
            .unwrap()
            .compilation
            .diagnostics
            .iter()
            .any(|diagnostic| { diagnostic.code == "E-EFFECT-REFINE" })
    );
}

fn rewrite_preserving_mtime(path: &Path, source: &str) {
    use std::io::Write as _;
    let modified = fs::metadata(path).unwrap().modified().unwrap();
    let mut file = fs::File::create(path).unwrap();
    file.write_all(source.as_bytes()).unwrap();
    file.set_times(fs::FileTimes::new().set_modified(modified))
        .unwrap();
}

const SHARED_MAIN: &str = "module app; import dep::math; i32 main() { return math::value(); }";
const SHARED_LIBRARY: &str = "module math; @effects() @bounded pub i32 value() { return 7; }";

struct SharedProjects {
    fixture: Fixture,
    app: String,
    other: String,
    unrelated: String,
    documents: Arc<Documents>,
}

impl SharedProjects {
    fn new() -> Self {
        let fixture = Fixture::directory();
        let _ = package(&fixture, "lib", "", SHARED_LIBRARY);
        for index in 0..16 {
            fs::write(
                fixture.0.join(format!("lib/src/module_{index}.cavo")),
                format!("module module_{index};"),
            )
            .unwrap();
        }
        let dependency = "[dependencies]\ndep = { path = \"../lib\" }\n";
        let (app, app_document) = package(&fixture, "app", dependency, SHARED_MAIN);
        let (other, other_document) = package(&fixture, "other", dependency, SHARED_MAIN);
        let (unrelated, unrelated_document) =
            package(&fixture, "unrelated", "", "i32 main() { return 0; }");
        let documents = Arc::new(Documents::from([
            (app.clone(), app_document),
            (other.clone(), other_document),
            (unrelated.clone(), unrelated_document),
        ]));
        Self {
            fixture,
            app,
            other,
            unrelated,
            documents,
        }
    }

    fn alter_library(&self) {
        let path = self.fixture.0.join("lib/src/main.cavo");
        let changed = SHARED_LIBRARY.replace("i32 value()", "u32 value()");
        assert_eq!(changed.len(), SHARED_LIBRARY.len());
        rewrite_preserving_mtime(&path, &changed);
    }

    fn open_other(&self) -> Projects {
        let mut projects = Projects::default();
        projects.open(&self.unrelated, &self.documents);
        projects.open(&self.other, &self.documents);
        let (id, completed) = complete_check(&mut projects, &self.documents);
        assert!(
            projects
                .finish(id, completed, true, &self.documents)
                .contains(&self.other)
        );
        assert!(projects.next_check().is_none());
        projects
    }

    fn assert_both_rechecked(&self, mut projects: Projects) {
        assert!(projects.waiting_for(&self.other));
        assert!(!projects.waiting_for(&self.unrelated));
        for _ in 0..2 {
            if projects.next_check().is_none() {
                break;
            }
            let (id, completed) = complete_check(&mut projects, &self.documents);
            assert!(
                !projects
                    .finish(id, completed, true, &self.documents)
                    .contains(&self.unrelated)
            );
        }
        assert!(projects.next_check().is_none());
        for uri in [&self.app, &self.other] {
            assert!(!projects.waiting_for(uri));
            assert!(projects.analyses(uri).any(|(workspace, file)| {
                workspace.compilation.diagnostics.iter().any(|diagnostic| {
                    diagnostic.code == "E-TYPE-MISMATCH" && diagnostic.primary.file == file
                })
            }));
        }
    }
}

fn package(fixture: &Fixture, name: &str, dependencies: &str, source: &str) -> (String, Document) {
    let root = fixture.0.join(name);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cavo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n{dependencies}"),
    )
    .unwrap();
    fs::write(root.join("src/main.cavo"), source).unwrap();
    let snapshot = SourceSnapshot::read_folder(&root, &Documents::new()).unwrap();
    let uri = snapshot
        .source_uris()
        .find(|uri| uri.ends_with(&format!("/{name}/src/main.cavo")))
        .unwrap()
        .to_owned();
    let document = Document {
        source: Arc::new(source.into()),
        version: 1,
    };
    (uri, document)
}

#[test]
fn lsp_rechecks_peers_when_idle_results_have_stale_shared_inputs() {
    let fixture = SharedProjects::new();
    let mut projects = fixture.open_other();
    projects.open(&fixture.app, &fixture.documents);
    let (id, completed) = complete_check(&mut projects, &fixture.documents);
    fixture.alter_library();
    assert!(
        projects
            .finish(id, completed, true, &fixture.documents)
            .is_empty()
    );
    assert!(projects.waiting_for(&fixture.app));
    fixture.assert_both_rechecked(projects);
}

#[test]
fn lsp_rechecks_peers_when_idle_check_reads_new_shared_inputs() {
    let fixture = SharedProjects::new();
    let mut projects = fixture.open_other();
    projects.open(&fixture.app, &fixture.documents);
    fixture.alter_library();
    let (id, completed) = complete_check(&mut projects, &fixture.documents);
    assert!(
        projects
            .finish(id, completed, true, &fixture.documents)
            .contains(&fixture.app)
    );
    fixture.assert_both_rechecked(projects);
}

#[test]
fn lsp_rechecks_peers_when_refresh_reads_new_shared_inputs() {
    let fixture = SharedProjects::new();
    let mut projects = fixture.open_other();
    projects.open(&fixture.app, &fixture.documents);
    let (id, completed) = complete_check(&mut projects, &fixture.documents);
    projects.finish(id, completed, true, &fixture.documents);
    fixture.alter_library();
    assert!(
        projects
            .refresh(&fixture.app, true, &fixture.documents)
            .contains(&fixture.app)
    );
    fixture.assert_both_rechecked(projects);
}

#[test]
fn lsp_rechecks_peers_when_an_opened_project_reads_new_shared_inputs() {
    let fixture = SharedProjects::new();
    let mut projects = fixture.open_other();
    fixture.alter_library();
    assert!(
        projects
            .open(&fixture.app, &fixture.documents)
            .contains(&fixture.app)
    );
    fixture.assert_both_rechecked(projects);
}
