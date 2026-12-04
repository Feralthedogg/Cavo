use super::{Fixture, LspFixture, fixture_uri};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    process::{Child, Stdio},
    sync::mpsc::{self, Receiver},
    sync::{Mutex, MutexGuard},
    thread,
    time::Duration,
};

static IDLE_FIXTURE: Mutex<()> = Mutex::new(());

const SOURCE: &str = "
import std::time;
i32 unrelated() { return 4; }
u64 neutral() { return 0; }
u64 clock() { return time::Instant::now().as_nanos(); }
u64 leaf() { return neutral(); }
u64 relay() { return leaf(); }
@pure u64 effect_caller() { return relay(); }
&'a i32 choose<'a>(&'a i32 a, &'a i32 b) { return a; }
i32 borrow_caller() {
    i32 a = 1;
    i32 b = 2;
    auto selected = choose(&a, &b);
    b = 3;
    return *selected;
}
";

const MEMORY_SOURCE: &str = "
import std::ptr;
import std::time;
i32 unrelated() { return 4; }
void quiet() {}
void impure() { time::Instant::now(); }
void memory_leaf() { while (false) {} quiet(); }
i32 raw_caller() {
    i32 value = 7;
    auto address = ptr::as_ptr(&value);
    memory_leaf();
    contract { return ptr::read(address); }
}
";

const TASK_SOURCE: &str = "
import std::time;
import std::sync;
void quiet() {}
void sleeping() { time::sleep_until(time::Deadline::at(time::Instant::now())); }
void switch_park() { while (false) {} quiet(); }
void activate_tasks() { scope {} }
i32 guarded(&sync::Mutex<i32> gate) {
    auto held = gate.lock();
    switch_park();
    return *held.get();
}
";

#[test]
fn lsp_definition_refreshes_an_unopened_dependency_without_a_file_event() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n @effects(pure, bounded) pub i32 value() { return 7; }\n";
    for (name, text) in [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\ndep = { path = \"../lib\" }\n",
        ),
        ("app/src/main.cavo", main),
        (
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        ),
        ("lib/src/math.cavo", library),
    ] {
        let path = fixture.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let main_uri = fixture_uri(&fixture.0.join("app/src/main.cavo"));
    let dependency = fixture.0.join("lib/src/math.cavo");
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&main_uri, main);
    assert_eq!(editor.diagnostics(1), "[]");

    let query = |editor: &mut Editor, id, line| {
        editor.send(&format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{main_uri}"}},"position":{{"line":1,"character":26}}}}}}"#));
        loop {
            let reply = editor.reply();
            if reply.contains(&format!(r#""id":{id},"result""#)) {
                assert!(reply.contains(&dependency_uri), "{reply}");
                assert!(
                    reply.contains(&format!(r#""line":{line},"character""#)),
                    "{reply}"
                );
                break;
            }
        }
    };
    query(&mut editor, 2, 1);
    // Replace one byte. A length check alone cannot detect the line move.
    fs::write(&dependency, library.replacen("\n @", "\n\n@", 1)).unwrap();
    query(&mut editor, 3, 2);
    editor.open(&dependency_uri, &format!("\n\n{library}"));
    query(&mut editor, 4, 3);
}

#[test]
fn lsp_idle_matches_full_borrow_and_effect_diagnostics_after_edits() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let borrow = SOURCE.replace("{ return a; }", "{\n    return b; }");
    let borrow_diagnostic = check_revision(&fixture, &mut editor, &uri, 2, &borrow);
    assert!(
        borrow_diagnostic.contains("E-BORROW-CONFLICT"),
        "{borrow_diagnostic}"
    );
    assert!(
        borrow_diagnostic.contains("borrow may be used later here"),
        "{borrow_diagnostic}"
    );

    // Editing an earlier body moves an existing borrow diagnostic and its
    // related locations while adding effects propagated to another caller.
    let effect = borrow.replace("{ return neutral(); }", "{\n    return clock(); }");
    let current = check_revision(&fixture, &mut editor, &uri, 3, &effect);
    assert!(
        current.contains("E-EFFECT-REFINE") && current.contains("E-BORROW-CONFLICT"),
        "{current}"
    );
    assert_ne!(current, borrow_diagnostic);
    assert_eq!(
        check_revision(&fixture, &mut editor, &uri, 4, &borrow),
        borrow_diagnostic
    );
    assert_eq!(check_revision(&fixture, &mut editor, &uri, 5, SOURCE), "[]");

    let signature = effect.replace("i32 unrelated()", "u32 unrelated()");
    editor.edit(&uri, 6, &signature);
    assert_eq!(editor.diagnostics(6), "[]");
    assert_eq!(
        editor.diagnostics(6),
        cold_diagnostics(&fixture, &uri, &signature)
    );
    let trace = editor.trace("mir-cache", "state=");
    assert!(!trace.contains("state=hit"), "{trace}");
}

fn check_revision(
    fixture: &Fixture,
    editor: &mut Editor,
    uri: &str,
    version: u32,
    text: &str,
) -> String {
    editor.edit(uri, version, text);
    assert_eq!(editor.diagnostics(version), "[]");
    let actual = editor.diagnostics(version);
    let trace = editor.trace("mir-cache", "state=");
    assert!(trace.contains("state=hit"), "{trace}");
    assert!(count(&trace, "reused=") > 1, "{trace}");
    assert!((1..7).contains(&count(&trace, "loans=")), "{trace}");
    assert_eq!(count(&trace, "effect_scans="), 1, "{trace}");
    assert_eq!(actual, cold_diagnostics(fixture, uri, text));
    actual
}

fn cold_diagnostics(fixture: &Fixture, uri: &str, text: &str) -> String {
    let mut cold = Editor::launch(fixture, true);
    cold.open(uri, text);
    assert_eq!(cold.diagnostics(1), "[]");
    cold.diagnostics(1)
}

#[test]
fn lsp_idle_rechecks_contract_callers_and_projects_retained_diagnostics() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, MEMORY_SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let impure = MEMORY_SOURCE.replace("while (false) {} quiet();", "while (false) {} impure();");
    let (diagnostic, tail) = recheck(&fixture, &mut editor, &uri, 2, &impure);
    assert!(diagnostic.contains("E-CONTRACT-003"), "{diagnostic}");
    assert_eq!(count(&tail, "contract_checks="), 2, "{tail}");

    let shifted = impure.replace("return 4;", "\n    return 5;");
    let (current, tail) = recheck(&fixture, &mut editor, &uri, 3, &shifted);
    assert!(
        current.contains("E-CONTRACT-003") && current != diagnostic,
        "{current}"
    );
    assert_eq!(count(&tail, "contract_checks="), 1, "{tail}");
}

#[test]
fn lsp_idle_rechecks_task_frames_when_a_callee_starts_parking() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, TASK_SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let parks = TASK_SOURCE.replace("while (false) {} quiet();", "while (false) {} sleeping();");
    let (diagnostic, tail) = recheck(&fixture, &mut editor, &uri, 2, &parks);
    assert!(
        diagnostic.contains("E-TASK-LIVE") && diagnostic.contains("SuspendSafe"),
        "{diagnostic}"
    );
    assert_eq!(count(&tail, "task_checks="), 2, "{tail}");
    let restored = TASK_SOURCE.replace(
        "while (false) {} quiet();",
        "while (false) {} quiet(); /* restored */",
    );
    assert_eq!(recheck(&fixture, &mut editor, &uri, 3, &restored).0, "[]");
}

fn recheck(
    fixture: &Fixture,
    editor: &mut Editor,
    uri: &str,
    version: u32,
    text: &str,
) -> (String, String) {
    editor.edit(uri, version, text);
    assert_eq!(editor.diagnostics(version), "[]");
    let actual = editor.diagnostics(version);
    let mir = editor.trace("mir-lower-validate", "lowered=");
    assert_eq!(count(&mir, "lowered="), 1, "{mir}");
    assert_eq!(count(&mir, "validated="), 1, "{mir}");
    let trace = editor.trace("mir-cache", "state=");
    assert!(trace.contains("state=hit"), "{trace}");
    let tail = editor.trace("mir-tail", "contract_checks=");
    assert_eq!(actual, cold_diagnostics(fixture, uri, text));
    (actual, tail)
}

fn count(trace: &str, key: &str) -> usize {
    trace
        .split_whitespace()
        .find_map(|word| word.strip_prefix(key))
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn lsp_idle_job_cannot_publish_over_a_newer_revision() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    let old = MEMORY_SOURCE.replace("while (false) {} quiet();", "while (false) {} impure();");
    editor.open(&uri, &old);
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-start", "revision=");
    editor.edit(&uri, 2, &format!("{MEMORY_SOURCE}\n$"));
    assert!(editor.diagnostics(2).contains("E-LEX-001"));
    editor.trace("idle-finish", "published=false");
    editor.send(
        r#"{"jsonrpc":"2.0","id":7,"method":"workspace/symbol","params":{"query":"unrelated"}}"#,
    );
    let reply = editor.reply();
    assert!(
        reply.contains(r#""id":7"#),
        "unexpected publication after revision 2: {reply}"
    );

    editor.edit(&uri, 3, MEMORY_SOURCE);
    assert_eq!(editor.diagnostics(3), "[]");
    assert_eq!(editor.diagnostics(3), "[]");
    assert!(editor.trace("mir-cache", "state=").contains("state=hit"));
}

fn project() -> (MutexGuard<'static, ()>, Fixture, String) {
    // Each oracle launches a full compiler beside the incremental server.
    // Keep these fixtures from competing for the diagnostic timeout on CI.
    let exclusive = IDLE_FIXTURE
        .lock()
        .unwrap_or_else(|error| error.into_inner());
    let fixture = Fixture::new();
    let mut sources = vec!["main.cavo".to_owned()];
    fs::write(fixture.0.join("main.cavo"), SOURCE).unwrap();
    // Exercise the real background path without importing an unrelated heavy
    // standard module into the diagnostic fixture.
    for i in 0..16 {
        let name = format!("module_{i}.cavo");
        fs::write(fixture.0.join(&name), format!("module fixture_{i};")).unwrap();
        sources.push(name);
    }
    fs::write(fixture.0.join("Cavo.toml"),
        format!("[package]\nname = \"idle\"\nversion = \"0.1.0\"\nedition = \"0.1\"\nsources = {sources:?}\n")
    ).unwrap();
    let uri = fixture_uri(&fixture.0.join("main.cavo"));
    (exclusive, fixture, uri)
}

struct Editor {
    child: Child,
    output: Receiver<String>,
    stderr: Receiver<String>,
}

impl Editor {
    fn new(fixture: &Fixture) -> Self {
        Self::launch(fixture, false)
    }

    fn launch(fixture: &Fixture, full: bool) -> Self {
        let mut command = fixture.command();
        if full {
            command.env("CAVO_LSP_FULL_MIR", "1");
        } else {
            command.env_remove("CAVO_LSP_FULL_MIR");
        }
        let mut child = command
            .args(["lsp", "--stdio"])
            .env("CAVO_LSP_TRACE", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let stderr = BufReader::new(child.stderr.take().unwrap());
        let output = collect(move || frame(&mut stdout));
        let mut lines = stderr.lines();
        let stderr = collect(move || lines.next().map(Result::unwrap));
        let mut editor = Self {
            child,
            output,
            stderr,
        };
        editor.send(r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#);
        assert!(editor.reply().contains(r#""id":1"#));
        editor
    }

    fn send(&mut self, json: &str) {
        let input = self.child.stdin.as_mut().unwrap();
        write!(input, "Content-Length: {}\r\n\r\n{json}", json.len()).unwrap();
    }

    fn open(&mut self, uri: &str, text: &str) {
        self.send(&format!(r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","version":1,"text":{}}}}}}}"#,
            LspFixture::source(text)));
    }

    fn edit(&mut self, uri: &str, version: u32, text: &str) {
        self.send(&format!(r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":{version}}},"contentChanges":[{{"text":{}}}]}}}}"#,
            LspFixture::source(text)));
    }

    fn reply(&self) -> String {
        self.output.recv_timeout(Duration::from_secs(20)).unwrap()
    }

    fn diagnostics(&self, version: u32) -> String {
        let reply = self.reply();
        assert!(
            reply.contains(&format!(r#""version":{version},"diagnostics":"#)),
            "{reply}"
        );
        reply
            .split_once(r#""diagnostics":"#)
            .unwrap()
            .1
            .strip_suffix("}}")
            .unwrap()
            .to_owned()
    }

    fn trace(&self, marker: &str, value: &str) -> String {
        loop {
            let line = self.stderr.recv_timeout(Duration::from_secs(20)).unwrap();
            if line.contains(marker) && line.contains(value) {
                return line;
            }
        }
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        self.child.stdin.take();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn collect(mut next: impl FnMut() -> Option<String> + Send + 'static) -> Receiver<String> {
    let (send, receive) = mpsc::channel();
    thread::spawn(move || {
        while let Some(value) = next() {
            if send.send(value).is_err() {
                break;
            }
        }
    });
    receive
}

fn frame(input: &mut impl BufRead) -> Option<String> {
    let mut header = String::new();
    if input.read_line(&mut header).ok()? == 0 {
        return None;
    }
    let size: usize = header
        .strip_prefix("Content-Length: ")?
        .trim()
        .parse()
        .ok()?;
    header.clear();
    input.read_line(&mut header).ok()?;
    assert_eq!(header, "\r\n");
    let mut bytes = vec![0; size];
    input.read_exact(&mut bytes).ok()?;
    String::from_utf8(bytes).ok()
}
