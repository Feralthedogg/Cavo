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
    let library = format!(
        "module math; /* {} */\n @effects(pure, bounded) pub i32 value() {{ return 7; }}\n",
        "x".repeat(9_000)
    );
    let (main_uri, dependency) = dependency_project(&fixture, main, &library);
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
    // Replace one byte beyond the first read buffer without changing the file size.
    fs::write(&dependency, library.replacen("\n @", "\n\n@", 1)).unwrap();
    query(&mut editor, 3, 2);
    editor.open(&dependency_uri, &format!("\n\n{library}"));
    query(&mut editor, 4, 3);
}

#[test]
fn lsp_definition_finds_a_newly_resolved_dependency_symbol_without_a_file_event() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 other() { return 7; }\n";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert!(editor.diagnostics(1).contains("E-NAME-UNKNOWN"));
    let unresolved = editor.point(2, "definition", &uri, (1, 27), "");
    assert!(unresolved.contains(r#""result":null"#), "{unresolved}");

    // Same-size edits and dependencies outside the watched workspace are common.
    fs::write(&dependency, library.replace("other", "value")).unwrap();
    let found = editor.point(3, "definition", &uri, (1, 27), "");
    assert!(found.contains(&dependency_uri), "{found}");

    editor.open(&dependency_uri, library);
    let unresolved = editor.point(4, "definition", &uri, (1, 27), "");
    assert!(unresolved.contains(r#""result":null"#), "{unresolved}");
}

#[test]
fn lsp_definition_follows_a_dependency_path_edit_without_a_file_event() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (uri, original) = dependency_project(&fixture, main, library);
    write_fixture(
        &fixture,
        "alt/Cavo.toml",
        "[package]\nname = \"alt\"\nversion = \"0.1.0\"\n",
    );
    let alternate = write_fixture(&fixture, "alt/src/math.cavo", library);
    let manifest = fixture.0.join("app/Cavo.toml");

    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    let first = editor.point(2, "definition", &uri, (1, 26), "");
    assert_reference_line(&first, &fixture_uri(&original), 1);

    let changed = fs::read_to_string(&manifest)
        .unwrap()
        .replace("../lib", "../alt");
    rewrite_preserving_mtime(&manifest, &changed);
    let next = editor.point(3, "definition", &uri, (1, 26), "");
    assert_reference_line(&next, &fixture_uri(&alternate), 1);
}

#[test]
fn lsp_definition_tracks_rebinding_in_a_third_source() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { auto value = math::Value { n: 1 }; return value.read(); }\n";
    let alias = "module math; import alpha; pub type Value = alpha::Value;\n";
    let (uri, other, selection) = shared_dependency_project(&fixture, main, alias);
    // The caller only exists in the editor buffer.
    fs::write(fixture.0.join("app/src/main.cavo"), "").unwrap();
    for (module, result, value) in [("alpha", "i32", "self.n"), ("bravo", "bool", "true")] {
        write_fixture(
            &fixture,
            &format!("lib/src/{module}.cavo"),
            &format!(
                "module {module}; pub struct Value {{ pub i32 n; }}\nimpl Value {{ @effects() @bounded pub {result} read(&self) {{ return {value}; }} }}\n"
            ),
        );
    }
    let column = main.lines().nth(1).unwrap().rfind("read").unwrap();
    let mut editor = Editor::new(&fixture);
    for caller in [&uri, &other] {
        editor.open(caller, main);
        assert_eq!(editor.diagnostics_for(caller, 1), "[]");
    }
    let first = editor.point(2, "definition", &uri, (1, column), "");
    assert_reference_line(
        &first,
        &fixture_uri(&fixture.0.join("lib/src/alpha.cavo")),
        1,
    );

    rewrite_preserving_mtime(&selection, &alias.replace("alpha", "bravo"));
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":1,"character":{column}}}}}}}"#));
    for caller in [&uri, &other] {
        assert!(
            editor
                .diagnostics_for(caller, 1)
                .contains("E-TYPE-MISMATCH")
        );
    }
    let next = editor.response(3);
    assert_reference_line(
        &next,
        &fixture_uri(&fixture.0.join("lib/src/bravo.cavo")),
        1,
    );
}

fn rewrite_preserving_mtime(path: &std::path::Path, source: &str) {
    let before = fs::metadata(path).unwrap();
    assert_eq!(before.len(), source.len() as u64);
    fs::write(path, source).unwrap();
    let modified = before.modified().unwrap();
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(modified))
        .unwrap();
    assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), modified);
}

#[test]
fn lsp_completion_uses_the_latest_type_from_a_closed_dependency() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { auto item = math::make(); return item.older; }\n";
    let library = "module math;\npub struct Value { pub i32 older; }\npub Value make() { return Value { older: 7 }; }\n";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let position = (1, main.lines().nth(1).unwrap().find("older").unwrap());
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    let before = editor.point(2, "completion", &uri, position, "");
    assert!(before.contains(r#""label":"older""#), "{before}");

    rewrite_preserving_mtime(&dependency, &library.replace("older", "newer"));
    let after = editor.point(3, "completion", &uri, position, "");
    assert!(after.contains(r#""label":"newer""#), "{after}");
    assert!(!after.contains(r#""label":"older""#), "{after}");

    editor.open(&fixture_uri(&dependency), library);
    let overlay = editor.point(4, "completion", &uri, position, "");
    assert!(overlay.contains(r#""label":"older""#), "{overlay}");
    assert!(!overlay.contains(r#""label":"newer""#), "{overlay}");
}

#[test]
fn lsp_signature_help_follows_dependency_rebinding_in_the_manifest() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(7); }\n";
    let library = "module math;\npub i32 value(i32 width) { return width; }\n";
    let (uri, _) = dependency_project(&fixture, main, library);
    write_fixture(
        &fixture,
        "alt/Cavo.toml",
        "[package]\nname = \"alt\"\nversion = \"0.1.0\"\n",
    );
    write_fixture(
        &fixture,
        "alt/src/math.cavo",
        &library.replace("width", "count"),
    );
    let manifest = fixture.0.join("app/Cavo.toml");
    let position = (1, main.lines().nth(1).unwrap().find("(7").unwrap() + 1);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    let before = editor.point(2, "signatureHelp", &uri, position, "");
    assert!(before.contains("i32 value(i32 width)"), "{before}");

    let replacement = fs::read_to_string(&manifest)
        .unwrap()
        .replace("../lib", "../alt");
    rewrite_preserving_mtime(&manifest, &replacement);
    let after = editor.point(3, "signatureHelp", &uri, position, "");
    assert!(after.contains("i32 value(i32 count)"), "{after}");
}

#[test]
fn lsp_queries_a_closed_source_after_its_dependency_is_removed() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(7); }\n";
    let library = "module math;\npub i32 value(i32 width) { return width; }\ni32 example() { return value(6); }\n";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    let position = (2, library.lines().nth(2).unwrap().find("(6").unwrap() + 1);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    let before = editor.point(2, "signatureHelp", &dependency_uri, position, "");
    assert!(before.contains("i32 value(i32 width)"), "{before}");

    let manifest = fixture.0.join("app/Cavo.toml");
    let contents = fs::read_to_string(&manifest).unwrap();
    let (package, _) = contents.split_once("[dependencies]").unwrap();
    fs::write(&manifest, package).unwrap();
    let after = editor.point(3, "signatureHelp", &dependency_uri, position, "");
    assert!(after.contains("i32 value(i32 width)"), "{after}");
}

#[test]
fn lsp_definition_reads_an_unopened_request_source_before_resolving_its_target() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math; import values;\n@effects(pure, bounded) pub i32 value() { return values::first(); }\n";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let values = write_fixture(
        &fixture,
        "lib/src/values.cavo",
        "module values;\n@effects(pure, bounded) pub i32 first() { return 7; }\n@effects(pure, bounded) pub i32 other() { return 8; }\n",
    );
    let dependency_uri = fixture_uri(&dependency);
    let values_uri = fixture_uri(&values);
    let position = (1, library.lines().nth(1).unwrap().find("first").unwrap());
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");

    let first = editor.point(2, "definition", &dependency_uri, position, "");
    assert!(
        first.contains(&values_uri) && first.contains(r#""line":1,"#),
        "{first}"
    );
    fs::write(&dependency, library.replace("first", "other")).unwrap();
    let second = editor.point(3, "definition", &dependency_uri, position, "");
    assert!(
        second.contains(&values_uri) && second.contains(r#""line":2,"#),
        "{second}"
    );
}

#[test]
fn lsp_document_symbols_read_a_closed_dependency_and_republish_diagnostics() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (app, dependency) = dependency_project(&fixture, main, library);
    let uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    editor.open(&uri, library);
    for file in [&app, &uri] {
        assert_eq!(editor.diagnostics_for(file, 1), "[]");
    }
    editor.close(&uri);
    let closed = editor.reply();
    assert!(
        closed.contains(&format!(r#""uri":"{uri}","diagnostics":[]"#)),
        "{closed}"
    );
    // Wait for didClose to finish before changing the disk source.
    assert!(editor.symbols(2, "value").contains(r#""name":"value""#));

    fs::write(&dependency, library.replace("value", "fresh")).unwrap();
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/documentSymbol","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#));
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-UNKNOWN"));
    let symbols = editor.response(3);
    assert!(symbols.contains(r#""name":"fresh""#), "{symbols}");
    assert!(!symbols.contains(r#""name":"value""#), "{symbols}");
}

#[test]
fn lsp_watched_dependency_republishes_open_buffer_diagnostics() {
    let fixture = Fixture::new();
    let disk = "module app; import dep::math;\ni32 main() { return 0; }";
    let buffer = disk.replace("return 0;", "return math::value();");
    let valid = "module math;\n@effects() pub i32 value() { return 7; }\n";
    let invalid = valid.replace("pub i32 value", "pub u32 value");
    let (uri, dependency) = dependency_project(&fixture, disk, valid);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, &buffer);
    assert_eq!(editor.diagnostics(1), "[]");

    fs::write(&dependency, invalid).unwrap();
    editor.watched(&dependency_uri);
    let changed = editor.diagnostics(1);
    assert!(changed.contains("E-TYPE-MISMATCH"), "{changed}");
    editor.trace("idle-finish", "published=true");
    let hover = editor.point(2, "hover", &uri, (1, 26), "");
    assert!(hover.contains("u32"), "{hover}");

    fs::write(&dependency, valid).unwrap();
    editor.watched(&dependency_uri);
    editor
        .send(r#"{"jsonrpc":"2.0","id":3,"method":"workspace/symbol","params":{"query":"value"}}"#);
    assert_eq!(editor.diagnostics(1), "[]");
    assert!(editor.reply().contains(r#""id":3,"result""#));

    let manifest = fixture.0.join("app/Cavo.toml");
    let renamed = fs::read_to_string(&manifest)
        .unwrap()
        .replace("\ndep = ", "\nrenamed = ");
    fs::write(&manifest, renamed).unwrap();
    editor.save(&uri);
    let changed = editor.diagnostics(1);
    assert!(changed.contains("E-NAME-MODULE"), "{changed}");
}

#[test]
fn lsp_document_requests_refresh_only_related_dirty_projects() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects() pub i32 value() { return 7; }\n";
    let (app, dependency) = dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    write_fixture(
        &fixture,
        "worker/Cavo.toml",
        "[package]\nname = \"worker\"\nversion = \"0.1.0\"\n",
    );
    let worker_text = "module worker;\ni32 main() { return 42; }";
    let worker = fixture_uri(&write_fixture(
        &fixture,
        "worker/src/main.cavo",
        worker_text,
    ));
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    editor.open(&worker, worker_text);
    assert_eq!(editor.diagnostics_for(&worker, 1), "[]");

    fs::write(
        &dependency,
        library.replace("pub i32 value", "pub u32 value"),
    )
    .unwrap();
    editor.watched(&dependency_uri);
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{worker}"}},"position":{{"line":1,"character":5}}}}}}"#));
    let hover = editor.reply();
    assert!(
        hover.contains(r#""id":2,"result""#) && hover.contains("fn() -> i32"),
        "{hover}"
    );
    assert!(editor.diagnostics_for(&app, 1).contains("E-TYPE-MISMATCH"));

    fs::write(&dependency, format!("\n{library}")).unwrap();
    editor.watched(&dependency_uri);
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{app}"}},"position":{{"line":1,"character":26}}}}}}"#));
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let definition = editor.response(3);
    assert!(
        definition.contains(&dependency_uri) && definition.contains(r#""start":{"line":2"#),
        "{definition}"
    );
}

#[test]
fn lsp_reuses_file_syntax_and_invalidates_changed_module_rewrites() {
    let fixture = Fixture::new();
    write_fixture(
        &fixture,
        "Cavo.toml",
        "[package]\nname = \"sample\"\nversion = \"0.1.0\"\n",
    );
    let main = "module sample;\ni32 main() { return helpers::value(); }\n";
    let library = "module helpers;\n@effects() pub i32 value() { return 7; }\n";
    let main_uri = fixture_uri(&write_fixture(&fixture, "src/main.cavo", main));
    let helper = write_fixture(&fixture, "src/helpers.cavo", library);
    let helper_uri = fixture_uri(&helper);
    let mut editor = Editor::new(&fixture);
    editor.open(&main_uri, main);
    assert_eq!(editor.diagnostics_for(&main_uri, 1), "[]");

    fs::write(&helper, library.replace("return 7", "return 8")).unwrap();
    editor.watched(&helper_uri);
    assert_eq!(editor.diagnostics_for(&main_uri, 1), "[]");
    editor.trace("source-cache files=2", "names_reused=1 syntax_reused=1");

    fs::write(&helper, library.replace("module helpers", "module renamed")).unwrap();
    editor.watched(&helper_uri);
    let diagnostics = editor.diagnostics_for(&main_uri, 1);
    assert!(
        diagnostics.contains("E-NAME-UNKNOWN") && diagnostics.contains("helpers::value"),
        "{diagnostics}"
    );
    editor.trace("source-cache files=2", "names_reused=1 syntax_reused=0");

    fs::write(&helper, library).unwrap();
    editor.watched(&helper_uri);
    assert_eq!(editor.diagnostics_for(&main_uri, 1), "[]");
    let definition = editor.point(2, "definition", &main_uri, (1, 30), "");
    assert!(definition.contains(&helper_uri), "{definition}");
}

#[test]
fn lsp_reports_and_clears_errors_in_closed_shared_sources() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let broken = "module math;\n@effects() pub i32 value() { /* 🐈 */ return missing; }\n";
    let (app, other, dependency) = shared_dependency_project(&fixture, main, broken);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let query = |editor: &mut Editor, id| {
        editor.send(&format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"workspace/symbol","params":{{"query":"value"}}}}"#));
    };
    query(&mut editor, 2);
    let diagnostic = editor.reply();
    closed_diagnostics(&diagnostic, &dependency_uri, "E-NAME-UNKNOWN");
    let line = broken.lines().nth(1).unwrap();
    let column = line[..line.find("missing").unwrap()].encode_utf16().count();
    assert!(
        diagnostic.contains(&format!(r#""line":1,"character":{column}"#)),
        "{diagnostic}"
    );
    assert!(editor.reply().contains(r#""id":2,"result""#));

    editor.open(&other, main);
    assert_eq!(editor.diagnostics_for(&other, 1), "[]");
    query(&mut editor, 3);
    assert!(editor.reply().contains(r#""id":3,"result""#));

    fs::write(&dependency, broken.replace("missing", "7")).unwrap();
    editor.watched(&dependency_uri);
    for uri in [&app, &other] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    closed_diagnostics(&editor.reply(), &dependency_uri, r#""diagnostics":[]"#);
}

#[test]
fn lsp_closed_source_diagnostics_follow_overlays_and_project_ownership() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let broken = "module math;\n@effects() pub i32 value() { return missing; }\n";
    let (app, dependency) = dependency_project(&fixture, main, broken);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    closed_diagnostics(&editor.reply(), &dependency_uri, "E-NAME-UNKNOWN");

    editor.open(&dependency_uri, &broken.replace("missing", "7"));
    for uri in [&app, &dependency_uri] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    editor.close(&dependency_uri);
    closed_diagnostics(&editor.reply(), &dependency_uri, "E-NAME-UNKNOWN");
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");

    editor.close(&app);
    closed_diagnostics(&editor.reply(), &app, r#""diagnostics":[]"#);
    closed_diagnostics(&editor.reply(), &dependency_uri, r#""diagnostics":[]"#);
}

fn closed_diagnostics(reply: &str, uri: &str, expected: &str) {
    assert!(
        reply.contains(&format!(r#""uri":"{uri}","diagnostics""#)) && reply.contains(expected),
        "{reply}"
    );
}

#[test]
fn lsp_includes_an_unsaved_explicit_dependency_source() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\npub i32 value() { return 7; }\n";
    let (app, dependency) = dependency_project(&fixture, main, library);
    write_fixture(
        &fixture,
        "lib/Cavo.toml",
        "[package]\nname = \"lib\"\nversion = \"0.1.0\"\nsources = [\"src/math.cavo\"]\n",
    );
    let dependency_uri = fixture_uri(&dependency);
    fs::remove_file(&dependency).unwrap();
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-MODULE"));

    editor.open(&dependency_uri, library);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let definition = editor.point(2, "definition", &app, (1, 27), "");
    assert!(definition.contains(&dependency_uri), "{definition}");
    assert!(!dependency.exists());

    editor.close(&dependency_uri);
    assert!(editor.reply().contains(&dependency_uri));
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-MODULE"));
}

#[test]
fn lsp_discovers_an_unsaved_source_under_a_new_directory() {
    let fixture = Fixture::new();
    let main = "module app; import extra;\ni32 main() { return extra::value(); }";
    let library = "module extra;\npub i32 value() { return 7; }\n";
    let (app, _) = dependency_project(&fixture, main, "module math;");
    let path = fixture.0.join("app/src/nested/extra.cavo");
    let extra = format!(
        "{}/nested/extra.cavo",
        fixture_uri(&fixture.0.join("app/src"))
    );
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-MODULE"));

    editor.open(&extra, library);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let definition = editor.point(2, "definition", &app, (1, 27), "");
    assert!(definition.contains(&extra), "{definition}");
    assert!(!path.parent().unwrap().exists());

    write_fixture(&fixture, "app/src/nested/extra.cavo", library);
    editor.save(&extra);
    editor.close(&extra);
    assert!(editor.reply().contains(&extra));
    let saved = editor.point(3, "definition", &app, (1, 27), "");
    assert_eq!(
        saved.split_once("\"result\":").unwrap().1,
        definition.split_once("\"result\":").unwrap().1
    );
}

#[test]
fn lsp_watched_events_skip_unlisted_sources_in_explicit_packages() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects() pub i32 value() { return 7; }\n";
    let (app, dependency) = dependency_project(&fixture, main, library);
    write_fixture(
        &fixture,
        "lib/Cavo.toml",
        "[package]\nname = \"lib\"\nversion = \"0.1.0\"\nsources = [\"src/math.cavo\"]\n",
    );
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let dependency_uri = fixture_uri(&dependency);
    fs::write(&dependency, library.replace("pub i32", "pub u32")).unwrap();
    editor.watched(&dependency_uri);
    assert!(editor.diagnostics_for(&app, 1).contains("E-TYPE-MISMATCH"));
    let initial = count(&editor.trace("idle-finish", "published=true"), "revision=");

    let scratch = write_fixture(&fixture, "target/generated.cavo", "module generated;");
    let scratch_uri = fixture_uri(&scratch);
    let unlisted = write_fixture(&fixture, "lib/src/unused.cavo", "module unused;");
    let unlisted_uri = fixture_uri(&unlisted);
    editor.watched_file(&scratch_uri, 1);
    fs::remove_file(scratch).unwrap();
    editor.watched_file(&scratch_uri, 3);
    editor.watched_file(&unlisted_uri, 1);
    fs::write(unlisted, "module unused; i32 helper() { return 8; }").unwrap();
    editor.watched(&unlisted_uri);

    fs::write(&dependency, library).unwrap();
    editor.watched(&dependency_uri);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    let checked = editor.trace("idle-finish", "published=true");
    assert_eq!(count(&checked, "revision="), initial + 1, "{checked}");
}

#[test]
fn lsp_watches_dependency_manifests_without_checking_unrelated_configuration() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects() pub i32 value() { return 7; }\n";
    let (app, _) = dependency_project(&fixture, main, library);
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");

    let lock = write_fixture(&fixture, "app/Cavo.lock", "{}");
    let unrelated = write_fixture(
        &fixture,
        "other/Cavo.toml",
        "[package]\nname = \"other\"\nversion = \"0.1.0\"\n",
    );
    editor.watched_file(&fixture_uri(&lock), 1);
    editor.watched_file(&fixture_uri(&unrelated), 1);

    write_fixture(
        &fixture,
        "lib/src/replacement.cavo",
        &library.replace("pub i32", "pub u32"),
    );
    let manifest = write_fixture(
        &fixture,
        "lib/Cavo.toml",
        "[package]\nname = \"lib\"\nversion = \"0.1.0\"\nsources = [\"src/replacement.cavo\"]\n",
    );
    editor.watched(&fixture_uri(&manifest));
    assert!(editor.diagnostics_for(&app, 1).contains("E-TYPE-MISMATCH"));
    let check = editor.trace("idle-finish", "published=true");
    assert_eq!(count(&check, "revision="), 2, "{check}");
}

#[test]
fn lsp_watches_a_new_nearer_manifest_and_falls_back_when_removed() {
    let fixture = Fixture::new();
    let main = "module app; import extra;\ni32 main() { return extra::value(); }";
    let (app, _) = dependency_project(&fixture, main, "module math;\n");
    write_fixture(
        &fixture,
        "app/src/extra.cavo",
        "module extra; @effects() pub i32 value() { return 7; }\n",
    );
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");

    let nested = write_fixture(
        &fixture,
        "app/src/Cavo.toml",
        "[package]\nname = \"nested\"\nversion = \"0.1.0\"\nsources = [\"main.cavo\"]\n",
    );
    let nested_uri = fixture_uri(&nested);
    editor.watched_file(&nested_uri, 1);
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-MODULE"));

    fs::remove_file(nested).unwrap();
    editor.watched_file(&nested_uri, 3);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
}

#[test]
fn lsp_watched_discovery_adds_and_removes_package_sources() {
    let fixture = Fixture::new();
    let main = "module app; import extra;\ni32 main() { return extra::value(); }";
    let (uri, _) = dependency_project(&fixture, main, "module math;");
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert!(editor.diagnostics_for(&uri, 1).contains("E-NAME-MODULE"));

    let extra = write_fixture(
        &fixture,
        "app/src/extra.cavo",
        "module extra;\n@effects() pub i32 value() { return 7; }",
    );
    let extra_uri = fixture_uri(&extra);
    editor.watched_file(&extra_uri, 1);
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    let target = editor.point(2, "definition", &uri, (1, 27), "");
    assert!(target.contains(&extra_uri), "{target}");

    fs::remove_file(extra).unwrap();
    editor.watched_file(&extra_uri, 3);
    assert!(editor.diagnostics_for(&uri, 1).contains("E-NAME-MODULE"));
}

#[test]
#[cfg(unix)]
fn lsp_watched_source_path_replacement_rechecks_its_package() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects() pub i32 value() { return 7; }\n";
    let (app, dependency) = dependency_project(&fixture, main, library);
    let uri = fixture_uri(&dependency);
    let outside = write_fixture(&fixture, "outside.cavo", library);
    let mut editor = Editor::new(&fixture);
    editor.open(&app, main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");

    fs::remove_file(&dependency).unwrap();
    std::os::unix::fs::symlink(outside, &dependency).unwrap();
    editor.watched(&uri);
    assert!(editor.diagnostics_for(&app, 1).contains("E-NAME-MODULE"));

    fs::remove_file(&dependency).unwrap();
    fs::write(dependency, library).unwrap();
    editor.watched_file(&uri, 1);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
}

#[test]
fn lsp_shared_dependency_updates_all_open_callers() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (app, other, dependency) = shared_dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    for uri in [&app, &other] {
        editor.open(uri, main);
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    editor.open(&dependency_uri, library);
    for uri in [&app, &dependency_uri, &other] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }

    let changed = library
        .replace("i32 value", "u32 value")
        .replace("return 7;", "return true;");
    editor.edit(&dependency_uri, 2, &changed);
    assert!(editor.diagnostics_for(&app, 1).contains("E-TYPE-MISMATCH"));
    let errors = editor.diagnostics_for(&dependency_uri, 2);
    assert_eq!(errors.matches("E-TYPE-MISMATCH").count(), 1, "{errors}");
    assert!(
        editor
            .diagnostics_for(&other, 1)
            .contains("E-TYPE-MISMATCH")
    );

    editor.close(&dependency_uri);
    assert!(editor.reply().contains(r#""diagnostics":[]"#));
    for uri in [&app, &other] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    fs::write(&dependency, library.replace("i32 value", "u32 value")).unwrap();
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{app}"}},"position":{{"line":1,"character":26}}}}}}"#));
    for uri in [&app, &other] {
        assert!(editor.diagnostics_for(uri, 1).contains("E-TYPE-MISMATCH"));
    }
    assert!(editor.reply().contains(&dependency_uri));
    let hover = editor.point(3, "hover", &other, (1, 26), "");
    assert!(hover.contains("u32"), "{hover}");
}

#[test]
fn lsp_workspace_symbols_merge_open_and_registered_projects() {
    let fixture = Fixture::new();
    let main =
        "module app; import dep::math;\ni32 search_app() { return math::search_shared(); }\n";
    let library = "module math;\n@effects(pure, bounded) pub i32 search_shared() { return 7; }\n";
    let (app, other, dependency) = shared_dependency_project(&fixture, main, library);
    let other_path = fixture.0.join("other/src/main.cavo");
    fs::write(&other_path, main.replace("search_app", "search_remote")).unwrap();
    let mut editor = Editor::with_folders(&fixture, &["app", "other"]);
    assert_workspace_names(
        &editor.symbols(2, "SEARCH_"),
        &["search_app", "search_remote", "search_shared"],
    );

    editor.open(&app, &main.replace("search_app", "search_open"));
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    assert_workspace_names(
        &editor.symbols(3, "search_"),
        &["search_open", "search_remote", "search_shared"],
    );

    fs::write(&other_path, main.replace("search_app", "search_disk")).unwrap();
    editor.watched(&other);
    assert_workspace_names(
        &editor.symbols(4, "search_"),
        &["search_disk", "search_open", "search_shared"],
    );

    let dependency_uri = fixture_uri(&dependency);
    editor.open(&dependency_uri, &format!("\n{library}"));
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");
    assert_eq!(editor.diagnostics_for(&dependency_uri, 1), "[]");
    let merged = editor.symbols(5, "search_shared");
    assert_workspace_names(&merged, &["search_shared"]);
    assert!(
        merged.contains(r#""start":{"line":2,"character":"#),
        "{merged}"
    );

    let hover = editor.point(6, "hover", &other, (1, 4), "");
    assert!(hover.contains("search_disk"), "{hover}");
    let folder = fixture_uri(&fixture.0.join("other"));
    editor.send(&format!(r#"{{"jsonrpc":"2.0","method":"workspace/didChangeWorkspaceFolders","params":{{"event":{{"added":[],"removed":[{{"uri":"{folder}","name":"other"}}]}}}}}}"#));
    assert_workspace_names(
        &editor.symbols(7, "search_"),
        &["search_open", "search_shared"],
    );
    editor.send(&format!(r#"{{"jsonrpc":"2.0","method":"workspace/didChangeWorkspaceFolders","params":{{"event":{{"added":[{{"uri":"{folder}","name":"other"}}],"removed":[]}}}}}}"#));
    assert_workspace_names(
        &editor.symbols(8, "search_"),
        &["search_disk", "search_open", "search_shared"],
    );
}

#[test]
fn lsp_workspace_symbols_rank_before_the_global_result_limit() {
    use std::fmt::Write as _;

    let fixture = Fixture::new();
    let mut many = "module approximate;\n".to_owned();
    for n in 0..300 {
        writeln!(many, "i32 xneedle{n:03}() {{ return 0; }}").unwrap();
    }
    write_fixture(
        &fixture,
        "approximate/Cavo.toml",
        "[package]\nname = \"approximate\"\nversion = \"0.1.0\"\n",
    );
    write_fixture(&fixture, "approximate/src/many.cavo", &many);
    write_fixture(
        &fixture,
        "exact/Cavo.toml",
        "[package]\nname = \"exact\"\nversion = \"0.1.0\"\n",
    );
    write_fixture(
        &fixture,
        "exact/src/one.cavo",
        "module exact;\ni32 needle() { return 1; }\n",
    );
    let mut editor = Editor::with_folders(&fixture, &["approximate", "exact"]);
    let results = editor.symbols(2, "needle");
    let names = workspace_names(&results);
    assert_eq!(names.len(), 256);
    assert_eq!(names.first(), Some(&"needle"));
    assert_eq!(names.last(), Some(&"xneedle254"));
}

fn assert_workspace_names(reply: &str, expected: &[&str]) {
    assert_eq!(workspace_names(reply), expected, "{reply}");
}

fn workspace_names(reply: &str) -> Vec<&str> {
    reply
        .split(r#""name":""#)
        .skip(1)
        .map(|rest| rest.split_once('"').unwrap().0)
        .collect()
}

#[test]
fn lsp_renames_shared_declaration_in_fresh_and_open_callers() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (app, other, library_path) = shared_dependency_project(&fixture, main, library);
    let library_uri = fixture_uri(&library_path);
    let mut editor = Editor::new(&fixture);
    for uri in [&app, &other] {
        editor.open(uri, main);
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    let prefix = "i32 extra() { /* 🐈 */ return math::";
    editor.edit(&other, 2, &format!("{main}\n{prefix}value(); }}"));
    assert_eq!(editor.diagnostics_for(&other, 2), "[]");

    let point = (1, 26);
    let refs = editor.point(
        2,
        "references",
        &app,
        point,
        r#","context":{"includeDeclaration":true}"#,
    );
    assert_eq!(refs.matches(&app).count(), 1, "{refs}");
    assert_eq!(refs.matches(&other).count(), 2, "{refs}");
    assert_eq!(refs.matches(&library_uri).count(), 1, "{refs}");
    let closed = write_fixture(
        &fixture,
        "other/src/late.cavo",
        &main
            .replace("module app;", "module late;")
            .replace("i32 main()", "i32 late()"),
    );

    let change = editor.point(3, "rename", &app, point, r#","newName":"read_value""#);
    assert_eq!(
        change.matches(r#""newText":"read_value""#).count(),
        5,
        "{change}"
    );
    for (uri, version) in [
        (app, "1"),
        (other, "2"),
        (fixture_uri(&closed), "null"),
        (library_uri, "null"),
    ] {
        assert!(
            change.contains(&format!(r#""uri":"{uri}","version":{version}"#)),
            "{change}"
        );
    }
    let column = prefix.encode_utf16().count();
    assert!(
        change.contains(&format!(
            r#""start":{{"line":2,"character":{column}}},"end":{{"line":2,"character":{}}}"#,
            column + 5
        )),
        "{change}"
    );
}

#[test]
fn lsp_renames_named_variant_fields_in_open_and_closed_sources() {
    let fixture = Fixture::new();
    let library = "module math;\npub enum Event<T> { Item { T value; }, Other { T value; } }\n";
    let prefix = "    math::Event<i32> event = math::Event::Item { ";
    let main = format!(
        "module app; import dep::math;\ni32 main() {{\n    i32 value = 7;\n{prefix}value }};\n    return match (event) {{ .Item {{ value }} => value, .Other {{ value }} => value }};\n}}\n"
    );
    let (app, library_path) = dependency_project(&fixture, &main, library);
    let library_uri = fixture_uri(&library_path);
    let closed = fixture_uri(&write_fixture(
        &fixture,
        "app/src/consumer.cavo",
        "module consumer; import dep::math;\ni32 read(math::Event<i32> event) { return match (event) { .Item { value: n } => n, .Other { .. } => 0 }; }\n",
    ));
    let mut editor = Editor::new(&fixture);
    editor.open(&library_uri, library);
    assert_eq!(editor.diagnostics_for(&library_uri, 1), "[]");
    editor.edit(
        &library_uri,
        2,
        &format!("// shifted declaration\n{library}"),
    );
    assert_eq!(editor.diagnostics_for(&library_uri, 2), "[]");
    editor.open(&app, &main);
    assert_eq!(editor.diagnostics_for(&app, 1), "[]");

    let site = (3, prefix.len());
    let definition = editor.point(2, "definition", &app, site, "");
    assert!(definition.contains(&library_uri), "{definition}");
    assert!(
        definition.contains(r#""line":2,"character":29"#),
        "{definition}"
    );
    let hover = editor.point(3, "hover", &app, site, "");
    assert!(hover.contains(r#""value":"i32""#), "{hover}");
    let refs = editor.point(
        4,
        "references",
        &app,
        site,
        r#","context":{"includeDeclaration":false}"#,
    );
    assert_eq!(refs.matches(&app).count(), 2, "{refs}");
    assert_eq!(refs.matches(&closed).count(), 1, "{refs}");
    assert!(!refs.contains(&library_uri), "{refs}");

    let change = editor.point(5, "rename", &library_uri, (2, 29), r#","newName":"count""#);
    assert_eq!(
        change.matches(r#""newText":"count: value""#).count(),
        2,
        "{change}"
    );
    assert_eq!(
        change.matches(r#""newText":"count""#).count(),
        2,
        "{change}"
    );
    for (uri, version) in [(app, "1"), (library_uri, "2"), (closed, "null")] {
        assert!(
            change.contains(&format!(r#""uri":"{uri}","version":{version}"#)),
            "{change}"
        );
    }
}

#[test]
fn lsp_references_refresh_closed_declarations_and_callers() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }\n";
    let library = "module math;\n @effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (app, other, dependency) = shared_dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    for uri in [&app, &other] {
        editor.open(uri, main);
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    let references = |editor: &mut Editor, id| {
        editor.point(
            id,
            "references",
            &app,
            (1, 27),
            r#","context":{"includeDeclaration":true}"#,
        )
    };
    let initial = references(&mut editor, 2);
    assert!(initial.contains(&other), "{initial}");
    assert_reference_line(&initial, &dependency_uri, 1);
    let repeated = references(&mut editor, 3);
    assert_eq!(
        repeated.split_once("\"result\":").unwrap().1,
        initial.split_once("\"result\":").unwrap().1
    );

    // The same byte count must not keep the old declaration line.
    fs::write(&dependency, library.replacen("\n @", "\n\n@", 1)).unwrap();
    let caller = main
        .replace("module app;", "module late;")
        .replace("main()", "late()");
    let late = write_fixture(&fixture, "other/src/late.cavo", &caller);
    let late_uri = fixture_uri(&late);
    let refreshed = references(&mut editor, 4);
    assert_reference_line(&refreshed, &dependency_uri, 2);
    assert_reference_line(&refreshed, &late_uri, 1);
    assert!(refreshed.contains(&other), "{refreshed}");

    editor.open(&dependency_uri, &format!("\n\n\n{library}"));
    fs::remove_file(&late).unwrap();
    let refreshed = references(&mut editor, 5);
    assert_reference_line(&refreshed, &dependency_uri, 4);
    assert!(!refreshed.contains(&late_uri), "{refreshed}");
}

fn assert_reference_line(reply: &str, uri: &str, line: u32) {
    let location = format!(r#""uri":"{uri}","range":{{"start":{{"line":{line},"#);
    assert!(reply.contains(&location), "expected {location}: {reply}");
}

#[test]
fn lsp_rejects_a_rename_that_rebinds_an_overlapping_caller() {
    let fixture = Fixture::new();
    let (outer, inner) = overlapping_rename_projects(&fixture);
    let mut editor = Editor::new(&fixture);
    for (uri, path) in [
        (&outer, "outer/main.cavo"),
        (&inner, "outer/inner/main.cavo"),
    ] {
        editor.open(uri, &fs::read_to_string(fixture.0.join(path)).unwrap());
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    let at = (1, 26);
    let rename = r#","newName":"renamed""#;
    let rejected = editor.point(2, "rename", &outer, at, rename);
    assert!(rejected.contains(r#""code":-32602"#), "{rejected}");

    let manifest = fixture.0.join("outer/inner/Cavo.toml");
    let original = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, original.replace("../../alternate", "../../lib")).unwrap();
    let accepted = editor.point(3, "rename", &outer, at, rename);
    assert_eq!(
        accepted.matches(r#""newText":"renamed""#).count(),
        4,
        "{accepted}"
    );
}

#[test]
fn lsp_definition_uses_the_open_documents_owning_project() {
    let fixture = Fixture::new();
    let (outer, inner) = overlapping_rename_projects(&fixture);
    let shared_path = fixture.0.join("outer/inner/shared.cavo");
    let shared = fixture_uri(&shared_path);
    let shared_text = fs::read_to_string(shared_path).unwrap();
    let column = shared_text.lines().nth(1).unwrap().find("value").unwrap();
    let library = fixture_uri(&fixture.0.join("lib/src/math.cavo"));
    let alternate = fixture_uri(&fixture.0.join("alternate/src/math.cavo"));
    let mut editor = Editor::new(&fixture);
    editor.open(
        &outer,
        &fs::read_to_string(fixture.0.join("outer/main.cavo")).unwrap(),
    );
    assert_eq!(editor.diagnostics_for(&outer, 1), "[]");
    editor.open(&shared, &shared_text);
    for uri in [&shared, &outer] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    let first = editor.point(2, "definition", &shared, (1, column), "");
    assert!(first.contains(&library), "{first}");

    editor.open(
        &inner,
        &fs::read_to_string(fixture.0.join("outer/inner/main.cavo")).unwrap(),
    );
    for uri in [&inner, &shared] {
        assert_eq!(editor.diagnostics_for(uri, 1), "[]");
    }
    let inner_definition = editor.point(3, "definition", &inner, (1, 26), "");
    assert!(inner_definition.contains(&alternate), "{inner_definition}");
    let shared_definition = editor.point(4, "definition", &shared, (1, column), "");
    assert!(shared_definition.contains(&library), "{shared_definition}");
}

#[test]
fn lsp_keeps_pending_mir_checks_for_two_projects() {
    let (_exclusive, fixture, first) = project();
    let second = idle_package(&fixture, "second");
    let invalid = SOURCE.replace("{ return a; }", "{ return b; }");
    let mut editor = Editor::new(&fixture);
    editor.open(&first, &invalid);
    editor.open(&second, &invalid);
    let mut seen = [0; 2];
    for _ in 0..4 {
        let reply = editor.reply();
        let index = [
            format!(r#""params":{{"uri":"{first}","#),
            format!(r#""params":{{"uri":"{second}","#),
        ]
        .iter()
        .position(|marker| reply.contains(marker))
        .unwrap_or_else(|| panic!("unexpected publication slot: {reply}"));
        let diagnostics = Editor::diagnostic_payload(&reply, 1);
        if seen[index] == 0 {
            assert_eq!(diagnostics, "[]");
        } else {
            assert!(diagnostics.contains("E-BORROW-CONFLICT"), "{reply}");
        }
        seen[index] += 1;
    }
    assert_eq!(seen, [2, 2]);
}

#[test]
fn lsp_reopening_a_project_discards_diagnostics_from_the_closed_instance() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, &SOURCE.replace("{ return a; }", "{ return b; }"));
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    editor.trace("idle-start", "revision=1");

    editor.close(&uri);
    editor.open(&uri, SOURCE);
    loop {
        let reply = editor.reply();
        if reply.contains(&format!(r#""params":{{"uri":"{uri}","diagnostics":[]}}"#)) {
            break;
        }
    }
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
}

#[test]
fn lsp_save_keeps_mir_diagnostics_and_the_next_body_preview() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "revision=1");

    let borrow = SOURCE.replace("{ return a; }", "{ return b; }");
    editor.edit(&uri, 2, &borrow);
    assert_eq!(editor.diagnostics(2), "[]");
    assert!(editor.diagnostics(2).contains("E-BORROW-CONFLICT"));
    editor.trace("idle-finish", "revision=2");

    fs::write(fixture.0.join("main.cavo"), borrow).unwrap();
    editor.save(&uri);
    editor.watched(&uri);
    editor.send(
        r#"{"jsonrpc":"2.0","id":2,"method":"workspace/symbol","params":{"query":"choose"}}"#,
    );
    let reply = editor.reply();
    assert!(reply.contains(r#""id":2,"result""#), "{reply}");
    assert!(reply.contains(r#""name":"choose""#), "{reply}");

    let updated = SOURCE.replace("{ return 4; }", "{ return 5; }");
    editor.edit(&uri, 3, &updated);
    assert_eq!(editor.diagnostics(3), "[]");
    let inputs = editor.stderr.recv_timeout(Duration::from_secs(20)).unwrap();
    assert!(inputs.starts_with("cavo-lsp source-cache "), "{inputs}");
    let preview = editor.stderr.recv_timeout(Duration::from_secs(20)).unwrap();
    assert!(preview.contains("cavo-lsp body "), "{preview}");
    assert_eq!(count(&preview, "project_bodies="), 1, "{preview}");
    assert_eq!(editor.diagnostics(3), "[]");
    editor.trace("idle-finish", "revision=3");
}

#[test]
fn lsp_rename_preserves_new_uses_in_an_unopened_file() {
    let fixture = Fixture::new();
    let main = "module app;\n@effects(*) pub Option<i32> Some(i32 n) { return Option::Some(n + 1); }\ni32 main() { return 0; }\n";
    let main_path = write_fixture(&fixture, "app/src/main.cavo", main);
    write_fixture(
        &fixture,
        "app/Cavo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n",
    );
    let caller = write_fixture(
        &fixture,
        "app/src/caller.cavo",
        "module app;\nOption<i32> use_it() { return None; }\n",
    );
    let uri = fixture_uri(&main_path);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");

    let position = (1, "@effects(*) pub Option<i32> ".len());
    let prepare = editor.point(2, "prepareRename", &uri, position, "");
    assert!(prepare.contains(r#""placeholder":"Some""#), "{prepare}");
    // Once the declaration is renamed, this call could resolve to Option::Some.
    fs::write(
        &caller,
        "module app;\nOption<i32> use_it() { return Some(1); }\n",
    )
    .unwrap();
    let change = editor.point(3, "rename", &uri, position, r#","newName":"incremented""#);
    assert_eq!(
        change.matches(r#""newText":"incremented""#).count(),
        2,
        "{change}"
    );
    assert!(
        change.contains(&format!(
            r#""uri":"{}","version":null"#,
            fixture_uri(&caller)
        )),
        "{change}"
    );
}

#[test]
fn lsp_previews_local_rename_in_one_body_after_the_idle_check() {
    let source = concat!(
        "import std::http;\n",
        "i32 health(i32 taken) {\n",
        "    i32 scratch = taken;\n",
        "    auto read = [&scratch]() -> i32 { scratch };\n",
        "    return read() + taken;\n",
        "}\n",
        "i32 caller() { return health(1); }\n",
    );
    let fixture = Fixture::new();
    let uri = fixture_uri(&write_fixture(&fixture, "rename.cavo", source));
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let at = (2, "    i32 ".len());
    let local = editor.point(2, "rename", &uri, at, r#","newName":"elapsed""#);
    assert_eq!(
        local.matches(r#""newText":"elapsed""#).count(),
        3,
        "{local}"
    );
    let local_check = editor.trace("cavo-lsp body ", "mir=false");
    let collision = editor.point(3, "rename", &uri, at, r#","newName":"taken""#);
    assert!(collision.contains(r#""code":-32602"#), "{collision}");
    editor.trace("cavo-lsp body ", "mir=false");

    let function = editor.point(4, "rename", &uri, (1, 4), r#","newName":"status""#);
    assert_eq!(
        function.matches(r#""newText":"status""#).count(),
        2,
        "{function}"
    );
    let package_check = editor.trace("cavo-lsp types ", "mir=false");
    // Only the caller is outside the local function and its closure helpers.
    assert_eq!(
        count(&local_check, "bodies=") + 1,
        count(&package_check, "project_bodies=")
    );
}

#[test]
fn lsp_rename_includes_sources_added_since_the_last_check() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let (uri, dependency) = dependency_project(
        &fixture,
        main,
        "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }",
    );
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");

    let added = write_fixture(
        &fixture,
        "app/src/caller.cavo",
        "module caller; import dep::math;\ni32 call() { return math::value(); }\n",
    );
    let change = editor.point(2, "rename", &uri, (1, 26), r#","newName":"read_value""#);
    assert_eq!(
        change.matches(r#""newText":"read_value""#).count(),
        3,
        "{change}"
    );
    for path in [added, dependency] {
        assert!(
            change.contains(&format!(r#""uri":"{}","version":null"#, fixture_uri(&path))),
            "{change}"
        );
    }
}

#[test]
fn lsp_prepare_rename_resolves_changed_dependencies_with_open_buffers() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let (uri, previous) = dependency_project(
        &fixture,
        main,
        "module math;\n@effects(pure, bounded) pub i32 old_value() { return 7; }",
    );
    write_fixture(
        &fixture,
        "next/Cavo.toml",
        "[package]\nname = \"next\"\nversion = \"0.1.0\"\n",
    );
    let next = write_fixture(
        &fixture,
        "next/src/math.cavo",
        "module math;\npub i32 disk_value() { return 10; }",
    );
    let next_uri = fixture_uri(&next);
    let mut editor = Editor::new(&fixture);
    editor.open(
        &next_uri,
        "module math;\n\n@effects(pure, bounded) pub i32 value() { return 22; }",
    );
    assert_eq!(editor.diagnostics(1), "[]");
    editor.open(&uri, main);
    assert!(editor.diagnostics(1).contains("E-NAME-UNKNOWN"));

    let manifest = fixture.0.join("app/Cavo.toml");
    let latest = concat!(
        "[package]\n",
        "name = \"app\"\n",
        "version = \"0.1.0\"\n",
        "sources = [\n    'src/main.cavo', # editor buffer\n]\n",
        "[dependencies]\n",
        "dep = {\n    path = '../next',\n}\n",
    );
    fs::write(&manifest, latest).unwrap();
    let prepare = editor.point(2, "prepareRename", &uri, (1, 26), "");
    assert!(prepare.contains(r#""placeholder":"value""#), "{prepare}");
    let change = editor.point(3, "rename", &uri, (1, 26), r#","newName":"read_value""#);
    assert_eq!(
        change.matches(r#""newText":"read_value""#).count(),
        2,
        "{change}"
    );
    assert!(
        change.contains(&format!(r#""uri":"{next_uri}","version":1"#)),
        "{change}"
    );
    assert!(!change.contains(&fixture_uri(&previous)), "{change}");
    assert!(change.contains(r#""line":2,"character":32"#), "{change}");
}

#[test]
fn lsp_rename_requests_publish_diagnostics_from_a_refreshed_workspace() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let library = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");

    let changed = library
        .replace("i32 value", "bool value")
        .replace("return 7", "return true");
    fs::write(&dependency, changed).unwrap();
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/prepareRename","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":1,"character":26}}}}}}"#));
    let diagnostics = editor.diagnostics_for(&uri, 1);
    assert!(diagnostics.contains("E-TYPE-MISMATCH"), "{diagnostics}");
    let prepare = editor.response(2);
    assert!(prepare.contains(r#""placeholder":"value""#), "{prepare}");

    fs::write(&dependency, library).unwrap();
    editor.send(&format!(r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":1,"character":26}},"newName":"read_value"}}}}"#));
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    let changes = editor.response(3);
    assert_eq!(
        changes.matches(r#""newText":"read_value""#).count(),
        2,
        "{changes}"
    );
}

fn write_fixture(fixture: &Fixture, path: &str, text: &str) -> std::path::PathBuf {
    let path = fixture.0.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, text).unwrap();
    path
}

fn dependency_project(
    fixture: &Fixture,
    main: &str,
    library: &str,
) -> (String, std::path::PathBuf) {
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
        write_fixture(fixture, name, text);
    }
    let main_uri = fixture_uri(&fixture.0.join("app/src/main.cavo"));
    (main_uri, fixture.0.join("lib/src/math.cavo"))
}

fn shared_dependency_project(
    fixture: &Fixture,
    main: &str,
    library: &str,
) -> (String, String, std::path::PathBuf) {
    let (app, dependency) = dependency_project(fixture, main, library);
    write_fixture(
        fixture,
        "other/Cavo.toml",
        "[package]\nname = \"other\"\nversion = \"0.1.0\"\n[dependencies]\ndep = { path = \"../lib\" }\n",
    );
    let other = fixture_uri(&write_fixture(fixture, "other/src/main.cavo", main));
    (app, other, dependency)
}

fn overlapping_rename_projects(fixture: &Fixture) -> (String, String) {
    let main = "module app; import dep::math;\ni32 main() { return math::value(); }";
    let shared = main
        .replace("module app;", "module shared;")
        .replace("i32 main()", "i32 shared()");
    let value = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\n";
    let extra = "@effects(pure, bounded) pub i32 renamed() { return 80; }\n";
    for (name, source) in [
        (
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        ),
        (
            "alternate/Cavo.toml",
            "[package]\nname = \"alternate\"\nversion = \"0.1.0\"\n",
        ),
        (
            "outer/Cavo.toml",
            "[package]\nname = \"outer\"\nversion = \"0.1.0\"\nsources = [\"main.cavo\", \"inner/shared.cavo\"]\n[dependencies]\ndep = { path = \"../lib\" }\n",
        ),
        (
            "outer/inner/Cavo.toml",
            "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nsources = [\"main.cavo\", \"shared.cavo\"]\n[dependencies]\ndep = { path = \"../../alternate\" }\ncommon = { path = \"../../lib\" }\n",
        ),
        ("outer/inner/shared.cavo", &shared),
        ("lib/src/math.cavo", value),
    ] {
        write_fixture(fixture, name, source);
    }
    write_fixture(
        fixture,
        "alternate/src/math.cavo",
        &format!("{value}{extra}"),
    );
    let outer = fixture_uri(&write_fixture(fixture, "outer/main.cavo", main));
    let inner = fixture_uri(&write_fixture(fixture, "outer/inner/main.cavo", main));
    (outer, inner)
}

#[test]
fn lsp_body_edits_keep_unaffected_warnings_at_current_locations() {
    let fixture = Fixture::new();
    let main = "module app; import dep::math;
i32 edit(i32 input) { return input; }
math::Choice choice(math::Choice input) {
    return match (move input) { Done => move Done };
}
Option<i32> option(Option<i32> input) { return match (input) { None => None }; }
void discard() { math::number(); }
";
    let library = "module math;
pub enum Choice { Done }
@must_use @effects() pub i32 number() { return 1; }
";
    let (uri, dependency) = dependency_project(&fixture, main, library);
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    let initial = editor.diagnostics(1);
    assert_eq!(
        initial.matches("W-MATCH-VARIANT-BINDING").count(),
        2,
        "{initial}"
    );
    assert!(initial.contains("W-MUST-USE"), "{initial}");
    assert_eq!(initial.matches(&dependency_uri).count(), 2);

    let edited = main.replace("{ return input; }", "{\n    return input + 1;\n}");
    editor.edit(&uri, 2, &edited);
    let shifted = editor.diagnostics(2);
    assert_eq!(
        shifted.matches("W-MATCH-VARIANT-BINDING").count(),
        2,
        "{shifted}"
    );
    assert!(shifted.contains("W-MUST-USE"), "{shifted}");
    assert_ne!(shifted, initial);
    assert_eq!(shifted, editor.diagnostics(2));

    let fixed = edited.replace("Done => move Done", ".Done => math::Choice::Done");
    editor.edit(&uri, 3, &fixed);
    let remaining = editor.diagnostics(3);
    assert_eq!(
        remaining.matches("W-MATCH-VARIANT-BINDING").count(),
        1,
        "{remaining}"
    );
    assert!(remaining.contains("`None` binds"), "{remaining}");
    assert!(remaining.contains("W-MUST-USE"), "{remaining}");
    assert_eq!(remaining, editor.diagnostics(3));
}

#[test]
fn lsp_idle_matches_full_borrow_and_effect_diagnostics_after_edits() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    let cold = editor.trace("mir-cache", "state=cold");
    assert!(count(&cold, "shared_loans=") > 0, "{cold}");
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
    // Undoing both edits restores the already checked snapshot.
    editor.edit(&uri, 5, SOURCE);
    assert_eq!(
        editor.diagnostics(5),
        cold_diagnostics(&fixture, &uri, SOURCE)
    );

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

#[test]
fn lsp_idle_reports_specialized_borrow_conflicts_after_a_generic_retry() {
    let (_exclusive, fixture, uri) = project();
    let worker = include_str!("../fixtures/scoped-worker-lease.cavo").replace(
        ".Err(failed) => (move failed.capture)(),",
        ".Err(failed) => retry(move failed.capture),",
    );
    let source = format!(
        "{worker}\nT retry<T, F>(F capture) where F: FnOnce() -> T {{ return capture(); }}\n"
    );
    let overlap = source.replace(
        ".Err(lease) => lease.finish()",
        ".Err(lease) => { value = 0; lease.finish() }",
    );
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, &source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    editor.edit(&uri, 2, &overlap);
    assert_eq!(editor.diagnostics(2), "[]");
    let errors = editor.diagnostics(2);
    assert_eq!(
        errors.matches(r#""code":"E-BORROW-CONFLICT""#).count(),
        2,
        "{errors}"
    );
    assert_eq!(errors.matches(r#""code":"#).count(), 2, "{errors}");
    assert_eq!(errors, cold_diagnostics(&fixture, &uri, &overlap));

    editor.edit(&uri, 3, &source);
    assert_eq!(editor.diagnostics(3), "[]");
}

#[test]
fn lsp_reuses_mir_while_adding_resizing_and_removing_a_local_array() {
    let (_exclusive, fixture, uri) = project();
    let source = format!("import std::http;\n{SOURCE}");
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, &source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "revision=1");

    let edited = source.replace(
        "{ return a; }",
        "{ auto counters = [0u64; 13]; _ = counters[0]; return b; }",
    );
    let resized = edited.replace("[0u64; 13]", "[0u64; 37]");
    let removed = source.replace("{ return a; }", "{\n    return b; }");
    let restored = edited.replace("return b; }", "return a; }");
    for (version, text, conflict) in [
        (2, &edited, true),
        (3, &resized, true),
        (4, &removed, true),
        (5, &restored, false),
    ] {
        editor.edit(&uri, version, text);
        assert_eq!(editor.diagnostics(version), "[]");
        let diagnostics = editor.diagnostics(version);
        assert_eq!(
            diagnostics.contains("E-BORROW-CONFLICT"),
            conflict,
            "{diagnostics}"
        );
        assert_single_relowering(&mut editor);
        assert_eq!(diagnostics, cold_diagnostics(&fixture, &uri, text));
    }
}

fn assert_single_relowering(editor: &mut Editor) {
    let trace = editor.trace("mir-lower-validate", "lowered=");
    assert!(trace.contains("setup=rebuilt"), "{trace}");
    assert_eq!(count(&trace, "lowered="), 1, "{trace}");
    assert_eq!(count(&trace, "validated="), 1, "{trace}");
    assert_eq!(count(&trace, "reference_scans="), 1, "{trace}");
    let drops = editor.trace("drop-elaborate", "rebuilt=");
    assert_eq!(count(&drops, "rebuilt="), 1, "{drops}");
    let cache = editor.trace("mir-cache", "state=");
    assert!(cache.contains("state=hit"), "{cache}");
    assert_eq!(
        count(&cache, "reused=") + 1,
        count(&cache, "bodies="),
        "{cache}"
    );
    assert_eq!(
        count(&drops, "reused="),
        count(&cache, "reused="),
        "{drops}"
    );
}

#[test]
fn lsp_checks_two_edited_bodies_and_their_mir_dependents() {
    let (_exclusive, fixture, uri) = project();
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, SOURCE);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let edited = SOURCE
        .replace("{ return a; }", "{\n    return b; }")
        .replace(
            "{ return neutral(); }",
            "{\n    /* 변경 🌿 */ return clock(); }",
        );
    editor.edit(&uri, 2, &edited);
    assert_eq!(editor.diagnostics(2), "[]");
    let fast = editor.trace("cavo-lsp body ", "mir=false");
    assert_eq!(count(&fast, "project_bodies="), 2, "{fast}");

    let diagnostics = editor.diagnostics(2);
    assert!(diagnostics.contains("E-BORROW-CONFLICT"), "{diagnostics}");
    assert!(diagnostics.contains("E-EFFECT-REFINE"), "{diagnostics}");
    assert_eq!(diagnostics, cold_diagnostics(&fixture, &uri, &edited));
    let lowering = editor.trace("mir-lower-validate", "lowered=");
    assert_eq!(count(&lowering, "lowered="), 2, "{lowering}");
    let cache = editor.trace("mir-cache", "state=");
    assert!(cache.contains("state=hit"), "{cache}");
}

#[test]
fn lsp_previews_a_peer_body_without_clearing_a_live_mir_error() {
    let (_exclusive, fixture, uri) = project();
    let source = "i32 main() { i32 x = 1; auto reference = &x; x = 2; return *reference; }";
    let peer = "module peer; i32 value() { return 1; }";
    let peer_uri = fixture_uri(&write_fixture(&fixture, "module_0.cavo", peer));
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    editor.open(&peer_uri, peer);
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    assert_eq!(editor.diagnostics_for(&uri, 1), "[]");
    assert_eq!(editor.diagnostics_for(&peer_uri, 1), "[]");
    let error = editor.diagnostics_for(&uri, 1);
    assert!(error.contains("E-BORROW-CONFLICT"), "{error}");
    assert_eq!(editor.diagnostics_for(&peer_uri, 1), "[]");
    editor.trace("idle-finish", "published=true");

    editor.edit(&peer_uri, 2, &peer.replace("return 1;", "return 7;"));
    assert_eq!(editor.diagnostics_for(&peer_uri, 2), "[]");
    let fast = editor.trace("cavo-lsp body ", "mir=false");
    assert_eq!(count(&fast, "project_bodies="), 1, "{fast}");
    editor.trace("idle-schedule", "immediate=true");
    assert_eq!(editor.diagnostics_for(&uri, 1), error);
    assert_eq!(editor.diagnostics_for(&peer_uri, 2), "[]");
    let lowering = editor.trace("mir-lower-validate", "lowered=");
    assert_eq!(count(&lowering, "lowered="), 1, "{lowering}");
}

#[test]
fn lsp_checks_repairs_synchronously_in_small_workspaces_with_mir_errors() {
    let fixture = Fixture::new();
    let source = "i32 main() { i32 x = 1; auto reference = &x; x = 2; return *reference; }";
    let uri = fixture_uri(&write_fixture(&fixture, "main.cavo", source));
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert!(
        editor
            .diagnostics_for(&uri, 1)
            .contains("E-BORROW-CONFLICT")
    );
    editor.trace("cavo-lsp workspace ", "mir=false");

    editor.edit(&uri, 2, &source.replace("x = 2; ", ""));
    assert_eq!(editor.diagnostics_for(&uri, 2), "[]");
    editor.trace("cavo-lsp workspace ", "mir=true");
}

#[test]
fn lsp_reuses_navigation_across_pending_edits_in_multiple_files() {
    let fixture = Fixture::new();
    let manifest =
        "[package]\nname = \"editing\"\nversion = \"0.1.0\"\nsources = [\"a.cavo\", \"b.cavo\"]\n";
    write_fixture(&fixture, "Cavo.toml", manifest);
    let main = "module app;\ni32 first() { return app::stable_peer(); }\ni32 stable_main() { return app::stable_peer(); }\n";
    let peer = "module app;\ni32 second() { return 2; }\ni32 stable_peer() { return 7; }\n";
    let main_uri = fixture_uri(&write_fixture(&fixture, "a.cavo", main));
    let peer_uri = fixture_uri(&write_fixture(&fixture, "b.cavo", peer));
    let mut editor = Editor::new(&fixture);
    editor.open(&main_uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    editor.open(&peer_uri, peer);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");

    let main = main.replacen(
        "return app::stable_peer();",
        "/* 첫 편집 🌿 */\n    return missing_main();",
        1,
    );
    editor.edit(&main_uri, 2, &main);
    assert!(editor.diagnostics(2).contains("missing_main"));
    assert_eq!(editor.diagnostics(1), "[]");
    let fast = editor.trace("cavo-lsp body ", "mir=false");
    assert_eq!(count(&fast, "project_bodies="), 1, "{fast}");

    let peer = peer.replace("return 2;", "/* 둘째 편집 */\n    return missing_peer();");
    editor.edit(&peer_uri, 2, &peer);
    assert!(editor.diagnostics(2).contains("missing_main"));
    assert!(editor.diagnostics(2).contains("missing_peer"));
    let fast = editor.trace("cavo-lsp body ", "mir=false");
    assert_eq!(count(&fast, "project_bodies="), 2, "{fast}");

    let definition = editor.point(2, "definition", &main_uri, (3, 34), "");
    assert!(definition.contains(&peer_uri), "{definition}");
    assert!(
        definition.contains(r#""line":3,"character":4"#),
        "{definition}"
    );
    let references = editor.point(
        3,
        "references",
        &peer_uri,
        (3, 6),
        r#","context":{"includeDeclaration":true}"#,
    );
    assert_eq!(references.matches(&main_uri).count(), 1, "{references}");
    assert_eq!(references.matches(&peer_uri).count(), 1, "{references}");
}

fn borrow_budget_source(loans: usize) -> String {
    use std::fmt::Write as _;
    let mut source = String::from(
        "i32 main() { return analysis_heavy(); }\ni32 analysis_heavy() {\n    i32 value = 1; i32 total = 0;\n",
    );
    for index in 0..loans {
        writeln!(source, "    auto r{index} = &value;").unwrap();
    }
    for index in 0..loans {
        writeln!(source, "    total += *r{index};").unwrap();
    }
    source.push_str("    return total;\n}\n");
    source
}

#[test]
fn unfinished_borrow_analysis_fails_check_and_lsp_without_a_success_receipt() {
    let (_exclusive, fixture, uri) = project();
    let limited = borrow_budget_source(700);
    let accepted = borrow_budget_source(4);
    fs::write(fixture.0.join("main.cavo"), &limited).unwrap();
    let run = fixture
        .command()
        .args([
            "check",
            "--no-std",
            "--offline",
            "--manifest-path",
            "Cavo.toml",
        ])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&run.stderr);
    assert_eq!(run.status.code(), Some(1), "{run:?}");
    assert!(
        error.contains("E-FRONTEND-LIMIT") && error.contains("analysis_heavy"),
        "{error}"
    );
    let receipts = fixture.0.join("target/cavo/incremental");
    assert!(fs::read_dir(receipts).unwrap().all(|entry| {
        entry
            .unwrap()
            .path()
            .extension()
            .is_none_or(|ext| ext != "check")
    }));

    let mut editor = Editor::new(&fixture);
    editor.open(&uri, &accepted);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.edit(&uri, 2, &limited);
    assert_eq!(editor.diagnostics(2), "[]");
    let diagnostics = editor.diagnostics(2);
    assert!(
        diagnostics.contains("E-FRONTEND-LIMIT") && diagnostics.contains("analysis_heavy"),
        "{diagnostics}"
    );
    assert_eq!(diagnostics, cold_diagnostics(&fixture, &uri, &limited));
    editor.edit(&uri, 3, &borrow_budget_source(550));
    assert_eq!(editor.diagnostics(3), "[]");
    assert_eq!(editor.diagnostics(3), "[]");
}

#[test]
fn lsp_keeps_closed_mir_diagnostics_during_an_unrelated_body_edit() {
    let (_exclusive, fixture, uri) = project();
    let dependency = write_fixture(
        &fixture,
        "module_0.cavo",
        r#"module worker;
extern "C" { @effects(*) i32 native(&i32 value); }
i32 read() { i32 value = 1; return native(&value); }
"#,
    );
    let dependency_uri = fixture_uri(&dependency);
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, "i32 main() { return 1; }");
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    closed_diagnostics(&editor.reply(), &dependency_uri, "W-MIR-BORROW-COVERAGE");

    editor.edit(&uri, 2, "i32 main() { return 2; }");
    assert_eq!(editor.diagnostics(2), "[]");
    assert_eq!(editor.diagnostics(2), "[]");
    editor
        .send(r#"{"jsonrpc":"2.0","id":2,"method":"workspace/symbol","params":{"query":"read"}}"#);
    let reply = editor.reply();
    assert!(reply.contains(r#""id":2,"result""#), "{reply}");
}

#[test]
fn lsp_rechecks_only_the_changed_body_in_a_closed_source() {
    let (_exclusive, fixture, uri) = project();
    let main =
        "module worker;\n@pure u64 effect_caller() { return leaf(); }\ni32 main() { return 0; }\n";
    let library = concat!(
        "module worker;\nimport std::time;\n",
        "u64 quiet() { return 0; }\n",
        "u64 clock() { return time::Instant::now().as_nanos(); }\n",
        "u64 plain() { return 1; }\n",
        "u64 leaf() { return quiet(); }\n",
    );
    let dependency = write_fixture(&fixture, "module_0.cavo", library);
    let dependency_uri = fixture_uri(&dependency);
    let position = (5, library.lines().nth(5).unwrap().find("quiet").unwrap());
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, main);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    rewrite_preserving_mtime(
        &dependency,
        &library.replace("return quiet()", "return clock()"),
    );
    assert_disk_body_definition(&mut editor, 2, &dependency_uri, position, 3);
    let diagnostics = editor.diagnostics(1);
    assert!(diagnostics.contains("E-EFFECT-REFINE"), "{diagnostics}");
    assert_eq!(diagnostics, cold_diagnostics(&fixture, &uri, main));
    editor.trace("idle-finish", "published=true");

    rewrite_preserving_mtime(
        &dependency,
        &library.replace("return quiet()", "return plain()"),
    );
    editor.watched(&dependency_uri);
    assert_disk_body_definition(&mut editor, 3, &dependency_uri, position, 4);
    let scheduled = editor.trace("idle-schedule", "revision=");
    assert!(scheduled.contains("immediate=true"), "{scheduled}");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");
    editor.send(
        r#"{"jsonrpc":"2.0","id":4,"method":"workspace/symbol","params":{"query":"effect_caller"}}"#,
    );
    let reply = editor.reply();
    assert!(reply.contains(r#""id":4,"result""#), "{reply}");
}

fn assert_disk_body_definition(
    editor: &mut Editor,
    id: u8,
    uri: &str,
    position: (usize, usize),
    line: u32,
) {
    let definition = editor.point(id, "definition", uri, position, "");
    assert_reference_line(&definition, uri, line);
    let trace = editor.trace("project_bodies=", "elapsed_ms=");
    assert!(trace.contains("cavo-lsp body "), "{trace}");
    assert_eq!(count(&trace, "project_bodies="), 1, "{trace}");
}

#[test]
fn cli_and_idle_editor_show_incomplete_borrow_and_effect_coverage() {
    let (_exclusive, fixture, uri) = project();
    let source = r#"extern "C" { @effects(*) i32 native(&i32 value); }
i32 main() { i32 value = 1; return native(&value); }
"#;
    let accepted = source.replace("native(&value)", "value");
    fs::write(fixture.0.join("main.cavo"), source).unwrap();
    let cli = fixture
        .command()
        .args([
            "check",
            "--no-std",
            "--offline",
            "--manifest-path",
            "Cavo.toml",
        ])
        .output()
        .unwrap();
    assert!(cli.status.success(), "{cli:?}");
    let warnings = String::from_utf8_lossy(&cli.stderr);
    for code in ["W-MIR-BORROW-COVERAGE", "W-MIR-EFFECT-COVERAGE"] {
        assert!(warnings.contains(code), "{warnings}");
    }

    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    let warnings = editor.diagnostics(1);
    assert!(warnings.contains("W-MIR-BORROW-COVERAGE"), "{warnings}");
    assert!(warnings.contains("W-MIR-EFFECT-COVERAGE"), "{warnings}");
    assert_eq!(warnings, cold_diagnostics(&fixture, &uri, source));
    editor.edit(&uri, 2, &accepted);
    assert_eq!(editor.diagnostics(2), "[]");
    assert_eq!(editor.diagnostics(2), "[]");
}

#[test]
fn cli_and_idle_editor_preserve_deferred_and_ordinary_call_coverage() {
    let (_exclusive, fixture, uri) = project();
    let source = r#"
struct View<'a, 'b> { &'a mut &'b i32 pointer; }
@effects(*) pub void consume_view<T>(T view) {}
extern "C" { @effects(*) i32 foreign(&i32 value); }
i32 inspect() {
    i32 value = 7;
    auto slot = &value;
    auto view = View { pointer: &mut slot };
    consume_view(move view);
    return *slot;
}
i32 middle() { return inspect(); }
i32 main() { return middle(); }
"#;
    fs::write(fixture.0.join("main.cavo"), source).unwrap();
    let cli = fixture
        .command()
        .args([
            "check",
            "--no-std",
            "--offline",
            "--manifest-path",
            "Cavo.toml",
        ])
        .env("CAVO_NO_INCREMENTAL", "1")
        .output()
        .unwrap();
    assert!(cli.status.success() && cli.stderr.is_empty(), "{cli:?}");

    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");

    let changed = source.replace("return *slot;", "return foreign(slot);");
    editor.edit(&uri, 2, &changed);
    assert_eq!(editor.diagnostics(2), "[]");
    let warnings = editor.diagnostics(2);
    assert_eq!(
        warnings.matches("W-MIR-BORROW-COVERAGE").count(),
        3,
        "{warnings}"
    );
    assert_eq!(warnings, cold_diagnostics(&fixture, &uri, &changed));

    editor.edit(&uri, 3, source);
    assert_eq!(editor.diagnostics(3), "[]");
    assert_eq!(editor.diagnostics(3), "[]");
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
fn lsp_idle_rechecks_callers_after_a_stored_callback_changes() {
    let (_exclusive, fixture, uri) = project();
    let source = "
        type Select = for<'a> fn(&'a mut i32, &'a mut i32) -> &'a mut i32;
        &'a mut i32 select_first<'a>(&'a mut i32 first, &'a mut i32 second) { return &mut *first; }
        &'a mut i32 select_second<'a>(&'a mut i32 first, &'a mut i32 second) { return &mut *second; }
        void install(&mut Select out) { *out = select_second; }
        i32 entry() {
            i32 first = 1; i32 second = 2;
            Select selected = select_first;
            install(&mut selected);
            auto view = selected(&mut first, &mut second);
            first = 3;
            return *view;
        }
    ";
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    let initial = editor.diagnostics(1);
    assert_eq!(initial, "[]");
    assert_eq!(initial, cold_diagnostics(&fixture, &uri, source));
    editor.trace("idle-finish", "published=true");

    let changed = source.replace("*out = select_second;", "*out = select_first;");
    let diagnostics = check_revision(&fixture, &mut editor, &uri, 2, &changed);
    assert!(diagnostics.contains("E-BORROW-CONFLICT"), "{diagnostics}");
    // Undo can immediately publish the earlier checked snapshot.
    editor.edit(&uri, 3, source);
    assert_eq!(editor.diagnostics(3), initial);
}

#[test]
fn lsp_idle_rechecks_a_recursive_group_when_an_outside_summary_changes() {
    let (_exclusive, fixture, uri) = project();
    let source = r#"
        &'a i32 select_value<'a>(&'a i32 first, &'a i32 second) { return first; }
        &'a i32 start<'a>(&'a i32 first, &'a i32 second, bool done) {
            return choose(first, second, done);
        }
        &'a i32 choose<'a>(&'a i32 first, &'a i32 second, bool done) {
            if (done) { return select_value(first, second); }
            return start(first, second, true);
        }
        i32 entry() {
            i32 first = 1;
            i32 second = 2;
            auto view = start(&first, &second, false);
            second = 3;
            return *view;
        }
    "#;
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let changed = source.replace("return first;", "return second;");
    let diagnostics = check_revision(&fixture, &mut editor, &uri, 2, &changed);
    assert!(diagnostics.contains("E-BORROW-CONFLICT"), "{diagnostics}");
    editor.edit(&uri, 3, source);
    assert_eq!(editor.diagnostics(3), "[]");
}

#[test]
fn lsp_refreshes_call_references_when_a_vtable_changes() {
    let (_exclusive, fixture, uri) = project();
    let source = r#"
        trait Sample { @effects() i32 read(&self); }
        struct Left { i32 value; }
        struct Right { i32 value; }
        impl Sample for Left { @effects() i32 read(&self) { return self.value; } }
        impl Sample for Right { @effects() i32 read(&self) { return self.value; } }
        i32 invoke(&dyn Sample value) { return value.read(); }
        i32 select_value(&Left left, &Right right) { return invoke(left); }
        i32 main() {
            Left left = Left { value: 20 };
            Right right = Right { value: 21 };
            return select_value(&left, &right);
        }
    "#;
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let right = source.replace("invoke(left)", "invoke(right)");
    let literal = right.replace("value: 21", "value: 22");
    for (version, source) in [(2, &right), (3, &literal)] {
        editor.edit(&uri, version, source);
        assert_eq!(editor.diagnostics(version), "[]");
        assert_eq!(
            editor.diagnostics(version),
            cold_diagnostics(&fixture, &uri, source)
        );
        let lowering = editor.trace("mir-lower-validate", "reference_scans=");
        let scans = count(&lowering, "reference_scans=");
        let cache = editor.trace("mir-cache", "bodies=");
        if version == 2 {
            assert!(scans > 1, "{lowering}");
            assert_eq!(scans, count(&cache, "bodies="), "{cache}");
        } else {
            assert_eq!(scans, 1, "{lowering}");
        }
        editor.trace("idle-finish", "published=true");
    }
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
    let (diagnostic, tail) = recheck(&fixture, &mut editor, &uri, 2, &impure, 1);
    assert!(diagnostic.contains("E-CONTRACT-003"), "{diagnostic}");
    assert_eq!(count(&tail, "contract_checks="), 2, "{tail}");

    let shifted = impure.replace("return 4;", "\n    return 5;");
    let (current, tail) = recheck(&fixture, &mut editor, &uri, 3, &shifted, 1);
    assert!(
        current.contains("E-CONTRACT-003") && current != diagnostic,
        "{current}"
    );
    assert_eq!(count(&tail, "contract_checks="), 1, "{tail}");
    assert!(tail.contains("layout_cache=hit"), "{tail}");

    let resized = shifted.replace(
        "return 5;",
        "auto values = [0u64; 37]; _ = values[0]; return 5;",
    );
    let (current, tail) = recheck(&fixture, &mut editor, &uri, 4, &resized, 1);
    assert!(current.contains("E-CONTRACT-003"), "{current}");
    assert!(tail.contains("layout_cache=miss"), "{tail}");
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
    let (diagnostic, tail) = recheck(&fixture, &mut editor, &uri, 2, &parks, 1);
    assert!(
        diagnostic.contains("E-TASK-LIVE") && diagnostic.contains("SuspendSafe"),
        "{diagnostic}"
    );
    assert_eq!(count(&tail, "task_checks="), 2, "{tail}");
    let restored = TASK_SOURCE.replace(
        "while (false) {} quiet();",
        "while (false) {} quiet(); /* restored */",
    );
    assert_eq!(
        recheck(&fixture, &mut editor, &uri, 3, &restored, 1).0,
        "[]"
    );
}

#[test]
fn lsp_drop_elaboration_reuses_bodies_until_the_glue_order_changes() {
    let (_exclusive, fixture, uri) = project();
    let source = "
struct First { i32 value; }
impl Drop for First { void drop(&mut self) { self.value = 0; } }
struct Second { i32 value; }
impl Drop for Second { void drop(&mut self) { self.value = 0; } }
void retained() {}
void edited() { i32 number = 11; }
@pure void caller() { edited(); }
void first() { First item = First { value: 1 }; }
void second() { Second item = Second { value: 2 }; }
void empty(&mut Vec<Second> items) { items.clear(); }
";
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "revision=1");

    let literal = source.replace("number = 11", "number = 12");
    editor.edit(&uri, 2, &literal);
    assert_eq!(editor.diagnostics(2), "[]");
    assert_eq!(
        editor.diagnostics(2),
        cold_diagnostics(&fixture, &uri, &literal)
    );
    let drop = editor.trace("drop-elaborate", "rebuilt=");
    assert_eq!(count(&drop, "rebuilt="), 1, "{drop}");
    assert!(count(&drop, "reused=") > 1, "{drop}");
    editor.trace("idle-finish", "revision=2");

    let reordered = literal.replace("i32 number = 12;", "Second item = Second { value: 12 };");
    editor.edit(&uri, 3, &reordered);
    assert_eq!(editor.diagnostics(3), "[]");
    let diagnostics = editor.diagnostics(3);
    assert!(diagnostics.contains("E-EFFECT-BOUND"), "{diagnostics}");
    assert_eq!(diagnostics, cold_diagnostics(&fixture, &uri, &reordered));
    let lowering = editor.trace("mir-lower-validate", "lowered=");
    let drop = editor.trace("drop-elaborate", "rebuilt=");
    assert!(count(&drop, "reused=") > 0, "{drop}");
    assert!(
        count(&drop, "rebuilt=") > count(&lowering, "lowered="),
        "{lowering}\n{drop}"
    );
    let effect = editor.trace("mir-cache", "state=");
    assert!(effect.contains("state=hit"), "{effect}");
    assert_eq!(
        count(&effect, "effect_scans="),
        count(&lowering, "lowered="),
        "{lowering}\n{effect}"
    );
    assert_eq!(count(&effect, "effect_updates="), 2, "{effect}");
}

#[test]
fn lsp_reuses_verifier_setup_for_the_same_call_instances() {
    let (_exclusive, fixture, uri) = project();
    let source = "
u64 before(u64 number) { return number; }
u64 after(u64 number) { return number + 1; }
u64 other(u64 number) { return number + 2; }
T identity<T: Copy>(T value) { return value; }
u64 edited() { auto value = before(11); return after(value); }
u64 retained() { return identity::<u64>(7); }
";
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, source);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "revision=1");

    let changed_value = source.replace("before(11)", "before(12)");
    let reordered_calls = source.replace("before(11); return after", "after(12); return before");
    let repeated_instance = reordered_calls.replace("after(12)", "after(identity::<u64>(12))");
    let different_instance =
        repeated_instance.replace("return before(value)", "return other(value)");
    for (version, text, setup) in [
        (2, &changed_value, "setup=reused"),
        (3, &reordered_calls, "setup=reused"),
        (4, &repeated_instance, "setup=reused"),
        (5, &different_instance, "setup=rebuilt"),
        (6, &reordered_calls, "setup=rebuilt"),
    ] {
        editor.edit(&uri, version, text);
        assert_eq!(editor.diagnostics(version), "[]");
        assert_eq!(
            editor.diagnostics(version),
            cold_diagnostics(&fixture, &uri, text)
        );
        let trace = editor.trace("mir-lower-validate", "lowered=");
        assert!(trace.contains(setup), "{trace}");
        assert_eq!(count(&trace, "lowered="), 1, "{trace}");
        assert_eq!(count(&trace, "validated="), 1, "{trace}");
        editor.trace("idle-finish", &format!("revision={version}"));
    }
}

#[test]
fn lsp_idle_rechecks_callers_when_implicit_drop_effects_change() {
    let (_exclusive, fixture, uri) = project();
    let original = "
struct Marker { i32 value; }
impl Drop for Marker { void drop(&mut self) { self.value = 2; } }
void keep_glue() { Marker marker = Marker { value: 1 }; }
void leaf() { i32 local = 1; }
@pure void caller() { leaf(); }
";
    let mut editor = Editor::new(&fixture);
    editor.open(&uri, original);
    assert_eq!(editor.diagnostics(1), "[]");
    assert_eq!(editor.diagnostics(1), "[]");
    editor.trace("idle-finish", "published=true");

    let owns_marker = original.replace("i32 local = 1;", "Marker local = Marker { value: 1 };");
    // Bounded Drop preserves the caller's checkpoint decisions. Its effect
    // summary still needs to be revisited against the edited callee.
    let (diagnostic, _) = recheck(&fixture, &mut editor, &uri, 2, &owns_marker, 1);
    assert!(diagnostic.contains("E-EFFECT-BOUND"), "{diagnostic}");
    let restored = original.replace("i32 local = 1;", "i32 local = 3;");
    assert_eq!(
        recheck(&fixture, &mut editor, &uri, 3, &restored, 1).0,
        "[]"
    );
}

fn recheck(
    fixture: &Fixture,
    editor: &mut Editor,
    uri: &str,
    version: u32,
    text: &str,
    checked_bodies: usize,
) -> (String, String) {
    editor.edit(uri, version, text);
    assert_eq!(editor.diagnostics(version), "[]");
    let actual = editor.diagnostics(version);
    let mir = editor.trace("mir-lower-validate", "lowered=");
    assert_eq!(count(&mir, "lowered="), checked_bodies, "{mir}");
    assert_eq!(count(&mir, "validated="), checked_bodies, "{mir}");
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
    let uri = idle_package(&fixture, "");
    (exclusive, fixture, uri)
}

fn idle_package(fixture: &Fixture, directory: &str) -> String {
    let root = fixture.0.join(directory);
    fs::create_dir_all(&root).unwrap();
    let mut sources = vec!["main.cavo".to_owned()];
    fs::write(root.join("main.cavo"), SOURCE).unwrap();
    // Exercise the real background path without importing an unrelated heavy
    // standard module into the diagnostic fixture.
    for i in 0..16 {
        let name = format!("module_{i}.cavo");
        fs::write(root.join(&name), format!("module fixture_{i};")).unwrap();
        sources.push(name);
    }
    fs::write(root.join("Cavo.toml"),
        format!("[package]\nname = \"idle\"\nversion = \"0.1.0\"\nedition = \"0.1\"\nsources = {sources:?}\n")
    ).unwrap();
    fixture_uri(&root.join("main.cavo"))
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
        Self::launch_with(
            fixture,
            full,
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
        )
    }

    fn with_folders(fixture: &Fixture, folders: &[&str]) -> Self {
        let folders = folders
            .iter()
            .map(|name| {
                let uri = fixture_uri(&fixture.0.join(name));
                format!(r#"{{"uri":"{uri}","name":"{name}"}}"#)
            })
            .collect::<Vec<_>>()
            .join(",");
        Self::launch_with(
            fixture,
            false,
            &format!(
                r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"workspaceFolders":[{folders}]}}}}"#
            ),
        )
    }

    fn launch_with(fixture: &Fixture, full: bool, initialize: &str) -> Self {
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
        editor.send(initialize);
        assert!(editor.reply().contains(r#""id":1"#));
        editor
    }

    fn send(&mut self, json: &str) {
        let input = self.child.stdin.as_mut().unwrap();
        write!(input, "Content-Length: {}\r\n\r\n{json}", json.len()).unwrap();
    }

    fn point(
        &mut self,
        id: u8,
        method: &str,
        uri: &str,
        (line, character): (usize, usize),
        extra: &str,
    ) -> String {
        self.send(&format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/{method}","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":{line},"character":{character}}}{extra}}}}}"#));
        self.response(id)
    }

    fn symbols(&mut self, id: u8, query: &str) -> String {
        self.send(&format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"workspace/symbol","params":{{"query":{}}}}}"#,
            LspFixture::source(query)
        ));
        self.response(id)
    }

    fn response(&self, id: u8) -> String {
        let marker = format!(r#""id":{id},"#);
        loop {
            let reply = self.reply();
            if reply.contains(&marker) {
                return reply;
            }
        }
    }

    fn open(&mut self, uri: &str, text: &str) {
        self.send(&format!(r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","version":1,"text":{}}}}}}}"#,
            LspFixture::source(text)));
    }

    fn edit(&mut self, uri: &str, version: u32, text: &str) {
        self.send(&format!(r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{uri}","version":{version}}},"contentChanges":[{{"text":{}}}]}}}}"#,
            LspFixture::source(text)));
    }

    fn save(&mut self, uri: &str) {
        self.send(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didSave","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
        ));
    }

    fn close(&mut self, uri: &str) {
        self.send(&format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didClose","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
        ));
    }

    fn watched(&mut self, uri: &str) {
        self.watched_file(uri, 2);
    }

    fn watched_file(&mut self, uri: &str, kind: u8) {
        self.send(&format!(
            r#"{{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles","params":{{"changes":[{{"uri":"{uri}","type":{kind}}}]}}}}"#
        ));
    }

    fn reply(&self) -> String {
        self.output.recv_timeout(Duration::from_secs(20)).unwrap()
    }

    fn diagnostics(&self, version: u32) -> String {
        Self::diagnostic_payload(&self.reply(), version).to_owned()
    }

    fn diagnostics_for(&self, uri: &str, version: u32) -> String {
        let reply = self.reply();
        assert!(
            reply.contains(&format!(r#""params":{{"uri":"{uri}","#)),
            "{reply}"
        );
        Self::diagnostic_payload(&reply, version).to_owned()
    }

    fn diagnostic_payload(reply: &str, version: u32) -> &str {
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
