use std::{
    fmt::Write as _,
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

#[path = "developer_tools/lsp_mir.rs"]
mod lsp_mir;

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!(
                "cavo-tools-fixture-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(directory.parent().unwrap()).unwrap();
        fs::create_dir(&directory).unwrap();
        Self(directory)
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command.current_dir(&self.0);
        command
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn schedule_cli_explores_and_replays_a_checked_spawn() {
    let fixture = Fixture::new();
    let source = fixture.0.join("task.cavo");
    fs::write(
        &source,
        r#"
        import std::task;
        i32 child() { return 17; }
        i32 main() {
            scope {
                match (spawn child()) {
                    .Ok(task) => {
                        match (task.join()) {
                            .Ok(value) => { return value - 17; },
                            _ => { return 1; },
                        }
                    },
                    .Err(_) => { return 2; },
                }
            }
            return 3;
        }
        "#,
    )
    .unwrap();
    let invoke = |arguments: &[&str]| {
        fixture
            .command()
            .arg("test")
            .args(arguments)
            .arg("task.cavo")
            .output()
            .unwrap()
    };
    let systematic = invoke(&[
        "--schedule",
        "systematic",
        "--schedule-bound",
        "4",
        "--record-schedule",
        "task.cavoschedule",
    ]);
    assert!(systematic.status.success(), "{systematic:?}");
    assert!(String::from_utf8_lossy(&systematic.stdout).contains("checked 2 reference schedule"));
    let replay = ["--schedule", "replay", "--replay", "task.cavoschedule"];
    assert!(invoke(&replay).status.success());

    let record = fixture.0.join("task.cavoschedule");
    let original = fs::read_to_string(&record).unwrap();
    fs::write(&record, original.replace("spawn ", "wait ")).unwrap();
    let divergent = invoke(&replay);
    assert_eq!(divergent.status.code(), Some(1), "{divergent:?}");
    assert!(String::from_utf8_lossy(&divergent.stderr).contains("schedule diverged"));

    fs::write(&record, original).unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&source)
        .unwrap()
        .write_all(b"\n")
        .unwrap();
    let changed = invoke(&replay);
    assert!(!changed.status.success(), "{changed:?}");
    assert!(
        String::from_utf8_lossy(&changed.stderr).contains("schedule input or compiler changed")
    );
}

#[test]
fn compile_progress_keeps_piped_output_and_diagnostics_separate() {
    let fixture = Fixture::new();
    let path = fixture.0.join("progress.cavo");
    let invoke = |mode: &str| {
        fixture
            .command()
            .env_remove("CAVO_CACHE_TRACE")
            .args(["check", "--no-std", mode, "progress.cavo"])
            .output()
            .unwrap()
    };
    fs::write(&path, "i32 main() { return 0; }").unwrap();
    let automatic = invoke("--progress=auto");
    let forced = invoke("--progress=always");
    assert!(automatic.status.success());
    assert!(forced.status.success(), "{forced:?}");
    assert_eq!(automatic.stdout, forced.stdout);
    assert!(automatic.stderr.is_empty());
    let lines = std::str::from_utf8(&forced.stderr).unwrap();
    assert!(
        lines.lines().any(|line| line == "cavo: Analyzing sources"),
        "{lines}"
    );
    assert!(!lines.contains('\r') || cfg!(windows), "{lines:?}");

    fs::write(&path, "i32 main() { return missing; }").unwrap();
    let disabled = invoke("--progress=never");
    let failed = invoke("--progress=always");
    assert_eq!(disabled.status.code(), Some(1));
    assert_eq!(failed.status.code(), Some(1));
    let progress_output = std::str::from_utf8(&failed.stderr).unwrap();
    let diagnostics: Vec<_> = progress_output
        .lines()
        .filter(|line| !line.starts_with("cavo: "))
        .collect();
    assert!(progress_output.contains("cavo: Analyzing sources"));
    assert_eq!(
        diagnostics,
        std::str::from_utf8(&disabled.stderr)
            .unwrap()
            .lines()
            .collect::<Vec<_>>()
    );
}

fn fixture_uri(path: &Path) -> String {
    let canonical = path.canonicalize().unwrap();
    let path = canonical.to_str().unwrap();
    #[cfg(windows)]
    let windows_path = path
        .strip_prefix(r"\\?\")
        .unwrap_or(path)
        .replace('\\', "/");
    #[cfg(windows)]
    let path = windows_path.as_str();
    let mut uri = String::from(if path.starts_with('/') {
        "file://"
    } else {
        "file:///"
    });
    for byte in path.bytes() {
        if byte.is_ascii_alphanumeric() || b"/-._~:".contains(&byte) {
            uri.push(char::from(byte));
        } else {
            write!(uri, "%{byte:02X}").unwrap();
        }
    }
    uri
}

#[test]
fn formatter_is_idempotent_and_preserves_non_indentation_bytes() {
    let fixture = Fixture::new();
    let path = fixture.0.join("sample.cavo");
    let interpolation = "io::println(f\"{{ {pair(\r\n\t12,\r\n   30\r\n)} }}\");\r\n";
    let original = format!(
        "\ti32 main() {{\r\n\t/* {{\r\n comment }} */\r\n  {interpolation}return 0;\r\n  }}\r\n"
    );
    let expected = format!(
        "i32 main() {{\r\n\t/* {{\r\n comment }} */\r\n    {interpolation}    return 0;\r\n}}\r\n"
    );
    fs::write(&path, &original).unwrap();
    let invoke = |args: &[&str]| {
        fixture
            .command()
            .args(args)
            .arg("sample.cavo")
            .output()
            .unwrap()
    };
    assert_eq!(invoke(&["fmt", "--check"]).status.code(), Some(1));
    let formatted = invoke(&["fmt"]);
    assert!(formatted.status.success(), "{formatted:?}");
    assert_eq!(formatted.stdout, expected.as_bytes());
    assert_eq!(fs::read_to_string(&path).unwrap(), original);

    let written = invoke(&["fmt", "--write"]);
    assert!(written.status.success(), "{written:?}");
    assert_eq!(fs::read_to_string(&path).unwrap(), expected);
    assert!(invoke(&["fmt", "--check"]).status.success());
    assert_eq!(invoke(&["fmt"]).stdout, expected.as_bytes());

    fs::write(&path, "i32 main( {").unwrap();
    assert_eq!(invoke(&["fmt", "--write"]).status.code(), Some(1));
    assert_eq!(fs::read_to_string(path).unwrap(), "i32 main( {");
}

#[test]
fn formatter_preserves_hanging_alignment_and_indents_continuations() {
    let fixture = Fixture::new();
    let source = concat!(
        "i32 add(i32 first,\n",
        "        i32 second)\n",
        "    requires (first >= 0)\n",
        "{\n",
        "    return first +\n",
        "        second;\n",
        "}\n",
        "i32 main() {\n",
        "    i32[2] values = [\n",
        "        20,\n",
        "        22,\n",
        "    ];\n",
        "    if (add(\n",
        "        values[0],\n",
        "        values[1]\n",
        "    ) == 42 &&\n",
        "        true) {\n",
        "        return 0;\n",
        "    }\n",
        "    return 1;\n",
        "}\n",
    );
    let path = fixture.0.join("continuation.cavo");
    let unindented = source
        .replace("        second;", "second;")
        .replace("        20,", "20,")
        .replace("        values[1]", "values[1]")
        .replace("        true)", "true)")
        .replace("        return 0;", "return 0;");
    fs::write(&path, unindented).unwrap();
    let formatted = fixture
        .command()
        .args(["fmt", "--write"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(formatted.status.success(), "{formatted:?}");
    assert_eq!(fs::read_to_string(&path).unwrap(), source);
    let checked = fixture
        .command()
        .args(["fmt", "--check"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(checked.status.success(), "{checked:?}");
}

#[test]
fn native_test_runner_counts_exits_and_removes_executables() {
    let fixture = Fixture::new();
    fs::write(fixture.0.join("pass.cavo"), "i32 main() { return 0; }").unwrap();
    fs::write(fixture.0.join("fail.cavo"), "i32 main() { return 7; }").unwrap();
    let run = fixture
        .command()
        .args([
            "test",
            "--runtime=none",
            "pass.cavo",
            "fail.cavo",
            "pass.cavo",
        ])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&run.stderr);
    if std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
        && std::env::var_os("CAVO_LLVM_BIN").is_none()
        && ["E-LLVM-TOOLS", "E-LLVM-VERSION"]
            .iter()
            .any(|code| stderr.contains(code))
    {
        return;
    }
    assert_eq!(run.status.code(), Some(1), "{run:?}");
    let output = String::from_utf8(run.stdout).unwrap();
    assert!(
        output.contains("failed (exit 7)") && output.contains("2 passed, 1 failed"),
        "{output}\n{stderr}"
    );
    assert_eq!(fs::read_dir(&fixture.0).unwrap().count(), 2);
}

#[test]
fn manifest_tests_use_production_sources_and_pinned_dependencies() {
    let fixture = Fixture::new();
    let files = [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nlib = { path = \"../lib\" }\n",
        ),
        ("app/src/main.cavo", "i32 main() { return 31; }"),
        (
            "app/src/helpers.cavo",
            "module helpers; import lib::math; @effects(*) pub(package) i32 answer() { return math::value(); }",
        ),
        (
            "app/tests/pass.cavo",
            "import helpers; i32 main() { return helpers::answer() - 7; }",
        ),
        (
            "app/tests/sub/fail.cavo",
            "module failing; i32 main() { return 9; }",
        ),
        (
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        ),
        (
            "lib/src/lib.cavo",
            "module math; @effects(pure, bounded) pub i32 value() { return 7; }",
        ),
        ("lib/tests/ignored.cavo", "invalid dependency test"),
    ];
    for (path, contents) in files {
        let path = fixture.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }
    let manifest = ["--manifest-path", "app/Cavo.toml", "--offline"];
    let lock = fixture
        .command()
        .arg("lock")
        .args(manifest)
        .output()
        .unwrap();
    assert!(lock.status.success(), "{lock:?}");
    let result = fixture
        .command()
        .args(["test", "--runtime=none", "--locked"])
        .args(manifest)
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&result.stderr);
    if std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
        && ["E-LLVM-TOOLS", "E-LLVM-VERSION"]
            .iter()
            .any(|code| errors.contains(code))
    {
        return;
    }
    let output = String::from_utf8_lossy(&result.stdout);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    assert!(
        output.contains("test tests/pass.cavo\n  ok"),
        "{output}\n{errors}"
    );
    assert!(
        output.contains("failed (exit 9)\n1 passed, 1 failed"),
        "{output}\n{errors}"
    );
    assert!(!fixture.0.join("app/target").exists());
}

#[test]
fn lsp_publishes_utf16_diagnostics_for_the_latest_document_revision() {
    let messages = [
        r#"{"jsonrpc":"2.0","id":"before","method":"shutdown"}"#,
        "{",
        r#"{"jsonrpc":"2.0","id":-1,"method":"initialize","params":{"initializationOptions":{"fraction":-1.5e2}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///demo.cavo","languageId":"cavo","version":1,"text":"// 한글\r\n/* \ud83e\udd26 */ $\r\ni32 main() { return 0; }"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///demo.cavo","version":2},"contentChanges":[{"text":"i32 main() { return 0; }"}]}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///demo.cavo","version":1},"contentChanges":[{"text":"!"}]}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///demo.cavo"}}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ];
    let output = request_lsp(&messages);
    assert_eq!(output.len(), 7, "{output:#?}");
    assert!(output[0].contains(r#""code":-32002"#));
    assert!(output[1].contains(r#""code":-32700"#));
    assert!(output[2].contains(r#""positionEncoding":"utf-16"#));
    assert!(output[3].contains("E-LEX-001"));
    assert!(
        output[3].contains(r#""start":{"line":1,"character":9},"end":{"line":1,"character":10}"#),
        "{}",
        output[3]
    );
    assert!(output[4].contains(r#""version":2,"diagnostics":[]"#));
    assert!(output[5].contains(r#""diagnostics":[]"#));
    assert!(output[6].contains(r#""id":2,"result":null"#));
}

#[test]
fn lsp_applies_ranges_in_order_and_rejects_an_invalid_batch() {
    let replies = request_lsp(&[
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"untitled:batch.cavo","version":1,"text":"i32 main() {\r\n  /* 🦊 */\r\n  return 1;\r\n}\r\n"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:batch.cavo","version":2},"contentChanges":[
            {"range":{"start":{"line":1,"character":10},"end":{"line":1,"character":10}},"text":"\r\n  i32 count = 2;"},
            {"range":{"start":{"line":3,"character":9},"end":{"line":3,"character":10}},"text":"count"},
            {"range":{"start":{"line":3,"character":14},"end":{"line":3,"character":14}},"text":" + 1"}
        ]}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":"untitled:batch.cavo"},"position":{"line":3,"character":10}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:batch.cavo","version":3},"contentChanges":[
            {"range":{"start":{"line":2,"character":6},"end":{"line":2,"character":11}},"text":"bad"},
            {"range":{"start":{"line":1,"character":6},"end":{"line":1,"character":7}},"text":""}
        ]}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{"textDocument":{"uri":"untitled:batch.cavo"},"position":{"line":3,"character":10}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:batch.cavo","version":3},"contentChanges":[
            {"range":{"start":{"line":1,"character":5},"end":{"line":1,"character":7}},"text":"🐈"},
            {"text":"i32 main() {\n  i32 result = 1;\n  return 0;\n}\n"},
            {"range":{"start":{"line":2,"character":9},"end":{"line":2,"character":10}},"text":"result"}
        ]}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/definition","params":{"textDocument":{"uri":"untitled:batch.cavo"},"position":{"line":2,"character":10}}}"#,
        r#"{"jsonrpc":"2.0","id":5,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]);
    for (id, line) in [(2, 2), (3, 2), (4, 1)] {
        let reply = replies
            .iter()
            .find(|reply| reply.contains(&format!(r#""id":{id},"result""#)))
            .unwrap();
        assert!(
            reply.contains(&format!(r#""start":{{"line":{line},"character":6}}"#)),
            "{reply}"
        );
    }
    assert!(
        replies
            .iter()
            .any(|r| r.contains(r#""version":3,"diagnostics":[]"#))
    );
}

#[test]
fn lsp_keeps_ranges_and_formatting_aligned_across_mixed_line_endings() {
    let replies = request_lsp(&[
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"untitled:lines.cavo","version":1,"text":"// 한글 🦊\ri32 main() {\r/* 🐈 */ $\rreturn 0;\r}\r"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:lines.cavo","version":2},"contentChanges":[
            {"range":{"start":{"line":2,"character":9},"end":{"line":2,"character":100}},"text":""},
            {"range":{"start":{"line":3,"character":0},"end":{"line":3,"character":0}},"text":"\n"},
            {"range":{"start":{"line":3,"character":100},"end":{"line":3,"character":100}},"text":"$"}
        ]}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":"untitled:lines.cavo"}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:lines.cavo","version":3},"contentChanges":[
            {"range":{"start":{"line":3,"character":100},"end":{"line":3,"character":99}},"text":"$"}
        ]}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"untitled:lines.cavo","version":3},"contentChanges":[
            {"range":{"start":{"line":3,"character":9},"end":{"line":3,"character":10}},"text":""}
        ]}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/formatting","params":{"textDocument":{"uri":"untitled:lines.cavo"},"options":{"tabSize":4,"insertSpaces":true}}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"shutdown"}"#,
        r#"{"jsonrpc":"2.0","method":"exit"}"#,
    ]);
    assert_eq!(replies.len(), 7, "{replies:#?}");
    for (version, line) in [(1, 2), (2, 3)] {
        let diagnostic = &replies[version];
        assert!(diagnostic.contains(&format!(r#""version":{version}"#)));
        assert!(diagnostic.contains("E-LEX-001"), "{diagnostic}");
        assert!(
            diagnostic.contains(&format!(
                r#""start":{{"line":{line},"character":9}},"end":{{"line":{line},"character":10}}"#
            )),
            "{diagnostic}"
        );
    }
    assert!(replies[4].contains(r#""version":3,"diagnostics":[]"#));
    let formatted = response(&replies, 2);
    assert!(
        formatted.contains(r#""result":[{"range":{"start":{"line":3,"character":0},"end":{"line":3,"character":0}},"newText":"    "}]"#),
        "{formatted}"
    );
}

#[test]
fn lsp_navigates_package_aliases_and_unsaved_dependencies() {
    let fixture = Fixture::new();
    let root = "workspace with space";
    let app = "module app; import dep::math;\ni32 main() { /* 🐈 */ return math::value(); }\nvoid accept(math::Tag value) {}";
    let dep = "module math;\n@effects(pure, bounded) pub i32 value() { return 7; }\npub struct Tag { i32 value; }";
    for (path, source) in [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\ndep = { path = \"../lib\" }\n",
        ),
        ("app/src/main.cavo", app),
        (
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        ),
        ("lib/src/math.cavo", dep),
    ] {
        let path = fixture.0.join(root).join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }
    let root = fixture.0.join(root);
    let file = |path: &str| fixture_uri(&root.join(path));
    let app_uri = file("app/src/main.cavo");
    let dep_uri = file("lib/src/math.cavo");
    let open = |uri: &str, source: &str| {
        format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","version":1,"text":{source:?}}}}}}}"#
        )
    };
    let line = app.lines().nth(1).unwrap();
    let character = line[..line.find("value").unwrap()].encode_utf16().count();
    let query = |id: u8, method: &str| {
        format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"textDocument/{method}","params":{{"textDocument":{{"uri":"{app_uri}"}},"position":{{"line":1,"character":{character}}}}}}}"#
        )
    };
    let unsaved = open(&dep_uri, &format!("\n\n{dep}"));
    let messages = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#.into(),
        open(&app_uri, app),
        query(2, "definition"),
        query(3, "hover"),
        query(7, "completion"),
        query(8, "references"),
        format!(
            r#"{{"jsonrpc":"2.0","id":6,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"{app_uri}"}},"position":{{"line":2,"character":18}}}}}}"#
        ),
        unsaved,
        query(4, "definition"),
        format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"textDocument/rename","params":{{"textDocument":{{"uri":"{app_uri}"}},"position":{{"line":1,"character":{character}}},"newName":"read_value"}}}}"#
        ),
        r#"{"jsonrpc":"2.0","id":5,"method":"shutdown"}"#.into(),
        r#"{"jsonrpc":"2.0","method":"exit"}"#.into(),
    ];
    let answers = request_lsp(&messages.iter().map(String::as_str).collect::<Vec<_>>());
    let answer = |id| {
        answers
            .iter()
            .find(|reply| reply.contains(&format!(r#""id":{id},"result""#)))
            .unwrap()
    };
    assert!(
        answer(2).contains(&dep_uri) && answer(2).contains(r#""line":1,"character":32"#),
        "{answers:#?}"
    );
    assert!(
        answer(3).contains("i32") && answer(3).contains("Declared effects"),
        "{answers:#?}"
    );
    assert!(
        answer(6).contains(&dep_uri) && answer(6).contains(r#""line":2,"character":11"#),
        "{answers:#?}"
    );
    assert!(answer(7).contains(r#""label":"value""#), "{answers:#?}");
    assert_eq!(answer(8).matches(&app_uri).count(), 1, "{answers:#?}");
    assert!(!answer(8).contains(&dep_uri), "{answers:#?}");
    assert!(
        answer(4).contains(&dep_uri) && answer(4).contains(r#""line":3,"character":32"#),
        "{answers:#?}"
    );
    let renamed = answer(9);
    assert_eq!(
        renamed.matches(r#""newText":"read_value""#).count(),
        2,
        "{renamed}"
    );
    assert!(
        renamed.contains(&app_uri) && renamed.contains(&dep_uri),
        "{renamed}"
    );
}

#[test]
fn lsp_uses_the_same_package_and_import_resolution_for_navigation_and_completion() {
    let fixture = Fixture::new();
    let source = concat!(
        "module app;\n",
        "i32 main() { return math3d::value() + math3d::math3d::value()\n",
        "    + math3d::nested_count() + math3d::Vector::width(); }\n",
    );
    let uri = matching_import_completion_project(&fixture, source);
    let nested_uri = fixture_uri(&fixture.0.join("lib/src/math.cavo"));
    let direct_uri = fixture_uri(&fixture.0.join("lib/src/root.cavo"));
    let mut session = LspFixture::with_uri(&uri, source);
    let direct = session.point(
        "definition",
        source,
        "math3d::value()",
        "math3d::va".len(),
        "",
    );
    let full = session.point(
        "definition",
        source,
        "math3d::math3d::value()",
        "math3d::math3d::va".len(),
        "",
    );
    let short = session.point(
        "definition",
        source,
        "math3d::nested_count()",
        "math3d::nest".len(),
        "",
    );
    let member = session.point(
        "completion",
        source,
        "math3d::Vector::width()",
        "math3d::Vector::".len(),
        "",
    );
    let edited = source.replace("nested_count()", "nested_co()");
    session.change(&edited);
    let partial = session.point(
        "completion",
        &edited,
        "math3d::nested_co()",
        "math3d::nested_co".len(),
        "",
    );
    let replies = session.run();

    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":1,"diagnostics":[]"#)),
        "{replies:#?}"
    );
    for (id, expected) in [
        (direct, direct_uri),
        (full, nested_uri.clone()),
        (short, nested_uri),
    ] {
        let reply = response(&replies, id);
        assert!(reply.contains(&expected), "{reply}");
    }
    assert_module_completion(response(&replies, member), "width", 2);
    assert_module_completion(response(&replies, partial), "nested_count", 3);
}

fn matching_import_completion_project(fixture: &Fixture, source: &str) -> String {
    for (name, text) in [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nmath3d = { path = \"../lib\" }\n",
        ),
        ("app/src/imports.cavo", "module app; import math3d::math3d;"),
        ("app/src/main.cavo", source),
        (
            "lib/Cavo.toml",
            "[package]\nname = \"math3d\"\nversion = \"0.1.0\"\n",
        ),
        (
            "lib/src/root.cavo",
            "@effects() pub i32 value() { return 2; } i32 nested_count() { return 0; }",
        ),
        (
            "lib/src/math.cavo",
            concat!(
                "module math3d; @effects() pub i32 value() { return 5; } ",
                "@effects() pub i32 nested_count() { return 7; } pub struct Vector {} ",
                "impl Vector { @effects() pub i32 width() { return 3; } }",
            ),
        ),
    ] {
        let path = fixture.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fixture_uri(&fixture.0.join("app/src/main.cavo"))
}

#[test]
fn lsp_completion_and_references_respect_lexical_scope() {
    let messages = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///scope.cavo","version":1,"text":"i32 run(i32 count) {\n  i32 prior = count;\n  { i32 sibling = 0; i32 count = sibling; prior += count; }\n  return count + prior;\n}\ni32 main() { return run(3); }"}}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///scope.cavo"},"position":{"line":3,"character":9}}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/references","params":{"textDocument":{"uri":"file:///scope.cavo"},"position":{"line":3,"character":10},"context":{"includeDeclaration":true}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///scope.cavo","version":2},"contentChanges":[{"text":"i32 run(i32 count) { return co; }"}]}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/completion","params":{"textDocument":{"uri":"file:///scope.cavo"},"position":{"line":0,"character":30}}}"#,
    ];
    let replies = request_lsp(&messages);
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    assert!(replies[2].contains(r#""label":"prior""#), "{replies:#?}");
    assert!(replies[2].contains(r#""label":"count""#), "{replies:#?}");
    assert!(!replies[2].contains("sibling"), "{replies:#?}");
    assert_eq!(
        replies[3].matches("file:///scope.cavo").count(),
        3,
        "{replies:#?}"
    );
    assert!(!replies[3].contains(r#""line":2"#), "{replies:#?}");
    assert!(replies[5].contains(r#""label":"count""#), "{replies:#?}");
}

const MODULE_COMPLETION_CHECKS: [(&str, &str, &str, u8); 10] = [
    ("sibling_step()", "sibling_", "sibling_step", 3),
    ("app::sibling_step()", "app::sibling_", "sibling_step", 3),
    ("support::package_fn()", "support", "support", 9),
    ("support::package_fn()", "support::pack", "package_fn", 3),
    ("support::package_fn()", "support::", "published", 3),
    ("remote::public_count()", "remote::", "public_count", 3),
    (
        "dep::remote::public_count()",
        "dep::remote::",
        "public_count",
        3,
    ),
    (
        "remote::extra::public_leaf()",
        "remote::extra::",
        "public_leaf",
        3,
    ),
    (
        "support::Widget::build_here()",
        "support::Widget::",
        "build_here",
        2,
    ),
    (
        "dep::remote::Widget::build_public()",
        "dep::remote::Widget::",
        "build_public",
        2,
    ),
];

#[test]
fn lsp_completion_uses_shared_module_names_and_imports() {
    let source = concat!(
        "module app;\n",
        "i32 inspect(i32 sibling_step) { return sibling_step; }\n",
        "i32 main() { return sibling_step() + app::sibling_step() + support::package_fn()\n",
        "    + remote::public_count() + dep::remote::public_count() + remote::extra::public_leaf()\n",
        "    + support::Widget::build_here() + dep::remote::Widget::build_public(); }\n",
    );
    let fixture = Fixture::new();
    let uri = module_completion_fixture(&fixture, source);
    let mut session = LspFixture::with_uri(&uri, source);
    let ids = MODULE_COMPLETION_CHECKS
        .map(|(token, prefix, ..)| session.point("completion", source, token, prefix.len(), ""));
    let shadow = session.point("completion", source, "sibling_step;", "sibling_".len(), "");
    let broken = source.replace("return sibling_step()", "return sibling_()");
    session.change(&broken);
    let edited = session.point("completion", &broken, "sibling_()", "sibling_".len(), "");
    let replies = session.run();

    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":1,"diagnostics":[]"#)),
        "{replies:#?}"
    );
    assert!(
        replies.iter().any(|reply| reply.contains("E-NAME-UNKNOWN")),
        "{replies:#?}"
    );
    for (id, (_, _, name, kind)) in ids.into_iter().zip(MODULE_COMPLETION_CHECKS) {
        assert_module_completion(response(&replies, id), name, kind);
    }
    assert!(
        response(&replies, shadow).contains(r#""label":"sibling_step","kind":6,"detail":"i32""#)
    );
    assert!(response(&replies, edited).contains(r#""label":"sibling_step","kind":3"#));
}

fn assert_module_completion(reply: &str, name: &str, kind: u8) {
    assert!(
        reply.contains(&format!(r#""label":"{name}","kind":{kind}"#)),
        "{reply}"
    );
    for hidden in [
        "hidden_local",
        "package_remote",
        "private_remote",
        "private_leaf",
        "build_hidden",
        "build_internal",
        "additionalTextEdits",
    ] {
        assert!(!reply.contains(hidden), "{reply}");
    }
}

fn module_completion_fixture(fixture: &Fixture, source: &str) -> String {
    for (path, text) in [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\ndep = { path = \"../lib\" }\n",
        ),
        ("app/src/main.cavo", source),
        (
            "app/src/helpers.cavo",
            "module app; import support; import dep::remote; i32 sibling_step() { return 2; }",
        ),
        (
            "app/src/support.cavo",
            concat!(
                "module support; @effects(pure, bounded) pub(package) i32 package_fn() { return 3; } ",
                "@effects(pure, bounded) pub i32 published() { return 4; } i32 hidden_local() { return 5; } ",
                "pub struct Widget {} impl Widget { ",
                "@effects(pure, bounded) pub(package) i32 build_here() { return 12; } ",
                "i32 build_hidden() { return 13; } }",
            ),
        ),
        (
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        ),
        (
            "lib/src/remote.cavo",
            concat!(
                "module remote; @effects(pure, bounded) pub i32 public_count() { return 6; } ",
                "@effects(pure, bounded) pub(package) i32 package_remote() { return 7; } i32 private_remote() { return 8; } ",
                "pub struct Widget {} impl Widget { ",
                "@effects(pure, bounded) pub i32 build_public() { return 14; } ",
                "@effects(pure, bounded) pub(package) i32 build_internal() { return 15; } ",
                "i32 build_hidden() { return 16; } }",
            ),
        ),
        (
            "lib/src/leaf.cavo",
            "module remote::extra; @effects(pure, bounded) pub i32 public_leaf() { return 9; } i32 private_leaf() { return 10; }",
        ),
    ] {
        let path = fixture.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fixture_uri(&fixture.0.join("app/src/main.cavo"))
}

const TYPE_COMPLETION_SOURCE: &str = r#"
    enum Event { Idle, Tick(i32), Point { i32 x; } }
    type Notice = Event;
    struct Counter<T> { T value; }
    impl<T> Counter<T> {
        Counter<T> make(T value) { return Counter::<T> { value: move value }; }
        T read(move self) { return move self.value; }
    }
    impl<T: Copy> Counter<T> { T with_copy(T value) { return value; } }
    impl Counter<i32> { i32 int_only() { return 7; } }
    impl Counter<u8> { u8 byte_only() { return 8; } }
    type IntCounter = Counter<i32>;
    struct Owned {}
    impl Drop for Owned { void drop(&mut self) {} }
    impl Owned { Owned create() { return Owned {}; } }
    type OwnedCounter = Counter<Owned>;
    i32 shadow(i32 Event) { return Event; }
    i32 main() {
        _ = OwnedCounter::make(Owned::create());
        _ = Option::Some(Counter::with_copy(7));
        _ = Notice::Tick(4);
        _ = Event::Point { x: 8 };
        auto counter = IntCounter::make(5);
        return IntCounter::read(move counter);
    }
"#;

#[test]
fn lsp_completion_resolves_type_members_and_aliases() {
    let source = TYPE_COMPLETION_SOURCE;
    let mut session = LspFixture::new(source);
    let queries = [
        (
            "Event::Point",
            "Event::",
            &["Idle", "Tick", "Point"][..],
            20,
        ),
        ("Notice::Tick", "Notice::Ti", &["Tick"][..], 20),
        ("Option::Some", "Option::S", &["Some"][..], 20),
        (
            "Counter::with_copy",
            "Counter::with_",
            &["with_copy"][..],
            2,
        ),
        (
            "IntCounter::make",
            "IntCounter::",
            &["make", "read", "int_only", "with_copy"][..],
            2,
        ),
        (
            "OwnedCounter::make",
            "OwnedCounter::",
            &["make", "read"][..],
            2,
        ),
        ("Owned::create", "Owned::", &["create"][..], 2),
    ];
    let ids = queries
        .map(|(needle, prefix, ..)| session.point("completion", source, needle, prefix.len(), ""));
    let replies = session.run();
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    for (id, (_, _, names, kind)) in ids.into_iter().zip(queries) {
        let reply = response(&replies, id);
        assert_eq!(reply.matches(r#""label":"#).count(), names.len(), "{reply}");
        for name in names {
            assert!(
                reply.contains(&format!(r#""label":"{name}","kind":{kind}"#)),
                "{reply}"
            );
        }
    }
    assert!(response(&replies, ids[4]).contains("Counter<i32>"));
}

#[test]
fn lsp_completion_keeps_type_paths_during_edits_and_respects_local_shadowing() {
    let source = TYPE_COMPLETION_SOURCE;
    let broken = format!(
        "{}\nvoid unfinished() {{ _ = IntCounter::; }}",
        source
            .replace("IntCounter::make(5)", "IntCounter::mak(5)")
            .replace("{ return Event; }", "{ return Event::Id; }")
    );
    let mut session = LspFixture::new(source);
    session.change(&broken);
    let incomplete = session.point(
        "completion",
        &broken,
        "IntCounter::mak",
        "IntCounter::mak".len(),
        "",
    );
    let empty = session.point(
        "completion",
        &broken,
        "IntCounter::;",
        "IntCounter::".len(),
        "",
    );
    let shadowed = session.point("completion", &broken, "Event::Id", "Event::Id".len(), "");
    let replies = session.run();
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains("E-METHOD-SELECTION")),
        "{replies:#?}"
    );
    assert!(
        replies.iter().any(|reply| reply.contains("E-PARSE-001")),
        "{replies:#?}"
    );
    assert!(response(&replies, incomplete).contains(r#""label":"make","kind":2"#));
    assert!(response(&replies, empty).contains(r#""label":"int_only","kind":2"#));
    assert!(response(&replies, shadowed).contains(r#""items":[]"#));
}

#[test]
fn lsp_completion_follows_pattern_and_loop_scopes() {
    let source = r#"
        enum Entry { Left(i32), Right(i32), Empty }
        i32 run(Option<i32> input, Entry entry) {
            i32 total = 0;
            if let Some(payload) = input {
                total += payload;
            } else {
                total += 1;
            }
            while let Some(loop_value) = input {
                total += loop_value;
                break;
            }
            i32[2] values = [2, 3];
            for (auto element in values) { total += element; }
            for (i32 index = 0; index < 1; index += 1) { total += index; }
            return match (entry) {
                .Left(arm_value) | .Right(arm_value) if (arm_value > 0) => total + arm_value,
                _ => total
            };
        }
    "#;
    let mut session = LspFixture::new(source);
    let cases = [
        ("input {", "", "input", "Option<i32>", "payload"),
        ("total += payload", "", "payload", "i32", "loop_value"),
        ("total += 1", "", "total", "i32", "payload"),
        ("total += loop_value", "", "loop_value", "i32", "payload"),
        ("values) {", "", "values", "i32[2]", "element"),
        ("total += element", "", "element", "i32", "loop_value"),
        ("index < 1", "index", "index", "i32", "element"),
        ("arm_value > 0", "arm_value", "arm_value", "i32", "index"),
        ("arm_value,", "arm_value", "arm_value", "i32", "payload"),
        ("_ => total", "_ => ", "total", "i32", "arm_value"),
    ];
    let ids = cases
        .map(|(needle, before, ..)| session.point("completion", source, needle, before.len(), ""));
    let replies = session.run();
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    for (id, (needle, _, name, ty, hidden)) in ids.into_iter().zip(cases) {
        let actual = response(&replies, id);
        assert!(actual.contains(&local_item(name, ty)), "{needle}: {actual}");
        assert!(
            !actual.contains(&format!(r#""label":"{hidden}""#)),
            "{needle}: {actual}"
        );
    }
}

#[test]
fn lsp_completion_uses_method_and_closure_bindings_after_an_edit() {
    let source = r#"
        struct Holder { i32 base; }
        impl Holder {
            i32 score(&self, i32 external) {
                i32 anchor = self.base;
                auto lifted = [move anchor](i32 step) -> i32 {
                    auto nested = [move step](i32 bump) -> i32 { bump + step };
                    auto subtotal = nested(step);
                    { bool subtotal = subtotal > 0; _ = subtotal; }
                    subtotal + anchor
                };
                return lifted(external);
            }
        }
    "#;
    let broken = source.replace("subtotal + anchor", "subt + anchor");
    let mut session = LspFixture::new(source);
    let method = session.point(
        "completion",
        source,
        "lifted(external)",
        "lifted(ext".len(),
        "",
    );
    let capture = session.point("completion", source, "auto nested", 0, "");
    let nested = session.point("completion", source, "bump + step", 0, "");
    let initializer = session.point("completion", source, "subtotal > 0", "subtotal".len(), "");
    let shadow = session.point(
        "completion",
        source,
        "_ = subtotal",
        "_ = subtotal".len(),
        "",
    );
    session.change(&broken);
    let unfinished = session.point("completion", &broken, "subt + anchor", "subt".len(), "");
    let replies = session.run();
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    assert!(
        replies.iter().any(|reply| reply.contains("E-NAME-UNKNOWN")),
        "{replies:#?}"
    );
    for (id, name, ty) in [
        (method, "external", "i32"),
        (capture, "anchor", "i32"),
        (capture, "step", "i32"),
        (nested, "bump", "i32"),
        (nested, "step", "i32"),
        (initializer, "subtotal", "i32"),
        (shadow, "subtotal", "bool"),
        (unfinished, "subtotal", "i32"),
    ] {
        let actual = response(&replies, id);
        assert!(actual.contains(&local_item(name, ty)), "{actual}");
    }
    for (id, hidden) in [
        (capture, "external"),
        (nested, "anchor"),
        (nested, "external"),
    ] {
        let actual = response(&replies, id);
        assert!(
            !actual.contains(&format!(r#""label":"{hidden}""#)),
            "{actual}"
        );
    }
}

fn local_item(name: &str, ty: &str) -> String {
    format!(r#""label":"{name}","kind":6,"detail":"{ty}""#)
}

#[test]
fn lsp_completes_contextual_variants_from_the_matched_type() {
    let source = r#"
        enum Reply { Data { Option<i32> value; }, Done }
        i32 unwrap(Result<Option<i32>, i32> value) {
            return match (value) { .Ok(.So) => 1, _ => 0 };
        }
        i32 read(Reply value) {
            return match (value) { .Data { value: .So } => 1, _ => 0 };
        }
        i32 control(Option<i32> first, Option<i32> second) {
            if let .No = first { return 1; }
            while let . = second { break; }
            return 0;
        }
    "#;
    let mut session = LspFixture::new(source);
    let nested = session.point("completion", source, ".Ok(.So", ".Ok(.So".len(), "");
    let record = session.point("completion", source, ".Data", ".Da".len(), "");
    let field = session.point("completion", source, "value: .So", "value: .So".len(), "");
    let present = session.point("completion", source, "let .No", "let .No".len(), "");
    let absent = session.point("completion", source, "while let .", "while let .".len(), "");
    let replies = session.run();
    for (id, variant, owner) in [
        (nested, "Some", "Option"),
        (field, "Some", "Option"),
        (record, "Data", "Reply"),
        (present, "None", "Option"),
    ] {
        let items = response(&replies, id);
        assert!(
            items.contains(&format!(
                r#""items":[{{"label":"{variant}","kind":20,"detail":"{owner}"}}]"#
            )),
            "{items}"
        );
    }
    let items = response(&replies, absent);
    assert!(items.contains(r#""label":"Some","kind":20"#), "{items}");
    assert!(items.contains(r#""label":"None","kind":20"#), "{items}");
}

#[test]
fn lsp_completes_an_unfinished_match_arm_after_an_unsaved_edit() {
    let source = concat!(
        "enum State { Entry(i32), End }\n",
        "i32 read(State state) { return match (state) { .Entry(value) => value, .End => 0 }; }\n",
    );
    let edited = source.replace(".Entry(value) => value, .End => 0", "/* 🐈 */ .");
    let mark = "/* 🐈 */ .";
    let mut session = LspFixture::new(source);
    session.change(&edited);
    let completion = session.point("completion", &edited, mark, mark.len(), "");
    let replies = session.run();
    assert!(replies.iter().any(|reply| reply.contains("E-PARSE-001")));
    let items = response(&replies, completion);
    assert!(items.contains(r#""label":"Entry","kind":20"#), "{items}");
    assert!(items.contains(r#""label":"End","kind":20"#), "{items}");
}

#[test]
fn lsp_signature_help_follows_expression_calls() {
    let source = r#"
        i32 add(i32 lhs, i32 rhs) { return lhs + rhs; }
        i32 by_callback(fn(i32, i32) -> i32 callback) { return (callback)(12, 30); }
        void array(&i32[2] data, usize index) { _ = data[index]; }
        i32 choose(Option<i32> item) {
            return match (item) { .Some(value) => value, .None => 0 };
        }
        i32 main() {
            array(&[3, 4], 0);
            return 12 |> add(add(19, 11));
        }
    "#;
    let mut session = LspFixture::new(source);
    let declaration = session.point("signatureHelp", source, "i32 add(i32 lhs, ", 17, "");
    let pattern = session.point("signatureHelp", source, ".Some(", 6, "");
    let callback = session.point("signatureHelp", source, "(callback)(12, ", 15, "");
    let array = session.point("signatureHelp", source, "array(&[3, 4]", 11, "");
    let inner = session.point("signatureHelp", source, "add(19, 11)", 8, "");
    let pipe = session.point("signatureHelp", source, "add(add(19, 11))", 15, "");
    let replies = session.run();
    for id in [declaration, pattern] {
        assert!(
            response(&replies, id).contains(r#""result":null"#),
            "{replies:#?}"
        );
    }
    assert!(response(&replies, callback).contains("i32 callback(i32, i32)"));
    assert!(response(&replies, callback).contains(r#""activeParameter":1"#));
    let array = response(&replies, array);
    assert!(
        array.contains(r#""label":"void array(&i32[2] data, usize index)""#),
        "{array}"
    );
    assert!(array.contains(r#""activeParameter":0"#), "{array}");
    for id in [inner, pipe] {
        let actual = response(&replies, id);
        assert!(actual.contains("i32 add(i32 lhs, i32 rhs)"), "{actual}");
        assert!(actual.contains(r#""activeParameter":1"#), "{actual}");
    }
}

#[test]
fn lsp_signature_help_uses_instantiated_types_and_recovers_missing_arguments() {
    let source = r#"
        T select<T: Copy>(T value, usize tag) { return value; }
        i32 main() {
            _ = select(7u8, 9);
            return 0;
        }
    "#;
    let mut session = LspFixture::new(source);
    let inferred = session.point("signatureHelp", source, "select(7u8,", 11, "");
    let broken = source.replace("select(7u8, 9)", "select(7u8, ");
    session.change(&broken);
    let incomplete = session.point("signatureHelp", &broken, "select(7u8,", 11, "");
    let replies = session.run();
    let concrete = response(&replies, inferred);
    assert!(
        concrete.contains("u8 select(u8 value, usize tag)"),
        "{concrete}"
    );
    assert!(
        replies.iter().any(|reply| reply.contains("E-PARSE-001")),
        "{replies:#?}"
    );
    let fallback = response(&replies, incomplete);
    assert!(
        fallback.contains("u8 select(u8 value, usize tag)")
            && fallback.contains(r#""activeParameter":1"#),
        "{fallback}"
    );
}

#[test]
fn lsp_hints_and_quick_fixes_use_the_current_snapshot() {
    let messages = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///edit.cavo","version":1,"text":"struct Item { i32 value; }\nItem take(Item data) {\n  auto borrowed = &data;\n  if (borrowed.value == 0) { return Item { value: 1 }; }\n  return move data;\n}"}}}"#,
        r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/inlayHint","params":{"textDocument":{"uri":"file:///edit.cavo"},"range":{"start":{"line":1,"character":0},"end":{"line":5,"character":1}}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///edit.cavo","version":2},"contentChanges":[{"text":"struct Item { i32 value; }\nItem take(Item data) { /* 🐈 */ return data; }"}]}}"#,
        r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///edit.cavo"},"range":{"start":{"line":1,"character":30},"end":{"line":1,"character":45}},"context":{"diagnostics":[],"only":["quickfix"]}}}"#,
        r#"{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///edit.cavo","version":3},"contentChanges":[{"text":"struct Item { i32 value; }\nvoid sink(Item item) {}\ni32 take(Item data) { sink(data); return data.value; }"}]}}"#,
        r#"{"jsonrpc":"2.0","id":4,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///edit.cavo"},"range":{"start":{"line":2,"character":25},"end":{"line":2,"character":33}},"context":{"diagnostics":[]}}}"#,
    ];
    let replies = request_lsp(&messages);
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    for label in [
        r#""label":"move""#,
        r#""label":"shared borrow""#,
        r#""label":"effect("#,
    ] {
        assert!(replies[2].contains(label), "{replies:#?}");
    }
    assert!(replies[3].contains("E-MOVE-EXPLICIT"), "{replies:#?}");
    assert!(replies[4].contains(r#""newText":"move ""#), "{replies:#?}");
    assert!(replies[4].contains(r#""version":2"#), "{replies:#?}");
    assert!(replies[5].contains("E-MOVE-EXPLICIT"), "{replies:#?}");
    assert!(replies[6].contains(r#""result":[]"#), "{replies:#?}");
}

#[test]
fn lsp_inlays_combine_current_and_unchanged_bodies() {
    let source = concat!(
        "i32 before(i32 value) { auto left = &value; return *left; }\n",
        "i32 edited(i32 value) { auto old = &value; return *old; }\n",
        "i32 after(i32 value) { auto unique = &mut value; *unique += 1; return *unique; }\n",
    );
    let edited = source.replace(
        "auto old = &value; return *old;",
        "/* 🐈 */\n    auto current = &mut value;\n    return missing + *current;\n",
    );
    let mut reused = LspFixture::new(source);
    let initial = reused.inlays(0, 3);
    reused.change(&edited);
    let whole = reused.inlays(0, 6);
    let viewport = reused.inlays(5, 6);
    let replies = reused.run();
    let mut fresh = LspFixture::new(&edited);
    let cold = fresh.inlays(0, 6);
    let checked = fresh.run();

    assert!(response(&replies, initial).contains(r#""label":"effect()""#));
    assert!(replies.iter().any(|reply| reply.contains("E-NAME-UNKNOWN")));
    let merged = response(&replies, whole)
        .split_once(r#""result":"#)
        .unwrap()
        .1;
    let expected = response(&checked, cold)
        .split_once(r#""result":"#)
        .unwrap()
        .1;
    assert_eq!(merged, expected);
    assert_eq!(
        merged.matches(r#""label":"shared borrow""#).count(),
        1,
        "{merged}"
    );
    assert_eq!(
        merged.matches(r#""label":"mutable borrow""#).count(),
        2,
        "{merged}"
    );
    assert!(!merged.contains("effect("), "{merged}");
    assert!(response(&replies, viewport).ends_with(concat!(
        r#""result":[{"position":{"line":5,"character":47},"#,
        r#""label":"mutable borrow","paddingLeft":true}]}"#,
    )));
}

const EDITOR_SOURCE: &str = concat!(
    "struct Store { i32 size; }\n",
    "impl Store { pub i32 length(&self, i32 offset, i32 limit) { return self.size + offset + limit; } }\n",
    "struct Other { i32 remote; }\n",
    "i32 previous() { return 7; }\n",
    "i32 edit(&Store store) {\n",
    "  /* 🐈 */ i32 n = store.length(previous(), 3);\n",
    "  return n;\n",
    "}\n",
    "i32 use_it(&Store store) { return edit(store) + previous(); }\n",
);

#[test]
fn lsp_resolves_members_signatures_and_navigation_through_a_body_error() {
    let mut session = LspFixture::new(EDITOR_SOURCE);
    let signature = session.point("signatureHelp", EDITOR_SOURCE, ", 3", 2, "");
    let field = session.point("completion", EDITOR_SOURCE, "self.size", "self.".len(), "");
    let broken = EDITOR_SOURCE.replace("store.length(previous(), 3)", "store.\n");
    session.change(&broken);
    let members = session.point("completion", &broken, "store.\n", "store.".len(), "");
    let navigation = session.point("definition", &broken, "+ previous()", 2, "");
    let calls = session.point(
        "references",
        &broken,
        "+ previous()",
        2,
        r#","context":{"includeDeclaration":true}"#,
    );
    let replies = session.run();
    let signature = response(&replies, signature);
    assert!(
        signature.contains("i32 offset") && signature.contains("i32 limit"),
        "{signature}"
    );
    assert!(signature.contains(r#""activeParameter":1"#), "{signature}");
    assert!(
        response(&replies, field).contains(r#""label":"size","kind":5"#),
        "{replies:#?}"
    );
    let members = response(&replies, members);
    assert!(
        members.contains(r#""label":"length","kind":2"#) && !members.contains("remote"),
        "{members}"
    );
    assert!(
        replies.iter().any(|r| r.contains("E-PARSE-001")),
        "{replies:#?}"
    );
    assert!(
        response(&replies, navigation).contains(r#""line":3,"character":4"#),
        "{replies:#?}"
    );
    assert_eq!(
        response(&replies, calls).matches(LspFixture::URI).count(),
        2,
        "{replies:#?}"
    );
}

#[test]
fn lsp_keeps_later_locals_and_arguments_after_incomplete_paths() {
    let source = concat!(
        "i32 pick(i32 left, i32 right) { return left + right; }\n",
        "i32 inspect(i32 prepared) {\n",
        "    _ = pick(7, prepared);\n",
        "    i32 kept = pick(prepared, 2);\n",
        "    return kept;\n",
        "}\n",
    );
    for path in ["Option::", "Option::<i32>::"] {
        let broken = source.replace("pick(7, prepared)", &format!("pick({path}, prepared)"));
        let mut session = LspFixture::new(source);
        session.change(&broken);
        let argument = session.point("definition", &broken, ", prepared);", 4, "");
        let signature = session.point("signatureHelp", &broken, ", prepared);", 5, "");
        let call = session.point("definition", &broken, "pick(prepared, 2)", 2, "");
        let tail = session.point("completion", &broken, "return kept;", "return ke".len(), "");
        let replies = session.run();
        let diagnostics = replies
            .iter()
            .find(|reply| reply.contains(r#""version":2,"diagnostics""#))
            .unwrap();
        assert!(
            diagnostics.contains("expected an identifier after `::`"),
            "{diagnostics}"
        );
        assert_eq!(
            diagnostics.matches(r#""code":"#).count(),
            1,
            "{diagnostics}"
        );
        assert!(response(&replies, argument).contains(r#""line":1,"character":16"#));
        assert!(response(&replies, signature).contains(r#""activeParameter":1"#));
        assert!(response(&replies, call).contains(r#""line":0,"character":4"#));
        assert!(response(&replies, tail).contains(&local_item("kept", "i32")));
    }
}

#[test]
fn lsp_preserves_dot_completion_after_a_statement_error() {
    let source = concat!(
        "struct Store { i32 count; }\n",
        "i32 inspect(&Store store) {\n",
        "    i32 temporary = 3;\n",
        "    i32 retained = 5;\n",
        "    return store.count + retained;\n",
        "}\n",
    );
    let broken = source
        .replace("i32 temporary = 3;", "i32 temporary = ;")
        .replace(
            "return store.count + retained;",
            "_ = store.;\n    return retained;",
        );
    let mut session = LspFixture::new(source);
    session.change(&broken);
    let members = session.point("completion", &broken, "store.", "store.".len(), "");
    let local = session.point(
        "definition",
        &broken,
        "return retained;",
        "return re".len(),
        "",
    );
    let replies = session.run();
    assert!(response(&replies, members).contains(r#""label":"count","kind":5"#));
    assert!(response(&replies, local).contains(r#""line":3,"character":8"#));
}

#[test]
fn lsp_rename_uses_resolved_bindings_and_rejects_capture() {
    let source = "i32 helper(i32 value) {\n    i32 guard = value;\n    { i32 value = 9; guard += value; }\n    return guard + value;\n}\ni32 main() { return helper(3); }\n";
    let mut session = LspFixture::new(source);
    let prepare = session.point("prepareRename", source, "+ value", 2, "");
    let local = session.point("rename", source, "+ value", 2, r#","newName":"amount""#);
    let function = session.point(
        "rename",
        source,
        "return helper",
        7,
        r#","newName":"read_value""#,
    );
    let conflict = session.point("rename", source, "+ value", 2, r#","newName":"guard""#);
    let invalid = session.point("rename", source, "+ value", 2, r#","newName":"match""#);
    let replies = session.run();
    assert!(
        response(&replies, prepare).contains(r#""placeholder":"value""#),
        "{replies:#?}"
    );
    let edits = response(&replies, local);
    assert_eq!(edits.matches(r#""newText":"amount""#).count(), 3, "{edits}");
    assert!(
        !edits.contains(r#""line":2"#) && edits.contains(r#""version":1"#),
        "{edits}"
    );
    assert_eq!(
        response(&replies, function)
            .matches(r#""newText":"read_value""#)
            .count(),
        2
    );
    for id in [conflict, invalid] {
        assert!(
            response(&replies, id).contains(r#""code":-32602"#),
            "{replies:#?}"
        );
    }
}

#[test]
fn lsp_completion_checks_impl_bounds_and_instance_receivers() {
    let source = r#"
        trait Permit {}
        struct Granted { i32 id; }
        struct Denied { i32 id; }
        impl Permit for Granted {}
        struct Wrapper<T> { T value; i32 shared; }
        impl<T: Permit> Wrapper<T> { i32 allowed(&self) { return self.shared; } }
        i32 disabled(&Wrapper<Denied> slot) { return slot.shared; }
        i32 enabled(&Wrapper<Granted> usable) { return usable.allowed(); }
        trait Metric { i32 threshold(i32 input); i32 measure(&self); }
        i32 take<T: Metric>(&T meter) { return meter.measure(); }
    "#;
    let mut session = LspFixture::new(source);
    let denied = session.point("completion", source, "slot.shared", "slot.".len(), "");
    let granted = session.point(
        "completion",
        source,
        "usable.allowed()",
        "usable.".len(),
        "",
    );
    let bound = session.point("completion", source, "meter.measure()", "meter.".len(), "");
    let updated = format!("{source}\nimpl Permit for Denied {{}}\n");
    session.change(&updated);
    let newly_granted = session.point("completion", &updated, "slot.shared", "slot.".len(), "");
    let replies = session.run();
    let denied = response(&replies, denied);
    assert!(
        denied.contains(r#""label":"value","kind":5,"detail":"Denied""#),
        "{denied}"
    );
    assert!(!denied.contains(r#""label":"allowed""#), "{denied}");
    for id in [granted, newly_granted] {
        let available = response(&replies, id);
        assert!(
            available.contains(r#""label":"allowed","kind":2"#),
            "{available}"
        );
    }
    let bound = response(&replies, bound);
    assert!(bound.contains(r#""label":"measure","kind":2"#), "{bound}");
    assert!(!bound.contains(r#""label":"threshold""#), "{bound}");
}

#[test]
fn lsp_completion_displays_receiver_specializations() {
    let source = r#"
        struct Granted { i32 id; }
        struct Wrapper<T> { T value; }
        impl<T> Wrapper<T> {
            T accept<U>(&self, T value, U extra) { return move value; }
        }
        trait Read<T> { T select(&self, T fallback) { return move fallback; } }
        trait OptionalRead<T>: Read<Option<T>> {}
        impl Read<Granted> for Granted {}
        Granted direct(&Wrapper<Granted> usable, Granted value) {
            return usable.accept(move value, 3);
        }
        Granted with_default(&Granted entry, Granted value) { return entry.select(move value); }
        Option<Granted> with_bound<R: OptionalRead<Granted>>(&R optional) {
            return optional.select(None);
        }
        Granted with_dyn(&dyn Read<Granted> object) {
            return object.select(Granted { id: 1 });
        }
    "#;
    let mut session = LspFixture::new(source);
    let direct = session.point("completion", source, "usable.accept", "usable.".len(), "");
    let default = session.point("completion", source, "entry.select", "entry.".len(), "");
    let bound = session.point(
        "completion",
        source,
        "optional.select",
        "optional.".len(),
        "",
    );
    let dynamic = session.point("completion", source, "object.select", "object.".len(), "");
    let unfinished = source.replace("usable.accept(move value, 3)", "usable.");
    session.change(&unfinished);
    let partial = session.point("completion", &unfinished, "usable.", "usable.".len(), "");
    let replies = session.run();
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    for (id, expected) in [
        (direct, "fn(&Wrapper<Granted>, Granted, T1) -> Granted"),
        (default, "fn(&Granted, Granted) -> Granted"),
        (bound, "fn(&T0, Option<Granted>) -> Option<Granted>"),
        (dynamic, "fn(&dyn Read<Granted>, Granted) -> Granted"),
        (partial, "fn(&Wrapper<Granted>, Granted, T1) -> Granted"),
    ] {
        let reply = response(&replies, id);
        assert!(reply.contains(expected), "{reply}");
    }
    assert!(
        replies.iter().any(|r| r.contains("E-PARSE-001")),
        "{replies:#?}"
    );
}

#[test]
fn lsp_renames_a_field_and_keeps_shorthand_bindings_intact() {
    let source = concat!(
        "struct Store { i32 size; }\n",
        "struct Other { i32 size; }\n",
        "i32 build(i32 size) {\n",
        "    Store store = Store { size };\n",
        "    Other unrelated = Other { size: 0 };\n",
        "    return store.size + unrelated.size + size;\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let rename = session.point(
        "rename",
        source,
        "store.size",
        "store.".len(),
        r#","newName":"count""#,
    );
    let replies = session.run();
    let edits = response(&replies, rename);
    assert_eq!(edits.matches(r#""newText":"count""#).count(), 2, "{edits}");
    assert!(edits.contains(r#""newText":"count: size""#), "{edits}");
    assert!(!edits.contains(r#""line":4"#), "{edits}");
}

#[test]
fn lsp_rejects_field_renames_that_turn_pattern_bindings_into_constants() {
    let global = concat!(
        "const i32 value = 2;\n",
        "struct Pair { i32 value; i32 tag; }\n",
        "i32 read(Pair pair) {\n",
        "    return match (move pair) { Pair { value, tag: 1 } => value, _ => 0 };\n",
        "}\n",
    );
    let local = concat!(
        "enum Event { Item { i32 value; i32 tag; }, Done }\n",
        "i32 read(Event event) {\n",
        "    const i32 value = 2;\n",
        "    return match (move event) { .Item { value, tag: 1 } => value, _ => 0 };\n",
        "}\n",
    );
    for source in [global, local] {
        let mut session = LspFixture::new(source);
        let field = session.point(
            "rename",
            source,
            "i32 value; i32 tag",
            4,
            r#","newName":"count""#,
        );
        let binding = session.point("rename", source, "=> value", 3, r#","newName":"amount""#);
        let replies = session.run();
        assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
        let field = response(&replies, field);
        assert!(field.contains(r#""code":-32602"#), "{field}");
        let binding = response(&replies, binding);
        assert!(
            binding.contains(r#""newText":"value: amount""#),
            "{binding}"
        );
        assert!(binding.contains(r#""newText":"amount""#), "{binding}");
    }
}

#[test]
fn lsp_preserves_both_pattern_bindings_when_renaming_a_field() {
    let source = concat!(
        "struct Pair { i32 value; i32 tag; }\n",
        "i32 read(Pair pair) {\n",
        "    return match (move pair) {\n",
        "        Pair { value, tag: 1 } | Pair { value, tag: 2 } => value,\n",
        "        _ => 0,\n",
        "    };\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let rename = session.point(
        "rename",
        source,
        "i32 value; i32 tag",
        4,
        r#","newName":"count""#,
    );
    let replies = session.run();
    assert!(replies[1].contains(r#""diagnostics":[]"#), "{replies:#?}");
    let edits = response(&replies, rename);
    assert_eq!(
        edits.matches(r#""newText":"count: value""#).count(),
        2,
        "{edits}"
    );
    assert_eq!(edits.matches(r#""newText":"count""#).count(), 1, "{edits}");
}

#[test]
fn lsp_renames_bindings_in_record_and_variant_shorthands() {
    let source = concat!(
        "struct Store { i32 size; }\n",
        "enum Event { Item { i32 size; }, Done }\n",
        "i32 build(i32 size) {\n",
        "    Store store = Store { size };\n",
        "    Event event = Event::Item { size };\n",
        "    return store.size + match (event) { .Item { size } => size, .Done => 0 } + size;\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let initializer = session.point("rename", source, "+ size;\n", 2, r#","newName":"amount""#);
    let pattern = session.point("rename", source, "=> size", 3, r#","newName":"item_size""#);
    let replies = session.run();
    let initializer = response(&replies, initializer);
    assert_eq!(
        initializer.matches(r#""newText":"amount""#).count(),
        2,
        "{initializer}"
    );
    assert_eq!(
        initializer.matches(r#""newText":"size: amount""#).count(),
        2,
        "{initializer}"
    );
    let pattern = response(&replies, pattern);
    assert_eq!(
        pattern.matches(r#""newText":"item_size""#).count(),
        1,
        "{pattern}"
    );
    assert!(
        pattern.contains(r#""newText":"size: item_size""#),
        "{pattern}"
    );
}

#[test]
fn lsp_warns_about_variant_like_bindings_and_allows_rename() {
    let source = concat!(
        "Option<i32> read(Result<Option<i32>, i32> input) {\n",
        "    return match (input) { Ok(None) => None, Err(_) => Option::None };\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let rename = session.point("rename", source, "=> None", 3, r#","newName":"value""#);
    session.change(&source.replace("Ok(None) => None,", "Ok(value) => value,"));
    let replies = session.run();
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""severity":2,"code":"W-MATCH-VARIANT-BINDING""#)),
        "{replies:#?}"
    );
    let edits = response(&replies, rename);
    assert_eq!(edits.matches(r#""newText":"value""#).count(), 2, "{edits}");
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":2,"diagnostics":[]"#)),
        "{replies:#?}"
    );
}

#[test]
fn lsp_renames_contextual_variants_after_a_semicolon_free_match() {
    let source = concat!(
        "enum Event { Item(i32), Done }\n",
        "i32 main() {\n",
        "    Event event = Event::Item(2);\n",
        "    i32 total = 0;\n",
        "    match (event) { .Item(n) => { total = n; }, .Done => {} }\n",
        "    i32[1] values = [total];\n",
        "    return values[0];\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let edited = source.replace("Item(2)", "Item(25)");
    session.change(&edited);
    let definition = session.point("definition", &edited, ".Item(n)", 1, "");
    let rename = session.point("rename", &edited, ".Item(n)", 2, r#","newName":"Value""#);
    let replies = session.run();
    assert!(
        response(&replies, definition).contains(r#""start":{"line":0,"character":13}"#),
        "{replies:#?}"
    );
    let edits = response(&replies, rename);
    assert_eq!(edits.matches(r#""newText":"Value""#).count(), 3, "{edits}");
}

#[test]
fn lsp_resolves_and_renames_constant_patterns() {
    let source =
        "const u8 READY = 1;\ni32 f(u8 value) { return match (value) { READY => 42, _ => 0 }; }\n";
    let mut session = LspFixture::new(source);
    let definition = session.point("definition", source, "READY =>", 0, "");
    let rename = session.point("rename", source, "READY =>", 0, r#","newName":"ACTIVE""#);
    let replies = session.run();
    assert!(
        response(&replies, definition).contains(r#""start":{"line":0,"character":9}"#),
        "{replies:#?}"
    );
    let edits = response(&replies, rename);
    assert_eq!(edits.matches(r#""newText":"ACTIVE""#).count(), 2, "{edits}");
}

#[test]
fn lsp_renames_every_pattern_alternative_as_one_binding() {
    let source = concat!(
        "struct Pair { i32 value; i32 flag; }\n",
        "i32 earlier() { return 1; }\n",
        "i32 read(Pair pair) {\n",
        "    return match (move pair) {\n",
        "        Pair { value, flag: 1 } | (Pair { value, flag: 2 } | Pair { value, .. }) => value,\n",
        "    };\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let source = &source.replace("return 1;", "return 100;");
    session.change(source);
    let references = session.point(
        "references",
        source,
        "=> value",
        3,
        r#","context":{"includeDeclaration":true}"#,
    );
    let rename = session.point("rename", source, "=> value", 3, r#","newName":"amount""#);
    let replies = session.run();
    assert_eq!(
        response(&replies, references)
            .matches(LspFixture::URI)
            .count(),
        4,
        "{replies:#?}"
    );
    let edits = response(&replies, rename);
    assert_eq!(
        edits.matches(r#""newText":"value: amount""#).count(),
        3,
        "{edits}"
    );
    assert_eq!(edits.matches(r#""newText":"amount""#).count(), 1, "{edits}");
}

#[test]
fn lsp_rename_follows_nested_closure_captures_and_rejects_collisions() {
    let source = concat!(
        "i32 run(i32 value) {\n",
        "    auto outer = [move value](i32 extra) -> i32 {\n",
        "        auto inner = [&value]() -> i32 { value };\n",
        "        inner() + extra\n",
        "    };\n",
        "    { i32 value = 9; }\n",
        "    return outer(1);\n",
        "}\n",
    );
    let mut session = LspFixture::new(source);
    let go = session.point("definition", source, "{ value };", 2, "");
    let rename = session.point("rename", source, "{ value };", 2, r#","newName":"amount""#);
    let conflict = session.point("rename", source, "{ value };", 2, r#","newName":"extra""#);
    let replies = session.run();
    assert!(
        response(&replies, go).contains(r#""start":{"line":0,"character":12}"#),
        "{replies:#?}"
    );
    let edits = response(&replies, rename);
    assert_eq!(edits.matches(r#""newText":"amount""#).count(), 4, "{edits}");
    assert!(!edits.contains(r#""line":5"#), "{edits}");
    assert!(
        response(&replies, conflict).contains(r#""code":-32602"#),
        "{replies:#?}"
    );
}

#[test]
fn lsp_lists_implementations_of_resolved_traits() {
    let source = "trait Shape { i32 size(&self); }\nstruct Boxed { i32 size; }\nimpl Shape for Boxed { i32 size(&self) { return self.size; } }\n";
    let mut session = LspFixture::new(source);
    let go = session.point("implementation", source, "trait Shape", 6, "");
    let replies = session.run();
    assert!(
        response(&replies, go).contains(r#""start":{"line":2"#),
        "{replies:#?}"
    );
}

#[test]
fn lsp_provides_import_edits_symbols_semantic_tokens_and_formatting() {
    let source = "struct Store { i32 size; }\ni32 helper(Store store) {\ni32 local = 0;\n/* 🐈 */ return store.size;\n}\nf64 compute(f64 x) { return sqr; }\n";
    let mut session = LspFixture::new(source);
    let complete = session.point("completion", source, "sqr;", 3, "");
    let document = session.document("documentSymbol");
    let workspace = session.request("workspace/symbol", r#"{"query":"hel"}"#);
    let tokens = session.document("semanticTokens/full");
    let format = session.document("formatting");
    let replies = session.run();
    let import = response(&replies, complete);
    assert!(
        import.contains(r#""newText":"math::sqrt""#)
            && import.contains(r#""newText":"import std::math;\n""#),
        "{import}"
    );
    assert!(
        response(&replies, document).contains(r#""name":"Store","kind":23"#),
        "{replies:#?}"
    );
    assert!(
        response(&replies, workspace).contains(r#""name":"helper","kind":12"#),
        "{replies:#?}"
    );
    let tokens = response(&replies, tokens);
    // The return line's first semantic token follows an astral character.
    assert!(tokens.contains("1,16,5,8,0,0,6,4,7,0"), "{tokens}");
    assert!(
        response(&replies, format).contains(r#""newText":"    ""#),
        "{replies:#?}"
    );
}

#[test]
fn lsp_auto_import_uses_the_real_module_terminator() {
    let header = "module example::app /* semicolon ; and 🐈 */ ;";
    let source = format!("{header}\r\nf64 compute(f64 x) {{ return sqr(x); }}\r\n");
    let mut session = LspFixture::new(&source);
    let completion = session.point("completion", &source, "sqr(x)", 3, "");
    let fixed = source
        .replace(header, &format!("{header}\r\nimport std::math;"))
        .replace("sqr(x)", "math::sqrt(x)");
    session.change(&fixed);
    let replies = session.run();
    let reply = response(&replies, completion);
    let column = header.encode_utf16().count();
    let expected = format!(
        r#""additionalTextEdits":[{{"range":{{"start":{{"line":0,"character":{column}}},"end":{{"line":0,"character":{column}}}}},"newText":"\r\nimport std::math;"}}]"#,
    );
    assert!(
        reply.contains(&expected) && reply.contains(r#""newText":"math::sqrt""#),
        "{reply}"
    );
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":2,"diagnostics":[]"#)),
        "{replies:#?}"
    );
}

#[test]
fn lsp_auto_import_selects_matching_exports_from_the_current_package() {
    let fixture = Fixture::new();
    let source = "module app;\ni32 main() { return read_meas(); }";
    let uri = module_completion_fixture(&fixture, source);
    fs::write(
        fixture.0.join("app/src/metrics.cavo"),
        concat!(
            "module metrics; ",
            "@effects() pub i32 read_measurement() { return 42; } ",
            "@effects() pub i32 reset_measurements() { return 0; } ",
            "i32 read_measurement_raw() { return 1; }",
        ),
    )
    .unwrap();
    let mut session = LspFixture::with_uri(&uri, source);
    let completion = session.point("completion", source, "read_meas()", 9, "");
    let replies = session.run();
    let reply = response(&replies, completion);
    assert!(
        reply.contains(r#""newText":"metrics::read_measurement""#),
        "{reply}"
    );
    assert!(
        reply.contains(r#""newText":"\nimport metrics;""#),
        "{reply}"
    );
    assert!(!reply.contains("read_measurement_raw"), "{reply}");
    assert!(!reply.contains("reset_measurements"), "{reply}");
}

fn dependency_completion_fixture(fixture: &Fixture, source: &str) -> String {
    for (path, text) in [
        (
            "app/Cavo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nmesh = { path = \"../geo\" }\n",
        ),
        ("app/src/main.cavo", source),
        (
            "geo/Cavo.toml",
            "[package]\nname = \"geometry_lib\"\nversion = \"0.1.0\"\n[dependencies]\nshape = { path = \"../shape\" }\n",
        ),
        (
            "geo/src/geometry.cavo",
            concat!(
                "module geometry; ",
                "@effects() pub i32 normal_score() { return 42; } ",
                "@effects() pub(package) i32 normal_score_package() { return 1; } ",
                "i32 normal_score_private() { return 2; }",
            ),
        ),
        (
            "geo/src/root.cavo",
            "@effects() pub i32 normal_score_root() { return 32; }",
        ),
        (
            "shape/Cavo.toml",
            "[package]\nname = \"shape\"\nversion = \"0.1.0\"\n",
        ),
        (
            "shape/src/detail.cavo",
            "module detail; @effects() pub i32 normal_score_transitive() { return 3; }",
        ),
    ] {
        let path = fixture.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fixture_uri(&fixture.0.join("app/src/main.cavo"))
}

#[test]
fn lsp_auto_import_uses_direct_dependency_aliases_and_visibility() {
    let fixture = Fixture::new();
    let source = "module app;\ni32 main() { return normal_sc(); }";
    let uri = dependency_completion_fixture(&fixture, source);
    let mut session = LspFixture::with_uri(&uri, source);
    let completion = session.point("completion", source, "normal_sc()", 9, "");
    session.change(
        "module app;\nimport mesh::geometry;\ni32 main() { return geometry::normal_score(); }",
    );
    let replies = session.run();
    let reply = response(&replies, completion);
    for expected in [
        r#""newText":"geometry::normal_score""#,
        r#""newText":"\nimport mesh::geometry;""#,
        r#""newText":"mesh::normal_score_root""#,
    ] {
        assert!(reply.contains(expected), "{reply}");
    }
    for hidden in [
        "normal_score_package",
        "normal_score_private",
        "normal_score_transitive",
        "geometry_lib",
        "__cavo_pkg_",
    ] {
        assert!(!reply.contains(hidden), "{reply}");
    }
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":2,"diagnostics":[]"#)),
        "{replies:#?}"
    );
}

#[test]
fn lsp_auto_import_keeps_existing_module_names_when_a_dependency_name_collides() {
    let fixture = Fixture::new();
    let source = "module app;\ni32 main() { return normal_sc() + geometry::other(); }";
    let uri = dependency_completion_fixture(&fixture, source);
    fs::write(
        fixture.0.join("app/src/geometry.cavo"),
        "module geometry; @effects() pub i32 other() { return 0; }",
    )
    .unwrap();
    let mut session = LspFixture::with_uri(&uri, source);
    let completion = session.point("completion", source, "normal_sc()", 9, "");
    session.change(&source.replace("normal_sc()", "mesh::geometry::normal_score()"));
    let replies = session.run();
    let reply = response(&replies, completion);
    assert!(
        reply.contains(r#""newText":"mesh::geometry::normal_score""#),
        "{reply}"
    );
    assert!(!reply.contains("additionalTextEdits"), "{reply}");
    assert!(
        replies
            .iter()
            .any(|reply| reply.contains(r#""version":2,"diagnostics":[]"#)),
        "{replies:#?}"
    );
}

#[test]
fn lsp_encodes_utf16_semantic_tokens_after_a_body_edit() {
    let source = "i32 sum(i32 value) {\r\n  /* 한🦊 */ return value;\r\n}\r\ni32 other(i32 item) { /* 🐈 */ return sum(item); }";
    let mut session = LspFixture::new(source);
    let before = session.document("semanticTokens/full");
    session.change(&source.replace("/* 한🦊 */ return", "/* 한🦊 */\r\n    return"));
    let after = session.document("semanticTokens/full");
    let replies = session.run();
    assert!(
        response(&replies, before).contains(
            r#""data":[0,4,3,5,1,0,8,5,8,1,1,19,5,8,0,2,4,5,5,1,0,10,4,8,1,0,24,3,5,0,0,4,4,8,0]"#,
        ),
        "{replies:#?}"
    );
    assert!(
        response(&replies, after).contains(
            r#""data":[0,4,3,5,1,0,8,5,8,1,2,11,5,8,0,2,4,5,5,1,0,10,4,8,1,0,24,3,5,0,0,4,4,8,0]"#,
        ),
        "{replies:#?}"
    );
}

struct LspFixture {
    uri: String,
    messages: Vec<String>,
}

impl LspFixture {
    const URI: &str = "untitled:semantic.cavo";

    fn new(source: &str) -> Self {
        Self::with_uri(Self::URI, source)
    }

    fn with_uri(uri: &str, source: &str) -> Self {
        Self {
            uri: uri.into(),
            messages: vec![
                r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#.into(),
                format!(
                    r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","version":1,"text":{}}}}}}}"#,
                    Self::source(source),
                ),
            ],
        }
    }

    fn change(&mut self, source: &str) {
        self.messages.push(format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
            self.uri, Self::source(source),
        ));
    }

    fn source(source: &str) -> String {
        format!(
            "\"{}\"",
            source
                .replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\r', "\\r")
                .replace('\n', "\\n")
        )
    }

    fn point(
        &mut self,
        method: &str,
        source: &str,
        needle: &str,
        after: usize,
        extra: &str,
    ) -> usize {
        let before = &source[..source.find(needle).unwrap() + after];
        let line = before.bytes().filter(|b| *b == b'\n').count();
        let character = before.rsplit('\n').next().unwrap().encode_utf16().count();
        self.request(&format!("textDocument/{method}"), &format!(
            r#"{{"textDocument":{{"uri":"{}"}},"position":{{"line":{line},"character":{character}}}{extra}}}"#,
            self.uri,
        ))
    }

    fn document(&mut self, method: &str) -> usize {
        self.request(
            &format!("textDocument/{method}"),
            &format!(r#"{{"textDocument":{{"uri":"{}"}}}}"#, self.uri,),
        )
    }

    fn inlays(&mut self, first: usize, end: usize) -> usize {
        self.request("textDocument/inlayHint", &format!(
            r#"{{"textDocument":{{"uri":"{}"}},"range":{{"start":{{"line":{first},"character":0}},"end":{{"line":{end},"character":0}}}}}}"#,
            self.uri,
        ))
    }

    fn request(&mut self, method: &str, params: &str) -> usize {
        let id = self.messages.len() + 1;
        self.messages.push(format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{params}}}"#,
        ));
        id
    }

    fn run(&self) -> Vec<String> {
        request_lsp(&self.messages.iter().map(String::as_str).collect::<Vec<_>>())
    }
}

fn response(replies: &[String], id: usize) -> &str {
    let marker = format!(r#""id":{id},"#);
    replies
        .iter()
        .find(|reply| reply.contains(&marker))
        .unwrap_or_else(|| panic!("missing {id} in {replies:#?}"))
}

fn request_lsp(messages: &[&str]) -> Vec<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args(["lsp", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    for body in messages {
        write!(input, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
    }
    drop(input);
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{result:?}"
    );
    let mut remaining = std::str::from_utf8(&result.stdout).unwrap();
    let mut messages = Vec::new();
    while !remaining.is_empty() {
        let (header, rest) = remaining.split_once("\r\n\r\n").unwrap();
        let length = header
            .strip_prefix("Content-Length: ")
            .unwrap()
            .parse()
            .unwrap();
        let (body, rest) = rest.split_at(length);
        messages.push(body.into());
        remaining = rest;
    }
    messages
}

#[test]
fn bindgen_checks_target_layout_and_emits_unreviewed_summary() {
    let Some(bin) = std::env::var_os("CAVO_LLVM_BIN") else {
        assert!(std::env::var_os("CAVO_NATIVE_REQUIRED").is_none());
        return;
    };
    let fixture = Fixture::new();
    let clang = PathBuf::from(bin).join(format!("clang{}", std::env::consts::EXE_SUFFIX));
    let target = Command::new(&clang).arg("-dumpmachine").output().unwrap();
    assert!(target.status.success());
    let target = std::str::from_utf8(&target.stdout).unwrap().trim();
    let header = "typedef struct Pair { int id; double value; } Pair;\n\
        typedef const int Tag;\n\
        enum Values { INITIAL = 7, NEXT };\n\
        long revise(Pair input, Tag *tag);\n";
    fs::write(fixture.0.join("api.h"), header).unwrap();
    fs::write(
        fixture.0.join("api.c"),
        "#include \"api.h\"\nlong revise(Pair input, Tag *tag) { return input.id + *tag; }\n",
    )
    .unwrap();
    let object = Command::new(&clang)
        .current_dir(&fixture.0)
        .arg(format!("--target={target}"))
        .args(["-c", "api.c", "-o", "api.o"])
        .output()
        .unwrap();
    assert!(object.status.success(), "{object:?}");
    let bind = || {
        fixture
            .command()
            .args([
                "bindgen",
                "api.h",
                "--target",
                target,
                "--library-object",
                "api.o",
                "-o",
                "out",
            ])
            .output()
            .unwrap()
    };
    let outcome = bind();
    assert!(outcome.status.success(), "{outcome:?}");
    let read = |name: &str| fs::read_to_string(fixture.0.join("out").join(name)).unwrap();
    assert!(read("bindings.cavo").contains("ptr<const i32>"));
    assert!(read("bindings.cavo").contains("const i32 NEXT = 8;"));
    assert!(read("verify.c").contains("offsetof(struct Pair, value)"));
    assert!(read("manifest.json").contains(target));
    let summary = read("summary.json");
    assert!(summary.contains(r#""schema": 3"#) && summary.contains(r#""no_retain": null"#));
    assert!(!bind().status.success());
    assert_eq!(read("summary.json"), summary);
}

#[test]
fn bindgen_rejects_bitfields_without_publishing_a_binding() {
    if std::env::var_os("CAVO_LLVM_BIN").is_none() {
        assert!(std::env::var_os("CAVO_NATIVE_REQUIRED").is_none());
        return;
    }
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("api.h"),
        "struct Packed { unsigned int flag : 1; }; int run(struct Packed item);",
    )
    .unwrap();
    let result = fixture
        .command()
        .args([
            "bindgen",
            "api.h",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--library-object",
            "api.o",
            "-o",
            "out",
        ])
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("bitfield"),
        "{result:?}"
    );
    assert!(!fixture.0.join("out").exists());
}
