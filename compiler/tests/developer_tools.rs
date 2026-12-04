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
    let original = "\ti32 main() {\r\n\t/* {\r\n comment } */\r\n  io::println(f\"{{ {5} }}\");\r\nreturn 0;\r\n  }\r\n";
    let expected = "i32 main() {\r\n\t/* {\r\n comment } */\r\n    io::println(f\"{{ {5} }}\");\r\n    return 0;\r\n}\r\n";
    fs::write(&path, original).unwrap();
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
        response(&replies, format).contains(r#"\n    i32 local = 0;"#),
        "{replies:#?}"
    );
}

struct LspFixture(Vec<String>);

impl LspFixture {
    const URI: &str = "untitled:semantic.cavo";

    fn new(source: &str) -> Self {
        Self(vec![
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#.into(),
            format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{}","version":1,"text":{}}}}}}}"#,
                Self::URI,
                Self::source(source),
            ),
        ])
    }

    fn change(&mut self, source: &str) {
        self.0.push(format!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didChange","params":{{"textDocument":{{"uri":"{}","version":2}},"contentChanges":[{{"text":{}}}]}}}}"#,
            Self::URI, Self::source(source),
        ));
    }

    fn source(source: &str) -> String {
        format!(
            "\"{}\"",
            source
                .replace('\\', "\\\\")
                .replace('"', "\\\"")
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
            Self::URI,
        ))
    }

    fn document(&mut self, method: &str) -> usize {
        self.request(
            &format!("textDocument/{method}"),
            &format!(r#"{{"textDocument":{{"uri":"{}"}}}}"#, Self::URI,),
        )
    }

    fn request(&mut self, method: &str, params: &str) -> usize {
        let id = self.0.len() + 1;
        self.0.push(format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{params}}}"#,
        ));
        id
    }

    fn run(&self) -> Vec<String> {
        request_lsp(&self.0.iter().map(String::as_str).collect::<Vec<_>>())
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
