use cavo_compiler::{
    Compilation,
    external::{Digest, interface},
};
use std::{
    fmt::Write as _,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new(source: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!(
                "diagnostic-usability-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir(&root).unwrap();
        let fixture = Self(root);
        fs::write(fixture.source(), source).unwrap();
        fixture
    }
    fn source(&self) -> PathBuf {
        self.0.join("user input.cavo")
    }
    fn command(&self, mode: &str) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command.arg(mode).arg(self.source()).env("PATH", "");
        command
    }
    fn summary(&self) -> (PathBuf, Digest) {
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(self.source(), fs::read_to_string(self.source()).unwrap())
            .unwrap();
        compilation.parse(file);
        let hir = compilation
            .check_types()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let functions =
            interface::interfaces(&hir, &compilation.symbols, &compilation.sources).unwrap();
        let function = functions
            .iter()
            .find(|function| function.abi == "C")
            .unwrap();
        let text = format!(
            r#"{{"schema":3,"id":"diagnostic-fixture","version":"1","artifact":"{}","functions":[{{"name":"{}","abi":"C","signature":"{}","effects":{{"no_cancel":true,"bounded":true,"no_retain":true,"no_free":true,"no_callback":true,"no_unwind":true,"no_suspend":true,"no_block":true,"no_allocate":true,"preserves_validity":true,"reads":[],"writes":[],"stores":[]}},"returns":[]}}]}}"#,
            Digest([1; 32]),
            function.name,
            function.signature
        );
        let path = self.0.join("library.cavosum");
        fs::write(&path, &text).unwrap();
        (path, cavo_compiler::external::Summaries::digest(&text))
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn missing_parentheses_name_the_construct_and_show_the_s1_spelling() {
    for (source, construct, spelling) in [
        (
            "i32 f(i32 x) { return match x { _ => 0 }; }",
            "match subject",
            "match (value)",
        ),
        (
            "i32 f(i32 x) { return match (x) { 0 if x == 1 => 1, _ => 0 }; }",
            "match guard",
            "if (condition) =>",
        ),
        (
            "i32 f(i32 x) requires x >= 0 { return x; }",
            "requires clause",
            "requires (predicate)",
        ),
        (
            "i32 f(i32 x) ensures result >= 0 { return x; }",
            "ensures clause",
            "ensures (predicate)",
        ),
        (
            "contract Positive(i32 x) { requires x > 0; }",
            "requires clause",
            "requires (predicate)",
        ),
        (
            "void f(bool p) { contract { assume p because \"external\"; } }",
            "assume predicate",
            "assume (predicate) because",
        ),
    ] {
        let fixture = Fixture::new(source);
        let result = fixture.command("check").output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1), "{error}");
        assert_eq!(error.matches("error[E-PARSE-PARENS]").count(), 1, "{error}");
        assert_eq!(error.matches("error[").count(), 1, "{error}");
        assert!(
            error.contains(construct) && error.contains("requires parentheses"),
            "{error}"
        );
        assert!(
            error.contains("= help:") && error.contains(spelling),
            "{error}"
        );
        assert!(
            error.contains("S1") && error.contains("wrap this expression"),
            "{error}"
        );
        assert!(!error.contains("expected a type"), "{error}");
    }
}

#[test]
fn missing_parentheses_keep_two_guard_errors_and_an_independent_error() {
    let source = "i32 f(i32 x) { return match (x) { 0 if x == 0 => 0, 1 if x == 1 => 1, _ => 2 }; } i32 after() { i32 value = ; return 0; }";
    let fixture = Fixture::new(source);
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(error.matches("error[E-PARSE-PARENS]").count(), 2, "{error}");
    assert_eq!(error.matches("error[E-PARSE-001]").count(), 1, "{error}");
    assert!(error.contains("expected an expression"), "{error}");
    assert!(!error.contains("expected a type"), "{error}");
}

fn contract_limit_source() -> String {
    // Cross the contract state-slot limit within the borrow analysis budget.
    const REFERENCES: usize = 280;
    let mut source = String::from(
        "import std::ptr;\ni32 main() {\n    return analysis_heavy();\n}\ni32 analysis_heavy() {\n    i32 value = 1;\n    auto address = ptr::as_ptr(&value);\n    i32 total = 0;\n    contract { total = ptr::read(address); }\n",
    );
    for index in 0..REFERENCES {
        writeln!(source, "    auto r{index} = &value;").unwrap();
    }
    for index in 0..REFERENCES {
        writeln!(source, "    total += *r{index};").unwrap();
    }
    source.push_str("    return total;\n}\n");
    source
}

#[test]
fn contract_limit_names_the_actual_function_in_cli_check_and_build() {
    let fixture = Fixture::new(&contract_limit_source());
    for mode in ["check", "build"] {
        let result = fixture.command(mode).output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1), "{mode}: {error}");
        assert_eq!(
            error.matches("error[E-CONTRACT-LIMIT]").count(),
            1,
            "{error}"
        );
        assert!(
            error.contains("contract state budget exceeded in `analysis_heavy`"),
            "{error}"
        );
        assert!(error.contains("user input.cavo:5:5"), "{error}");
        assert!(
            error.contains("locals x") && error.contains("2,000,000 state-slot limit"),
            "{error}"
        );
        assert!(!error.contains("user input.cavo:1:1"), "{error}");
        assert!(!error.contains("<std/"), "{error}");
        assert!(result.stdout.is_empty());
    }
}

#[test]
fn invalid_write_does_not_make_moving_the_failed_capture_another_conflict() {
    let source = r#"
        void bump(&mut i32[4] slots, usize i) { slots[i] = 1; }
        i32 main() {
            i32[4] slots = [0; 4];
            scope {
                for (usize i = 0; i < 4; i += 1) {
                    auto child = spawn bump(&mut slots, i);
                    match (move child) {
                        Result::Ok(t) => { auto joined = t.join(); },
                        Result::Err(e) => { slots[0] = 2; auto keep = move e; }
                    };
                }
            }
            return 77;
        }
    "#;
    for source in [
        source.to_owned(),
        source
            .replace("for (usize i = 0; i < 4; i += 1)", "if (true)")
            .replace("bump(&mut slots, i)", "bump(&mut slots, 0)"),
        source.replace(
            "slots[0] = 2; auto keep",
            "slots[0] = 2;\n                            auto keep",
        ),
    ] {
        assert_conflict_at_write(&source, "slots[0] = 2");
        assert_failed_capture_use_span(&source);
    }
}

fn assert_failed_capture_use_span(source: &str) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("capture.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    let diagnostic = compilation
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT")
        .unwrap();
    let label = diagnostic
        .labels
        .iter()
        .find(|label| label.message == "borrow may be used later here")
        .unwrap();
    assert_eq!(label.span.file, file);
    assert_eq!(
        label.span.start as usize,
        source.find("move e").unwrap() + "move ".len()
    );
    assert_eq!(compilation.sources.file(file).slice(label.span), "e");
}

fn assert_conflict_at_write(source: &str, write: &str) {
    let fixture = Fixture::new(source);
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        1,
        "{error}"
    );
    let offset = source.find(write).unwrap();
    let prefix = &source[..offset];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    assert!(
        error.contains(&format!("user input.cavo:{line}:{column}")),
        "{error}"
    );
    assert!(error.contains("borrow may be used later here"), "{error}");
    assert!(!error.contains("is dropped here"), "{error}");
}

const DROP_CAPTURE_SOURCE: &str = r#"
        struct Owner<'a> { &'a mut i32 target; }
        impl<'a> Drop for Owner<'a> {
            void drop(&mut self) { *self.target = 7; }
        }
        void child<'a>(Owner<'a> value) {}
        i32 main() {
            i32 n = 0;
            scope {
                auto r = spawn child(Owner { target: &mut n });
                match (move r) {
                    Result::Ok(t) => { auto joined = t.join(); },
                    Result::Err(PATTERN) => { n = 8; }
                }; // match ends here
            }
            return 0;
        }
    "#;

#[test]
fn capture_destructor_explains_the_end_of_the_match() {
    for pattern in ["_", "error"] {
        assert_cleanup_label(
            &DROP_CAPTURE_SOURCE.replace("PATTERN", pattern),
            "n = 8",
            "}; // match ends here",
            "capture is dropped here and may access this borrow",
        );
    }
}

#[test]
fn an_explicit_capture_use_is_preferred_to_its_eventual_destructor() {
    let source = DROP_CAPTURE_SOURCE
        .replace("PATTERN", "e")
        .replace("n = 8;", "n = 8; auto keep = move e;");
    assert_conflict_at_write(&source, "n = 8");
    assert_failed_capture_use_span(&source);
}

#[test]
fn an_ordinary_destructor_explains_its_scope_without_calling_the_value_a_capture() {
    let source = r#"
        struct Owner<'a> { &'a mut i32 target; }
        impl<'a> Drop for Owner<'a> {
            void drop(&mut self) { *self.target = 7; }
        }
        i32 main() {
            i32 n = 0;
            {
                auto owner = Owner { target: &mut n };
                n = 8;
            } // owner scope ends here
            return 0;
        }
    "#;
    assert_cleanup_label(
        source,
        "n = 8",
        "} // owner scope ends here",
        "value is dropped here and may access this borrow",
    );
}

fn assert_cleanup_label(source: &str, write: &str, end: &str, message: &str) {
    let fixture = Fixture::new(source);
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        1,
        "{error}"
    );
    assert!(error.contains(message), "{error}");
    assert!(!error.contains("borrow may be used later here"), "{error}");
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("cleanup.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    let diagnostic = compilation
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT")
        .unwrap();
    assert_eq!(
        diagnostic.primary.start as usize,
        source.find(write).unwrap()
    );
    let label = diagnostic
        .labels
        .iter()
        .find(|label| label.message == message)
        .unwrap();
    assert_eq!(label.span.file, file);
    assert_eq!(label.span.start as usize, source.find(end).unwrap());
    assert_eq!(compilation.sources.file(file).slice(label.span), "}");
}

#[test]
fn earlier_deferred_source_spans_are_not_labelled_as_later_source_uses() {
    let fixture = Fixture::new(
        "i32 main() {\n    i32 n = 0;\n    &mut i32 p = &mut n;\n    defer { *p = 7; }\n    n = 1;\n    return 0;\n}",
    );
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        1,
        "{error}"
    );
    assert!(error.contains("user input.cavo:5:5"), "{error}");
    assert!(!error.contains("borrow may be used later here"), "{error}");
}

#[test]
fn array_bounds_do_not_duplicate_the_taskless_holder_write_conflict() {
    let fixture = Fixture::new(
        "struct Holder<'a> { &'a mut i32[4] data; } i32 main() { i32[4] data = [0; 4]; Holder h = Holder { data: &mut data }; data[0] = 2; auto keep = move h; return 77; }",
    );
    let result = fixture.command("check").output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        1,
        "{error}"
    );
    assert!(error.contains("borrow may be used later here"), "{error}");
}

#[test]
fn independent_index_read_and_element_write_conflicts_are_not_suppressed() {
    let fixture = Fixture::new(
        "void child(&mut i32[4] data, &mut usize index) {} i32 main() { i32[4] data = [0; 4]; usize index = 0; scope { auto r = spawn child(&mut data, &mut index); match (move r) { Result::Ok(t) => { auto joined = t.join(); }, Result::Err(e) => { data[index] = 2; auto keep = move e; } }; } return 77; }",
    );
    let result = fixture.command("check").output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        2,
        "{error}"
    );
}

#[test]
fn repeated_borrow_site_explains_the_previous_iteration() {
    let fixture = Fixture::new(
        "void child(&mut i32 n) { *n = 1; } i32 main() { i32 n = 0; scope { for (usize i = 0; i < 3; i += 1) { auto r = spawn child(&mut n); } } return n; }",
    );
    let result = fixture.command("check").output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains("E-BORROW-CONFLICT"), "{error}");
    assert!(error.contains("previous loop iteration"), "{error}");
    assert!(error.contains("may still be active"), "{error}");
    assert!(error.contains("previous execution"), "{error}");
    assert!(
        !error.contains("related reference or borrow starts here"),
        "{error}"
    );
}

#[test]
fn distinct_borrow_sites_keep_the_related_source_location() {
    let fixture = Fixture::new(
        "i32 main() { i32 n = 0; &mut i32 a = &mut n; &mut i32 b = &mut n; *a = 1; *b = 2; return n; }",
    );
    let result = fixture.command("check").output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(
        error.contains("related reference or borrow starts here"),
        "{error}"
    );
    assert!(!error.contains("previous loop iteration"), "{error}");
}

#[test]
fn wrong_trust_digest_reports_requested_and_loaded_identities_before_native_tools() {
    let fixture =
        Fixture::new("extern \"C\" { @effects(*) i32 value(); } i32 main() { return value(); }");
    let (summary, digest) = fixture.summary();
    let wrong = Digest([0; 32]);
    assert_ne!(wrong, digest);
    for include_valid_pin in [false, true] {
        let mut command = fixture.command("run");
        command
            .arg("--runtime=none")
            .arg("--summary")
            .arg(&summary)
            .arg("--trust-summary")
            .arg(wrong.to_string());
        if include_valid_pin {
            command.arg("--trust-summary").arg(digest.to_string());
        }
        let result = command.output().unwrap();
        assert_eq!(result.status.code(), Some(1));
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(error.contains("E-SUMMARY-TRUST"), "{error}");
        assert_eq!(error.matches("error[").count(), 1, "{error}");
        assert!(
            error.contains(&wrong.to_string()) && error.contains(&digest.to_string()),
            "{error}"
        );
        assert!(
            error.contains("cavoite summary-id") && error.contains("--trust-summary"),
            "{error}"
        );
        assert!(
            !error.contains("E-CODEGEN-COVERAGE") && !error.contains("E-LLVM-TOOL"),
            "{error}"
        );
    }
}

#[test]
fn matching_trust_pins_and_untrusted_frontend_inspection_keep_their_behavior() {
    let fixture =
        Fixture::new("extern \"C\" { @effects(*) i32 value(); } i32 main() { return value(); }");
    let (summary, digest) = fixture.summary();
    for trust in [false, true] {
        let mut command = fixture.command("check");
        command.arg("--summary").arg(&summary);
        if trust {
            command.arg("--trust-summary").arg(digest.to_string());
        }
        let result = command.output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[test]
fn trust_pin_without_a_loaded_document_has_a_source_anchored_error() {
    let fixture = Fixture::new("i32 main() { return 0; }");
    let result = fixture
        .command("check")
        .arg("--trust-summary")
        .arg(Digest([0; 32]).to_string())
        .output()
        .unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(
        error.contains("E-SUMMARY-TRUST") && error.contains("no summary documents were loaded"),
        "{error}"
    );
    assert!(
        error.contains(&format!("--> {}:1:1", fixture.source().display())),
        "{error}"
    );
}

#[test]
fn const_pointer_offset_type_error_suggests_the_readonly_operation() {
    for call in [
        "ptr::offset(p, 1)",
        "ptr::offset::<i32>(p, 1)",
        "ptr::offset::<i32>(((p)), 1)",
        "ptr::offset::<i32>(give(p), 1)",
        "ptr::offset::<i32>(match (true) { true => p, false => p }, 1)",
    ] {
        let fixture = Fixture::new(&format!(
            "ptr<const i32> give(ptr<const i32> p) {{ return p; }} void invalid(ptr<const i32> p) {{ contract {{ auto q = {call}; }} }}"
        ));
        let result = fixture.command("check").output().unwrap();
        assert_eq!(result.status.code(), Some(1));
        let error = String::from_utf8(result.stderr).unwrap();
        let mismatches = error.matches("error[E-TYPE-MISMATCH]").count();
        assert!(mismatches > 0, "{call}\n{error}");
        assert_eq!(
            error.matches("= help: use `ptr::offset_const`").count(),
            mismatches,
            "{call}\n{error}"
        );
    }
}

#[test]
fn function_array_mismatch_has_distinct_expected_and_found_types() {
    let fixture = Fixture::new(
        "i32 add(i32 a, i32 b) { return a + b; } void invalid() { fn(i32, i32) -> i32[3] ops = [add, add, add]; }",
    );
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(error.contains("error[E-TYPE-MISMATCH]"), "{error}");
    assert!(
        error.contains("expected `fn(i32, i32) -> i32[3]`, found `(fn(i32, i32) -> i32)[3]`"),
        "{error}"
    );
    let found = error
        .split("found `")
        .nth(1)
        .unwrap()
        .split('`')
        .next()
        .unwrap();
    for declaration in [
        format!("void use() {{ {found} ops = [add, add, add]; }}"),
        format!("void use({found} ops) {{}}"),
        format!("type Ops = {found}; void use(Ops ops) {{}}"),
    ] {
        let fixture = Fixture::new(&format!(
            "i32 add(i32 a, i32 b) {{ return a + b; }} {declaration}"
        ));
        let result = fixture.command("check").output().unwrap();
        assert_eq!(
            result.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[test]
fn borrowed_temporaries_explain_expression_lifetime_and_the_later_use() {
    for (borrow, usage) in [
        ("&0", "*view"),
        ("&(0)", "*view"),
        ("&inc", "(*view)(41)"),
        ("&make()", "*view"),
        ("&[1, 2]", "view[0]"),
        ("&Point { n: 42 }", "view.n"),
    ] {
        let source = format!(
            "struct Point {{ i32 n; }} i32 inc(i32 n) {{ return n + 1; }} i32 make() {{ return 42; }} i32 main() {{\n    auto view = {borrow};\n    return {usage};\n}}"
        );
        let fixture = Fixture::new(&source);
        let result = fixture.command("check").output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(
            error.matches("error[E-BORROW-LIFETIME]").count(),
            1,
            "{borrow}: {error}"
        );
        assert_eq!(error.matches("error[").count(), 1, "{borrow}: {error}");
        assert!(
            error.contains("borrowed temporary does not live long enough"),
            "{error}"
        );
        assert!(
            error.contains("this borrow refers to a temporary value"),
            "{error}"
        );
        assert!(
            error.contains("temporary storage is released at the end of the enclosing expression"),
            "{error}"
        );
        assert!(
            error.contains("store the value in a local variable, then borrow that variable"),
            "{error}"
        );
        assert!(error.contains("borrow may be used later here"), "{error}");
        assert!(
            !error.contains("conflicting borrow") && !error.contains("overlaps a borrow"),
            "{error}"
        );
        assert!(error.contains("user input.cavo:2:17"), "{error}");
    }
}

#[test]
fn temporary_expiration_does_not_merge_distinct_owners_or_real_conflicts() {
    let fixture = Fixture::new(
        "i32 main() { i32 owner = 2; auto live = &mut owner; auto first = &0; auto second = &1; owner = 5; return *first + *second + *live; }",
    );
    let result = fixture.command("check").output().unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(
        error
            .matches("borrowed temporary does not live long enough")
            .count(),
        2,
        "{error}"
    );
    assert_eq!(
        error.matches("error[E-BORROW-CONFLICT]").count(),
        1,
        "{error}"
    );
    assert_eq!(error.matches("error[").count(), 3, "{error}");
}

#[test]
fn block_and_loop_owners_have_one_named_lifetime_diagnostic() {
    for scope in [
        "{\n    i32 local = 5;\n    r = &local;\n} // owner ends",
        "while (true) {\n    i32 local = 5;\n    r = &local;\n    break;\n} // owner ends",
        "for (i32 i = 0; i < 2; i += 1) {\n    i32 local = 5;\n    r = &local;\n} // owner ends",
        "for (i32 i = 0; i < 2; i += 1) {\n    i32 local = make_local();\n    r = &local;\n} // owner ends",
    ] {
        let source = format!(
            "i32 make_local() {{ return 5; }} i32 main() {{\ni32 keep = 7;\n&i32 r = &keep;\n{scope}\nreturn *r;\n}}"
        );
        let fixture = Fixture::new(&source);
        let result = fixture.command("check").output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(error.matches("error[").count(), 1, "{error}");
        assert!(
            error.contains("error[E-BORROW-LIFETIME]: `local` does not live long enough"),
            "{error}"
        );
        assert!(error.contains("`local` is released here"), "{error}");
        assert!(error.contains("borrow may be used later here"), "{error}");
        assert!(!error.contains("overlaps a borrow"), "{error}");
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add("local.cavo", source.clone())
            .unwrap();
        compilation.parse(file);
        assert!(compilation.check_mir().is_none());
        let diagnostic = compilation
            .diagnostics
            .iter()
            .find(|d| d.code == "E-BORROW-LIFETIME")
            .unwrap();
        let release = diagnostic
            .labels
            .iter()
            .find(|label| label.message == "`local` is released here")
            .unwrap();
        assert_eq!(
            release.span.start as usize,
            source.find("} // owner ends").unwrap()
        );
        assert_eq!(compilation.sources.file(file).slice(release.span), "}");
    }
}

#[test]
fn local_expiration_keeps_shadowed_owners_and_actual_writes_distinct() {
    for (source, lifetimes, conflicts) in [
        (
            "i32 main() { i32 keep = 7; &i32 a = &keep; &i32 b = &keep; { i32 local = 1; a = &local; } { i32 local = 2; b = &local; } return *a + *b; }",
            2,
            0,
        ),
        (
            "i32 main() { i32 keep = 7; &i32 r = &keep; { i32 local = 1; r = &local; local = 6; } return *r; }",
            1,
            1,
        ),
    ] {
        let fixture = Fixture::new(source);
        let result = fixture.command("check").output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(
            error
                .matches("error[E-BORROW-LIFETIME]: `local` does not live long enough")
                .count(),
            lifetimes,
            "{error}"
        );
        assert_eq!(
            error.matches("error[E-BORROW-CONFLICT]").count(),
            conflicts,
            "{error}"
        );
        assert_eq!(
            error.matches("error[").count(),
            lifetimes + conflicts,
            "{error}"
        );
    }
}

#[test]
fn unrelated_pointer_and_non_pointer_mismatches_do_not_get_offset_help() {
    for source in [
        "void write(ptr<i32> p) {} void invalid(ptr<const i32> p) { write(p); }",
        "void invalid() { contract { auto q = ptr::offset::<i32>(true, 1); } }",
        "ptr<i32> offset(ptr<i32> p, usize count) { return p; } void invalid(ptr<const i32> p) { offset(p, 1); }",
        "ptr<i32> other(ptr<i32> p) { return p; } void invalid(ptr<const i32> p) { contract { auto q = ptr::offset::<i32>(other(p), 1); } }",
    ] {
        let fixture = Fixture::new(source);
        let result = fixture.command("check").output().unwrap();
        assert_eq!(result.status.code(), Some(1));
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(error.contains("E-TYPE-MISMATCH"), "{error}");
        assert!(!error.contains("ptr::offset_const"), "{error}");
    }
}

#[test]
fn native_loaded_summary_without_trust_has_a_source_digest_and_review_help() {
    let fixture = Fixture::new(
        "extern \"C\" { @effects(*) i32 value(); } i32 main() { return value() + value(); }",
    );
    let (summary, digest) = fixture.summary();
    let output = fixture.0.join("previous program");
    fs::write(&output, b"previous artifact").unwrap();
    let result = fixture
        .command("run")
        .arg("--runtime=none")
        .arg("--summary")
        .arg(&summary)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains("E-SUMMARY-UNTRUSTED"), "{error}");
    assert_eq!(error.matches("error[").count(), 1, "{error}");
    assert!(
        error.contains(&fixture.source().display().to_string()),
        "{error}"
    );
    assert!(
        error.contains(&summary.display().to_string()) && error.contains(&digest.to_string()),
        "{error}"
    );
    assert!(
        error.contains("= help:") && error.contains("review") && error.contains("--trust-summary"),
        "{error}"
    );
    assert!(
        !error.contains("E-CODEGEN-COVERAGE") && !error.contains("E-LLVM-TOOL"),
        "{error}"
    );
    assert_eq!(fs::read(output).unwrap(), b"previous artifact");
}

#[test]
fn contextual_offset_typing_keeps_mutable_const_and_null_arguments_valid() {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("typed-pointers.cavo", "void valid(ptr<i32> p, ptr<const i32> c) { contract { auto a = ptr::offset::<i32>(((p)), 0); auto b = ptr::offset_const::<i32>(p, 0); auto d = ptr::offset_const::<i32>(c, 0); auto n = ptr::offset::<i32>(null, 0); auto m = ptr::offset::<i32>(match (true) { true => p, false => p }, 0); } }".into()).unwrap();
    compilation.parse(file);
    assert!(
        compilation.check_types().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn native_codegen_distinguishes_used_untrusted_summaries_from_other_gaps() {
    for (source, expected) in [
        (
            "extern \"C\" { @effects(*) i32 value(); } i32 main() { return value(); }",
            "E-SUMMARY-UNTRUSTED",
        ),
        (
            "extern \"C\" { @effects(*) i32 value(); @effects(*) i32 z_missing(); } i32 main() { return z_missing(); }",
            "E-CODEGEN-COVERAGE",
        ),
    ] {
        let fixture = Fixture::new(source);
        let (summary, _) = fixture.summary();
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(fixture.source(), source.into())
            .unwrap();
        compilation.parse(file);
        compilation
            .add_external_summary(&summary, fs::read_to_string(&summary).unwrap())
            .unwrap();
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let error = cavo_compiler::codegen::emit(
            &mut program,
            &compilation.symbols,
            "x86_64-unknown-linux-gnu",
        )
        .err()
        .expect("unapproved native call was emitted");
        assert_eq!(error.code, expected, "{error}");
    }
}

#[test]
fn missing_entry_points_to_the_user_compilation_unit_with_default_std() {
    for source in ["", "i32 library() { return 0; }"] {
        let fixture = Fixture::new(source);
        let result = fixture
            .command("run")
            .arg("--runtime=none")
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(error.contains("E-ENTRY"), "{error}");
        assert!(
            error.contains(&format!("--> {}:1:1", fixture.source().display())),
            "{error}"
        );
        assert!(!error.contains("<std/prelude.cavo>"), "{error}");
    }
}

#[test]
fn missing_entry_skips_imported_module_headers_and_summary_documents() {
    use cavo_compiler::modular::capsule::{self, Source};
    let fixture =
        Fixture::new("extern \"C\" { @effects(*) i32 value(); } i32 helper() { return 0; }");
    let (summary, _) = fixture.summary();
    let module = capsule::build_with_std(vec![Source {
        name: "library.cavo".into(),
        text: "module library; @effects() pub i32 answer() { return 42; }".into(),
    }])
    .unwrap();
    let path = fixture.0.join("library.cavomod");
    fs::write(&path, module.encode()).unwrap();
    let result = fixture
        .command("run")
        .arg("--runtime=none")
        .arg("--module")
        .arg(&path)
        .arg("--summary")
        .arg(&summary)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(error.contains("E-ENTRY"), "{error}");
    assert!(
        error.contains(&format!("--> {}:1:1", fixture.source().display())),
        "{error}"
    );
    assert!(
        !error.contains("--> <std/") && !error.contains("--> library.cavo"),
        "{error}"
    );
}
