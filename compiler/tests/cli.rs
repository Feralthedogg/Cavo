use std::{
    path::{Path, PathBuf},
    process::Command,
};

// These fixtures define their own language items and test isolated frontend stages.
fn isolated_compiler() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
    command.arg("--no-std");
    command
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_owned()
}
fn sample(name: &str) -> PathBuf {
    root().join("examples/frontend").join(name)
}

#[test]
fn all_four_frontend_stages_integrate_without_a_native_toolchain() {
    let run = |emit| {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .arg(emit)
            .arg(sample("features.cavo"))
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let first = run("--emit=mono");
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let second = run("--emit=mono");
    assert!(second.status.success());
    assert_eq!(first.stdout, second.stdout);
    let dump = String::from_utf8(first.stdout).unwrap();
    for expected in [
        "monomorphized HIR/MIR / no native code generated",
        "instance i",
        "layout ",
        "align=16",
        "user Drop ",
        "dyn_call ",
        "MIR borrow analysis",
        "MIR effects",
        "cancel bb",
    ] {
        assert!(dump.contains(expected), "missing {expected}:\n{dump}");
    }
    let report = run("--emit=local");
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    assert!(
        String::from_utf8(report.stdout)
            .unwrap()
            .contains("MIR borrow analysis")
    );
}

#[test]
fn monomorphized_emission_requires_semantic_checking() {
    let wrong_mode = isolated_compiler()
        .args(["parse", "--emit=mono"])
        .arg(sample("features.cavo"))
        .output()
        .unwrap();
    assert_eq!(wrong_mode.status.code(), Some(2));
    assert!(
        String::from_utf8(wrong_mode.stderr)
            .unwrap()
            .contains("monomorphized emission requires check mode")
    );
}

#[test]
fn mir_dump_is_deterministic_and_needs_no_backend() {
    let run = || {
        isolated_compiler()
            .arg("--emit=mir")
            .arg(sample("mir.cavo"))
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let first = run();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let second = run();
    assert!(second.status.success());
    assert_eq!(first.stdout, second.stdout);
    let dump = String::from_utf8(first.stdout).unwrap();
    for expected in [
        "cavoite MIR / stage=cleanup-foundation",
        "not an ownership certificate",
        "fn frontend::mir::count",
        "switch ",
        " = call ",
        " -> normal bb",
        ", panic bb",
        ", cancel bb",
        "drop_if_initialized ",
        "explicit drop flags and glue",
        "MIR borrow analysis / local domain",
        "MIR effects / before runtime",
        "storage_dead ",
        "@file0:",
    ] {
        assert!(dump.contains(expected), "missing {expected:?}:\n{dump}");
    }
    assert!(!dump.contains("type-checked"));
    let wrong_mode = isolated_compiler()
        .args(["parse", "--emit=mir"])
        .arg(sample("mir.cavo"))
        .output()
        .unwrap();
    assert_eq!(wrong_mode.status.code(), Some(2));
    assert!(
        String::from_utf8(wrong_mode.stderr)
            .unwrap()
            .contains("MIR emission requires check mode")
    );
}

#[test]
fn external_summary_identity_interface_and_assumptions_work_without_external_programs() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/external.cavo");
    let summary = source.with_extension("cavosum");
    let identity = isolated_compiler()
        .arg("summary-id")
        .arg(&summary)
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        identity.status.success(),
        "{}",
        String::from_utf8_lossy(&identity.stderr)
    );
    let digest = String::from_utf8(identity.stdout).unwrap();
    assert_eq!(
        digest.trim(),
        cavo_compiler::external::Summaries::digest(&std::fs::read_to_string(&summary).unwrap())
            .to_string()
    );
    let interface = isolated_compiler()
        .arg("--emit=interface")
        .arg(&source)
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        interface.status.success(),
        "{}",
        String::from_utf8_lossy(&interface.stderr)
    );
    let interface = String::from_utf8(interface.stdout).unwrap();
    assert!(interface.contains("frontend::external::external_identity"));
    assert!(interface.contains("\"schema\": 2"));
    assert!(interface.contains(&format!(
        "\"syntax_revision\": \"{}\"",
        cavo_compiler::syntax::REVISION
    )));
    assert!(!interface.contains("type-checked"));
    let checked = isolated_compiler()
        .arg("--summary")
        .arg(&summary)
        .arg("--trust-summary")
        .arg(digest.trim())
        .arg("--emit=local")
        .arg(&source)
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(report.contains("summaries:"));
    assert!(report.contains("Assumed"));
    assert!(report.contains("AssumptionId"));
    assert!(report.contains("verdict: Undetermined"));
}

#[test]
fn cli_requires_explicit_summary_trust_and_reports_english_source_links() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/external.cavo");
    let summary = source.with_extension("cavosum");
    let output = isolated_compiler()
        .arg("--summary")
        .arg(&summary)
        .arg("--emit=local")
        .arg(&source)
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let diagnostic = String::from_utf8(output.stderr).unwrap();
    assert!(diagnostic.contains("error[E-SUMMARY-UNTRUSTED]"));
    assert!(diagnostic.contains("summary was loaded without granting trust"));
    assert!(diagnostic.contains("::: "));
    assert!(diagnostic.contains("external.cavosum:1:1"));
    for arguments in [
        vec!["--trust-summary", "sha256:bad"],
        vec!["--summary"],
        vec!["parse", "--emit=interface", "file.cavo"],
    ] {
        assert_eq!(
            isolated_compiler()
                .args(arguments)
                .output()
                .unwrap()
                .status
                .code(),
            Some(2)
        );
    }
    let example = isolated_compiler()
        .arg(sample("higher.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        example.status.success(),
        "{}",
        String::from_utf8_lossy(&example.stderr)
    );
}

#[test]
fn check_runs_offline_without_llvm_or_runtime_and_accepts_multiple_modules() {
    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("check")
        .arg(sample("main.cavo"))
        .arg(sample("math.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("type-checked 2 file(s)"));
    assert!(text.contains("native code and runtime verification is pending"));
}

#[test]
fn memory_transformers_and_schema_two_stores_are_visible_in_the_cli() {
    let example = isolated_compiler()
        .arg("--emit=local")
        .arg(sample("memory.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        example.status.success(),
        "{}",
        String::from_utf8_lossy(&example.stderr)
    );
    let dump = String::from_utf8(example.stdout).unwrap();
    assert!(dump.contains("MemorySummary"));
    assert!(dump.contains("MemoryWrite"));
    assert!(dump.contains("normal_return: true"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/memory.cavo");
    let summary = source.with_extension("cavosum");
    let digest =
        cavo_compiler::external::Summaries::digest(&std::fs::read_to_string(&summary).unwrap());
    let checked = isolated_compiler()
        .arg("--emit=local")
        .arg("--summary")
        .arg(&summary)
        .arg("--trust-summary")
        .arg(digest.to_string())
        .arg(&source)
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let dump = String::from_utf8(checked.stdout).unwrap();
    assert!(dump.contains("schema: 2"));
    assert!(dump.contains("ReferenceStore"));
    assert!(dump.contains("Assumed"));
}

#[test]
fn cavoite_emits_resolved_hir_and_unproven_stage() {
    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("--emit=hir")
        .arg(sample("math.cavo"))
        .arg(sample("main.cavo"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("stage: Types"));
    assert!(text.contains("CoerceArrayToSlice"));
    assert!(text.contains("identity"));
    assert!(text.contains("TypeAlias"));
}

#[test]
fn parser_accepts_runtime_syntax_and_semantics_require_real_library_providers() {
    let output = isolated_compiler()
        .arg("parse")
        .arg(sample("syntax.cavo"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        String::from_utf8(output.stdout)
            .unwrap()
            .contains("Contract")
    );

    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("check")
        .arg(sample("syntax.cavo"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let output = isolated_compiler()
        .arg("check")
        .arg(sample("syntax.cavo"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(errors.contains("E-NAME-UNKNOWN"), "{errors}");
    assert!(errors.contains("E-TASK-LIBRARY"), "{errors}");
}

#[test]
fn semantic_failures_have_exit_code_one_and_source_location() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/wrong-type.cavo");
    let output = isolated_compiler().arg("check").arg(path).output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains("E-TYPE-MISMATCH"));
    assert!(error.contains("wrong-type.cavo:2:12"), "{error}");
    assert!(error.contains("error[E-TYPE-MISMATCH]: mismatched types\n"));
    assert!(error.contains("^^^^ expected `i32`, found `bool`"));
    assert!(error.ends_with("error: aborting due to 1 previous error\n"));
    assert!(!error.contains('\u{1b}'));
}

#[test]
fn cli_handles_spaces_io_failures_and_unsupported_backend_options() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/with spaces.cavo");
    assert!(
        isolated_compiler()
            .arg(path)
            .output()
            .unwrap()
            .status
            .success()
    );
    assert_eq!(
        isolated_compiler()
            .arg("--emit=llvm-ir")
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        isolated_compiler()
            .arg("missing-input.cavo")
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn token_dump_keeps_raw_source_and_original_spans() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/with spaces.cavo");
    let output = isolated_compiler().arg("lex").arg(path).output().unwrap();
    assert!(output.status.success());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains(":0..3 Ident("));
    assert!(text.contains("\"i32\""));
}

#[test]
fn executable_identity_help_version_and_errors_use_cavoite() {
    let help = isolated_compiler().arg("--help").output().unwrap();
    assert!(help.status.success());
    let help = String::from_utf8(help.stdout).unwrap();
    assert!(help.contains("Usage: cavoite "));
    assert!(help.contains("--link-object FILE"));
    assert!(help.contains("trusted artifact hash"));
    assert!(!help.contains("Usage: cavo ") && !help.contains("cavoc "));

    let version = isolated_compiler().arg("--version").output().unwrap();
    assert!(version.status.success());
    assert!(
        String::from_utf8(version.stdout)
            .unwrap()
            .starts_with("cavoite ")
    );

    let failure = isolated_compiler().arg("--unknown").output().unwrap();
    assert_eq!(failure.status.code(), Some(2));
    assert!(
        String::from_utf8(failure.stderr)
            .unwrap()
            .starts_with("cavoite: ")
    );
}

#[test]
fn local_dump_exposes_cfg_and_incomplete_coverage_without_a_backend() {
    let output = isolated_compiler()
        .arg("--emit=local")
        .arg(sample("local.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("verdict: Undetermined"));
    assert!(text.contains("not_analyzed:"));
    assert!(text.contains("LocalCheck"));
    assert!(text.contains("BorrowExclusive"));
    assert_eq!(
        isolated_compiler()
            .arg("parse")
            .arg("--emit=local")
            .arg(sample("local.cavo"))
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn failed_local_checks_still_emit_the_rejected_source_backed_report() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/moved-reference.cavo");
    let output = isolated_compiler()
        .arg("--emit=local")
        .arg(path)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("verdict: Rejected"));
    assert!(text.contains("NotEstablished"));
    assert!(text.contains("EventId"));
    assert!(
        String::from_utf8(output.stderr)
            .unwrap()
            .contains("E-MOVE-USE")
    );
}

#[test]
fn source_diagnostics_use_stderr_and_exit_one_without_internal_mir_ids() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for (file, code, cause) in [
        ("diagnostic-move.cavo", "E-MOVE-USE", "ownership moved here"),
        (
            "diagnostic-contract.cavo",
            "E-CONTRACT-003",
            "for `read_word`",
        ),
        (
            "diagnostic-lifetime.cavo",
            "E-BORROW-LIFETIME",
            "this borrow may outlive `value`",
        ),
    ] {
        let output = isolated_compiler()
            .arg(fixtures.join(file))
            .env("PATH", "")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{file}");
        assert!(output.stdout.is_empty(), "{file}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(stderr.contains(&format!("error[{code}]:")), "{stderr}");
        assert!(stderr.contains(cause), "{stderr}");
        assert!(stderr.contains("= help:"), "{stderr}");
        assert!(
            stderr.contains("aborting due to 1 previous error"),
            "{stderr}"
        );
        assert!(!stderr.contains("function #"), "{stderr}");
        assert!(!stderr.contains("E-INIT-READ"), "{stderr}");
    }
}

#[test]
fn field_loans_expose_place_paths_and_english_conflict_labels() {
    let success = isolated_compiler()
        .arg("--emit=local")
        .arg(sample("fields.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        success.status.success(),
        "{}",
        String::from_utf8_lossy(&success.stderr)
    );
    let dump = String::from_utf8(success.stdout).unwrap();
    assert!(dump.contains("places:"));
    assert!(dump.contains("FieldProjection"));
    assert!(dump.contains("verdict: Undetermined"));

    let failure = isolated_compiler()
        .arg("--emit=local")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/field-borrow.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(failure.status.code(), Some(1));
    let error = String::from_utf8(failure.stderr).unwrap();
    assert!(error.contains("error[E-BORROW-CONFLICT]"), "{error}");
    assert!(error.contains("field-borrow.cavo:8:5"), "{error}");
    assert!(error.contains("conflicting borrow starts here"), "{error}");
    assert!(
        error.contains("this place overlaps a borrow that is still active"),
        "{error}"
    );
    assert!(
        String::from_utf8(failure.stdout)
            .unwrap()
            .contains("verdict: Rejected")
    );
}

#[test]
fn partial_moves_and_nll_run_without_a_backend_and_reject_future_borrow_uses() {
    let good = isolated_compiler()
        .arg("--emit=local")
        .arg(sample("ownership.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    let dump = String::from_utf8(good.stdout).unwrap();
    assert!(dump.contains("NllReport"));
    assert!(dump.contains("block_entry:"));
    assert!(dump.contains("verdict: Undetermined"));

    let bad = isolated_compiler()
        .arg("check")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/nll-borrow.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1));
    let error = String::from_utf8(bad.stderr).unwrap();
    assert!(error.contains("error[E-BORROW-CONFLICT]"), "{error}");
    assert!(error.contains("nll-borrow.cavo:4:5"), "{error}");
    assert!(
        error.contains("related reference or borrow starts here"),
        "{error}"
    );
    assert!(error.contains("borrow may be used later here"), "{error}");
}

#[test]
fn function_regions_and_reborrows_have_source_backed_reports_and_english_errors() {
    let good = isolated_compiler()
        .arg("--emit=local")
        .arg(sample("regions.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    let dump = String::from_utf8(good.stdout).unwrap();
    assert!(dump.contains("RegionContract"));
    assert!(dump.contains("body_checked: true"));
    assert!(dump.contains("Reborrow"));
    assert!(dump.contains("verdict: Undetermined"));
    let bad = isolated_compiler()
        .arg("--emit=local")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/region-return.cavo"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1));
    let error = String::from_utf8(bad.stderr).unwrap();
    assert!(error.contains("error[E-REGION-RETURN]"), "{error}");
    assert!(error.contains("region-return.cavo:2:5"), "{error}");
    assert!(
        error.contains("return region is declared by this signature"),
        "{error}"
    );
    assert!(
        String::from_utf8(bad.stdout)
            .unwrap()
            .contains("body_checked: false")
    );
}

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(label: &str) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "cavo-project-test-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn cavoite(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command.current_dir(&self.0);
        command
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn assert_ok(output: &std::process::Output) {
    assert!(
        output.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn new_binary_package_checks_formats_and_runs_cleanly() {
    let dir = ScratchDir::new("new-bin");
    let created = dir.cavoite().args(["new", "my-app"]).output().unwrap();
    assert_ok(&created);
    assert!(String::from_utf8_lossy(&created.stdout).contains("created binary package `my_app`"));
    let manifest = dir.0.join("my-app/Cavo.toml");
    let main = dir.0.join("my-app/src/main.cavo");
    assert!(
        std::fs::read_to_string(&manifest)
            .unwrap()
            .contains("name = \"my_app\"")
    );

    let checked = dir
        .cavoite()
        .args(["check", "--manifest-path"])
        .arg(&manifest)
        .output()
        .unwrap();
    assert_ok(&checked);
    assert!(
        checked.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let formatted = dir
        .cavoite()
        .args(["fmt", "--check"])
        .arg(&main)
        .output()
        .unwrap();
    assert_ok(&formatted);
    if std::env::var_os("CAVO_LLVM_BIN").is_some() {
        let ran = dir
            .cavoite()
            .args(["run", "--runtime=none", "--manifest-path"])
            .arg(&manifest)
            .output()
            .unwrap();
        assert_ok(&ran);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello, my_app\n");
    }
}

#[test]
fn new_library_package_supports_custom_name_checks_and_tests() {
    let dir = ScratchDir::new("new-lib");
    let created = dir
        .cavoite()
        .args(["new", "--lib", "--name=math_kit", "kit-dir"])
        .output()
        .unwrap();
    assert_ok(&created);
    let manifest = dir.0.join("kit-dir/Cavo.toml");
    let lib = dir.0.join("kit-dir/src/lib.cavo");
    let test = dir.0.join("kit-dir/tests/basic.cavo");
    assert!(lib.is_file() && test.is_file());

    let checked = dir
        .cavoite()
        .args(["check", "--manifest-path"])
        .arg(&manifest)
        .output()
        .unwrap();
    assert_ok(&checked);
    assert!(
        checked.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_ok(
        &dir.cavoite()
            .args(["fmt", "--check"])
            .arg(&lib)
            .arg(&test)
            .output()
            .unwrap(),
    );
    assert_ok(
        &dir.cavoite()
            .args(["lock", "--manifest-path"])
            .arg(&manifest)
            .arg("--offline")
            .output()
            .unwrap(),
    );
    if std::env::var_os("CAVO_LLVM_BIN").is_some() {
        let tested = dir
            .cavoite()
            .args(["test", "--runtime=none", "--manifest-path"])
            .arg(&manifest)
            .output()
            .unwrap();
        assert_ok(&tested);
        assert!(String::from_utf8_lossy(&tested.stdout).contains("test tests/basic.cavo\n  ok"));
    }
}

#[test]
fn init_uses_current_directory_preserves_existing_files_and_supports_lib() {
    let dir = ScratchDir::new("init");
    let existing = dir.0.join("sample-app");
    std::fs::create_dir(&existing).unwrap();
    std::fs::write(existing.join("README.md"), "keep\n").unwrap();

    let mut init_here = Command::new(env!("CARGO_BIN_EXE_cavoite"));
    init_here.current_dir(&existing).arg("init");
    let out = init_here.output().unwrap();
    assert_ok(&out);
    assert_eq!(
        std::fs::read_to_string(existing.join("README.md")).unwrap(),
        "keep\n"
    );
    assert!(
        std::fs::read_to_string(existing.join("Cavo.toml"))
            .unwrap()
            .contains("name = \"sample_app\"")
    );
    assert_ok(
        &dir.cavoite()
            .args(["check", "--manifest-path"])
            .arg(existing.join("Cavo.toml"))
            .output()
            .unwrap(),
    );

    let fresh = dir
        .cavoite()
        .args(["init", "--lib", "fresh-lib"])
        .output()
        .unwrap();
    assert_ok(&fresh);
    assert!(dir.0.join("fresh-lib/src/lib.cavo").is_file());
    assert!(dir.0.join("fresh-lib/tests/basic.cavo").is_file());
}

#[test]
fn new_and_init_reject_conflicts_without_leaving_partial_files() {
    let dir = ScratchDir::new("conflicts");
    let existing = dir.0.join("taken");
    std::fs::create_dir(&existing).unwrap();
    std::fs::write(existing.join("note.txt"), "safe").unwrap();
    let new_dup = dir.cavoite().args(["new", "taken"]).output().unwrap();
    assert_eq!(new_dup.status.code(), Some(2));
    assert!(!existing.join("Cavo.toml").exists());

    let partial = dir.0.join("partial");
    std::fs::create_dir_all(partial.join("src")).unwrap();
    std::fs::write(partial.join("src/main.cavo"), "keep").unwrap();
    let init_dup = dir.cavoite().args(["init", "partial"]).output().unwrap();
    assert_eq!(init_dup.status.code(), Some(2));
    assert!(!partial.join("Cavo.toml").exists());
    assert_eq!(
        std::fs::read_to_string(partial.join("src/main.cavo")).unwrap(),
        "keep"
    );

    let regular = dir.0.join("plain-file");
    std::fs::write(&regular, "data").unwrap();
    let init_file = dir.cavoite().args(["init", "plain-file"]).output().unwrap();
    assert_eq!(init_file.status.code(), Some(2));
}

#[test]
fn new_and_init_validate_names_flags_and_help() {
    let dir = ScratchDir::new("validation");
    for args in [
        &["new"][..],
        &["new", "--bin", "--lib", "app"][..],
        &["new", "--name", "a", "--name", "b", "app"][..],
        &["new", "--name", "bad-name", "app"][..],
        &["new", "--unknown", "app"][..],
        &["new", "123app"][..],
        &["new", "match"][..],
        &["new", "std"][..],
        &["new", "Self"][..],
        &["new", "_"][..],
        &["init", "one", "two"][..],
    ] {
        let out = dir.cavoite().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
    }
    for (args, expected) in [
        (&["--help"][..], "cavoite new "),
        (&["--help"][..], "cavoite explain "),
        (&["new", "--help"][..], "Usage: cavoite new "),
        (&["init", "-h"][..], "Usage: cavoite init "),
    ] {
        let out = dir.cavoite().args(args).output().unwrap();
        assert_ok(&out);
        assert!(String::from_utf8_lossy(&out.stdout).contains(expected));
    }
}

#[test]
fn package_commands_discover_manifest_accept_dirs_and_forward_run_args() {
    let dir = ScratchDir::new("manifest-ux");
    assert_ok(&dir.cavoite().args(["new", "echo-args"]).output().unwrap());
    let app = dir.0.join("echo-args");
    let src = app.join("src/main.cavo");
    std::fs::write(
        &src,
        "module echo_args;\nimport std::env;\nimport std::io;\n\ni32 main() {\n    _ = io::println(f\"argc={env::args_len()}\");\n    return 0;\n}\n",
    )
    .unwrap();
    let run_in = |cwd: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .current_dir(cwd)
            .args(args)
            .output()
            .unwrap()
    };
    assert_ok(&run_in(&app, &["check"]));
    assert_ok(&run_in(&app, &["check", "."]));
    assert_ok(&run_in(&app.join("src"), &["check"]));
    assert_ok(&run_in(&dir.0, &["check", "echo-args"]));
    assert_ok(&run_in(&dir.0, &["check", "echo-args/Cavo.toml"]));
    assert_ok(&run_in(&dir.0, &["check", "--manifest-path=echo-args"]));
    assert_ok(&run_in(&app, &["lock", "--offline"]));

    let empty = dir.0.join("empty");
    std::fs::create_dir(&empty).unwrap();
    let missing = run_in(&dir.0, &["check", "empty"]);
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("does not contain Cavo.toml"));

    if std::env::var_os("CAVO_LLVM_BIN").is_some() {
        let ran = run_in(&app, &["run", "--runtime=none", "--", "alpha", "--beta"]);
        assert_ok(&ran);
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "argc=3\n");
        let dot = run_in(&app, &["run", ".", "--runtime", "none"]);
        assert_ok(&dot);
        assert_eq!(String::from_utf8_lossy(&dot.stdout), "argc=1\n");
        assert_ok(&run_in(&app.join("src"), &["clean"]));
    }
}

#[test]
fn test_command_auto_discovers_manifest_and_filters_by_substring() {
    if std::env::var_os("CAVO_LLVM_BIN").is_none() {
        return;
    }
    let dir = ScratchDir::new("test-filter");
    assert_ok(
        &dir.cavoite()
            .args(["new", "--lib", "calc"])
            .output()
            .unwrap(),
    );
    let pkg = dir.0.join("calc");
    std::fs::write(
        pkg.join("tests/extra.cavo"),
        "import calc;\n\ni32 main() {\n    return calc::add(1, 2) - 3;\n}\n",
    )
    .unwrap();
    let run_in = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .current_dir(&pkg)
            .args(args)
            .output()
            .unwrap()
    };
    let only_basic = run_in(&["test", "--runtime=none", "basic"]);
    assert_ok(&only_basic);
    let text = String::from_utf8_lossy(&only_basic.stdout);
    assert!(
        text.contains("tests/basic.cavo") && !text.contains("tests/extra.cavo"),
        "{text}"
    );
    assert!(
        text.contains("1 passed, 0 failed (1 filtered out)"),
        "{text}"
    );

    let via_flag = run_in(&["test", "--runtime=none", ".", "--filter=extra"]);
    assert_ok(&via_flag);
    assert!(String::from_utf8_lossy(&via_flag.stdout).contains("tests/extra.cavo"));

    let none = run_in(&["test", "--runtime=none", "nomatch"]);
    assert_ok(&none);
    assert!(String::from_utf8_lossy(&none.stdout).contains("0 passed, 0 failed (2 filtered out)"));
}

#[test]
fn fmt_accepts_directories_default_package_and_skips_target() {
    let dir = ScratchDir::new("fmt-dir");
    assert_ok(&dir.cavoite().args(["new", "fmt-app"]).output().unwrap());
    let pkg = dir.0.join("fmt-app");
    std::fs::write(pkg.join("src/main.cavo"), "i32 main() {\nreturn 0;\n}\n").unwrap();
    std::fs::create_dir_all(pkg.join("tests")).unwrap();
    std::fs::write(pkg.join("tests/t.cavo"), "i32 main() {\nreturn 0;\n}\n").unwrap();
    std::fs::create_dir_all(pkg.join("target")).unwrap();
    let ignored = "i32 main() {\nreturn 1;\n}\n";
    std::fs::write(pkg.join("target/ignored.cavo"), ignored).unwrap();

    let run_in = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .current_dir(&pkg)
            .args(args)
            .output()
            .unwrap()
    };
    assert_eq!(run_in(&["fmt", "--check"]).status.code(), Some(1));
    assert_ok(&run_in(&["fmt", "--write", "."]));
    assert_ok(&run_in(&["fmt", "--check"]));
    assert_eq!(
        std::fs::read_to_string(pkg.join("target/ignored.cavo")).unwrap(),
        ignored
    );
}

#[test]
fn subcommand_help_flag_symmetry_and_single_command_token() {
    let dir = ScratchDir::new("flags");
    for (cmd, expected) in [
        ("run", "Usage: cavoite run "),
        ("build", "Usage: cavoite build "),
        ("test", "Usage: cavoite test "),
        ("explain", "Usage: cavoite explain "),
    ] {
        let out = dir.cavoite().args([cmd, "--help"]).output().unwrap();
        assert_ok(&out);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            text.contains(expected) && !text.contains("contract-diff"),
            "{text}"
        );
    }
    let spaced_emit = isolated_compiler()
        .args(["--emit", "tokens"])
        .arg(sample("math.cavo"))
        .output()
        .unwrap();
    assert_ok(&spaced_emit);
    assert_eq!(
        dir.cavoite()
            .args(["check", "--locked=true"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    assert_eq!(
        dir.cavoite()
            .args(["build", "--filter", "x", "a.cavo"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    let explain = dir.cavoite().args(["explain", "check"]).output().unwrap();
    assert!(!String::from_utf8_lossy(&explain.stderr).contains("Usage: cavoite "));
}
