use cavo_compiler::{Compilation, contracts::AuditKind, driver, modular::capsule};
use std::{
    ffi::OsString,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

const CORE: &str = "@lang(readable) contract Readable<T>(ptr<const T> p, usize n) {}";
const ASSUME: &str = "void unused(ptr<const i32> p) { contract { assume (Readable::<i32>(p, 1)) because \"device lease\"; } }";

fn parse(source: &str, deny: bool) -> Compilation {
    let mut compilation = Compilation::default();
    compilation.deny_local_assume = deny;
    let file = compilation
        .sources
        .add("audit.cavo", format!("{CORE}\n{source}"))
        .unwrap();
    compilation.parse(file);
    compilation
}
fn json(compilation: &Compilation) -> String {
    compilation.contract_audit.json(
        compilation.mir_analysis.as_ref().map(|a| &a.contracts),
        &compilation.sources,
        &compilation.contract_context,
    )
}

#[test]
fn unused_assumptions_are_reported_and_policy_rejects_the_actual_site() {
    let mut compilation = parse(ASSUME, false);
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    assert_eq!(compilation.contract_audit.entries.len(), 1);
    assert_eq!(
        compilation.contract_audit.entries[0].kind,
        AuditKind::Assume
    );
    assert!(json(&compilation).contains("device lease"));
    let mut denied = parse(ASSUME, true);
    assert!(denied.check_mir().is_none());
    assert_eq!(denied.diagnostics[0].code, "E-CONTRACT-LOCAL-ASSUME");
    assert!(
        denied
            .sources
            .file(denied.diagnostics[0].primary.file)
            .slice(denied.diagnostics[0].primary)
            .contains("assume")
    );
    assert!(json(&denied).contains("\"analysis\":\"unavailable\""));
}

#[test]
fn manual_send_inventory_contains_type_reason_even_without_a_task() {
    let source = "@lang(send) trait Send {} struct Owner { ptr<i32> p; } contract impl Send for Owner because \"allocation follows its owner\";";
    let mut compilation = parse(source, false);
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    let entry = &compilation.contract_audit.entries[0];
    assert_eq!(entry.kind, AuditKind::ContractImpl);
    assert_eq!(entry.target.as_deref(), Some("Owner"));
    assert!(entry.reason.contains("allocation follows"));
    let mut denied = parse(source, true);
    assert!(denied.check_types().is_none());
    assert!(
        denied
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CONTRACT-LOCAL-ASSUME")
    );
}

#[test]
fn dependency_premises_stay_visible_without_becoming_local_assumptions() {
    let module = capsule::build(vec![capsule::Source { name: "owner.cavo".into(), text: "module device; @lang(send) trait Send {} pub struct Owner { pub ptr<i32> p; } contract impl Send for Owner because \"allocation follows its owner\"; @effects() pub Owner identity(Owner value) { return move value; }".into() }]).unwrap();
    let mut compilation = Compilation::default();
    module.load_into(&mut compilation).unwrap();
    compilation.deny_local_assume = true;
    let file = compilation
        .sources
        .add("main.cavo", "i32 main() { return 0; }".into())
        .unwrap();
    compilation.parse(file);
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        compilation
            .contract_audit
            .entries
            .iter()
            .any(|entry| entry.kind == AuditKind::ImportedPremise && !entry.local)
    );
    assert!(json(&compilation).contains("allocation follows its owner"));
}

#[test]
fn report_rebuild_is_deterministic_and_comparison_keys_are_not_verification_keys() {
    let mut first = parse(ASSUME, false);
    assert!(first.check_mir().is_some());
    let mut second = parse(ASSUME, false);
    assert!(second.check_mir().is_some());
    assert_eq!(json(&first), json(&second));
    let key = first.contract_audit.entries[0].key;
    second.contract_context.target = "x86_64-unknown-linux-gnu".into();
    second.contract_context.profile = "release".into();
    assert_ne!(json(&first), json(&second));
    assert_eq!(key, second.contract_audit.entries[0].key);
    let mut whitespace = parse(&format!("// trivia\n  {ASSUME}"), false);
    assert!(whitespace.check_mir().is_some());
    assert_eq!(key, whitespace.contract_audit.entries[0].key);
}

#[test]
fn explicitly_trusted_external_summary_is_visible_under_local_deny_policy() {
    let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let mut compilation = Compilation::default();
    compilation.deny_local_assume = true;
    let source = fixtures.join("external.cavo");
    let file = compilation
        .sources
        .add(&source, fs::read_to_string(&source).unwrap())
        .unwrap();
    compilation.parse(file);
    let summary = fixtures.join("external.cavosum");
    let digest = compilation
        .add_external_summary(&summary, fs::read_to_string(&summary).unwrap())
        .unwrap();
    compilation.trust_summary(digest);
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    let entry = compilation
        .contract_audit
        .entries
        .iter()
        .find(|entry| entry.kind == AuditKind::ExternalSummary)
        .unwrap();
    assert!(
        !entry.local
            && entry
                .dependencies
                .contains(&cavo_compiler::contracts::Trust::External(digest))
    );
    assert!(json(&compilation).contains(&digest.to_string()));
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target");
        let path = root.join(format!(
            "contract-audit-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn source(&self, text: &str) -> PathBuf {
        let path = self.0.join("app.cavo");
        fs::write(&path, text).unwrap();
        path
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn monomorphized_output_keeps_the_requested_audit_and_dump() {
    let scratch = Scratch::new();
    let text = format!("{CORE}\n{ASSUME}\ni32 main() {{ return 0; }}");
    let source = scratch.source(&text);
    let report = scratch.0.join("mono.json");
    let mut detached = Compilation::default();
    let file = detached.sources.add(&source, text).unwrap();
    detached.parse(file);
    let expected = detached.check_monomorphized().unwrap();
    let args = [
        "--no-std".into(),
        "--emit=mono".into(),
        "--contract-report".into(),
        report.as_os_str().into(),
        source.as_os_str().into(),
    ];
    let mut output = Vec::new();
    let mut error = Vec::new();
    assert_eq!(
        driver::run(&args, &mut output, &mut error),
        0,
        "{}",
        String::from_utf8_lossy(&error),
    );
    assert_eq!(output, expected.dump(&detached.symbols).as_bytes());
    assert_eq!(fs::read_to_string(report).unwrap(), json(&detached));
}

#[test]
fn report_file_exists_for_success_policy_failure_and_rejected_obligations() {
    for (source, extra, expected) in [(format!("{CORE}\n{ASSUME}"), "--no-std", 0), (format!("{CORE}\n{ASSUME}"), "--deny-local-assume", 1), ("@intrinsic(ptr_read) i32 read(ptr<const i32> p); i32 f(ptr<const i32> p) { contract { return read(p); } }".into(), "--no-std", 1)] {
        let scratch = Scratch::new();
        let source = scratch.source(&source);
        let report = scratch.0.join("report.json");
        let args = [OsString::from(extra), "--contract-report".into(), report.as_os_str().into(), source.as_os_str().into()];
        let mut output = Vec::new();
        let mut error = Vec::new();
        assert_eq!(driver::run(&args, &mut output, &mut error), expected, "{}", String::from_utf8_lossy(&error));
        let text = fs::read_to_string(report).unwrap();
        assert!(text.contains("\"schema\":1"));
        assert!(text.contains("\"audit\":["));
        if extra == "--deny-local-assume" { assert!(String::from_utf8_lossy(&error).contains("E-CONTRACT-LOCAL-ASSUME")); }
    }
}

#[test]
fn report_never_overwrites_a_source_input() {
    let scratch = Scratch::new();
    let text = "i32 main() { return 0; }";
    let source = scratch.source(text);
    let args = [
        OsString::from("--contract-report"),
        source.as_os_str().into(),
        source.as_os_str().into(),
    ];
    assert_eq!(driver::run(&args, &mut Vec::new(), &mut Vec::new()), 2);
    assert_eq!(fs::read_to_string(source).unwrap(), text);
}

fn report_command(command: &str, paths: &[&std::path::Path]) -> (u8, String, String) {
    let arguments = std::iter::once(OsString::from(command))
        .chain(paths.iter().map(|path| path.as_os_str().into()))
        .collect::<Vec<_>>();
    let mut output = Vec::new();
    let mut error = Vec::new();
    let status = driver::run(&arguments, &mut output, &mut error);
    (
        status,
        String::from_utf8(output).unwrap(),
        String::from_utf8(error).unwrap(),
    )
}

#[test]
fn reports_round_trip_and_diff_assumptions_by_site() {
    let scratch = Scratch::new();
    let before = scratch.0.join("before.json");
    let after = scratch.0.join("after.json");
    let mut a = parse(ASSUME, false);
    let mut b = parse(
        &ASSUME.replace("device lease", "memory mapped device"),
        false,
    );
    assert!(a.check_mir().is_some() && b.check_mir().is_some());
    let baseline = json(&a);
    fs::write(&before, &baseline).unwrap();
    fs::write(&after, json(&b)).unwrap();
    assert_eq!(
        report_command("contract-import", &[&before]),
        (0, baseline, String::new())
    );

    let (status, diff, error) = report_command("contract-diff", &[&before, &after]);
    assert_eq!(status, 0, "{error}");
    let key = a.contract_audit.entries[0].key;
    assert!(
        diff.contains(&format!(
            r#""audit":{{"added":[],"removed":[],"changed":["{key}"]"#
        )),
        "{diff}"
    );

    b.contract_context.target = "different-target".into();
    fs::write(&after, json(&b)).unwrap();
    let (status, _, error) = report_command("contract-diff", &[&before, &after]);
    assert_eq!(status, 2);
    assert!(
        error.contains("target or execution profile differs"),
        "{error}"
    );
}

#[test]
fn report_import_validates_schema_and_evidence_references() {
    let scratch = Scratch::new();
    let path = scratch.0.join("report.json");
    let mut c = Compilation::with_std();
    let file = c
        .sources
        .add(
            "proof.cavo",
            "i32 f() { i32 value = 7; contract { return ptr::read(ptr::as_ptr(&value)); } }".into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_mir().is_some(), "{:#?}", c.diagnostics);
    let document = json(&c);
    fs::write(&path, &document).unwrap();
    let (status, _, error) = report_command("contract-import", &[&path]);
    assert_eq!(status, 0, "{error}");

    let Some((start, _)) = document.split_once(r#""status":"established","key":""#) else {
        panic!("the report must contain an established obligation: {document}");
    };
    let mut missing = document.clone();
    let offset = start.len() + r#""status":"established","key":""#.len();
    missing.replace_range(offset..offset + 71, &format!("sha256:{}", "0".repeat(64)));
    for (invalid, expected) in [
        (
            document.replace(r#""schema":1"#, r#""schema":99"#),
            "unsupported contract report schema",
        ),
        (missing, "missing evidence"),
    ] {
        fs::write(&path, invalid).unwrap();
        let (status, _, error) = report_command("contract-import", &[&path]);
        assert_eq!(status, 2);
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn explain_covers_every_contract_diagnostic_and_rejects_unknown_codes() {
    for code in [
        "E-CONTRACT-003",
        "E-CONTRACT-004",
        "E-CONTRACT-ASSUME",
        "E-CONTRACT-BOUNDARY",
        "E-CONTRACT-OLD",
        "E-CONTRACT-REFINE",
        "E-CONTRACT-LIMIT",
        "E-CONTRACT-LOCAL-ASSUME",
        "E-IMPL-TRUST",
        "E-FRONTEND-STAGE",
    ] {
        let mut output = Vec::new();
        assert_eq!(
            driver::run(
                &["explain".into(), code.into()],
                &mut output,
                &mut Vec::new()
            ),
            0
        );
        let text = String::from_utf8(output).unwrap();
        assert!(text.contains(code) && text.contains("\n\n") && text.len() > 120);
    }
    assert_eq!(
        driver::run(
            &["explain".into(), "E-CONTRACT-999".into()],
            &mut Vec::new(),
            &mut Vec::new()
        ),
        2
    );
}
