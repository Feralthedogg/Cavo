use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!(
                "summary-cli-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("app.cavo"),
            "extern \"C\" { @effects(*) i32 foreign_value(); } i32 main() { return foreign_value(); }",
        )
        .unwrap();
        fs::write(
            root.join("library.o"),
            b"identity bytes; native linker must qualify the object separately",
        )
        .unwrap();
        Self(root)
    }
    fn draft(&self) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .args(["summary-draft", "--artifact"])
            .arg(self.0.join("library.o"))
            .arg(self.0.join("app.cavo"))
            .env("PATH", "")
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn summary_draft_needs_no_native_tools_and_grants_no_effect_claims() {
    let fixture = Fixture::new();
    let first = fixture.draft();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert_eq!(first.stdout, fixture.draft().stdout);
    let text = String::from_utf8(first.stdout).unwrap();
    assert!(text.contains("unreviewed-c-abi-draft"));
    assert!(text.contains("foreign_value"));
    assert!(!text.contains(": true") && !text.contains(": false"));
    assert!(text.contains("\"bounded\": null"));
    let digest = cavo_compiler::external::Summaries::digest(&text);
    let summary = fixture.0.join("draft.cavosum");
    fs::write(&summary, &text).unwrap();
    assert_unreviewed(&text, false);
    assert_unreviewed(&text, true);
    let identity = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("summary-id")
        .arg(&summary)
        .output()
        .unwrap();
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        digest.to_string()
    );
    fs::write(fixture.0.join("library.o"), b"different identity").unwrap();
    assert_ne!(text.as_bytes(), fixture.draft().stdout);
}

fn assert_unreviewed(text: &str, trusted: bool) {
    use cavo_compiler::{Compilation, external::SummaryStatus};
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(
            "app.cavo",
            "extern \"C\" { @effects(*) i32 foreign_value(); } i32 main() { return foreign_value(); }".into(),
        )
        .unwrap();
    compilation.parse(file);
    let digest = compilation
        .add_external_summary("draft.cavosum", text.into())
        .unwrap();
    if trusted {
        compilation.trust_summary(digest);
    }
    let program = compilation.check_executable();
    if trusted {
        assert!(program.is_none());
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-SUMMARY-EFFECT"),
            "{:#?}",
            compilation.diagnostics
        );
    } else {
        let program = program.unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        assert_eq!(program.external.len(), 1);
        assert_eq!(program.external[0].status, SummaryStatus::Untrusted);
    }
}

#[test]
fn summary_draft_requires_an_artifact_and_rejects_trust_options() {
    let fixture = Fixture::new();
    let result = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("summary-draft")
        .arg(fixture.0.join("app.cavo"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let result = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args(["check", "--artifact"])
        .arg(fixture.0.join("library.o"))
        .arg(fixture.0.join("app.cavo"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let result = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args([
            "summary-draft",
            "--trust-summary",
            &"0".repeat(64),
            "--artifact",
        ])
        .arg(fixture.0.join("library.o"))
        .arg(fixture.0.join("app.cavo"))
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
}
