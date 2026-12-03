use cavo_compiler::native;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let parent = root().join("target/native-cli-tests");
        fs::create_dir_all(&parent).unwrap();
        let path = parent.join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("app.cavo"), "i32 main() { return 42; }\n").unwrap();
        Self(path)
    }
    fn run(&self, arguments: &[&str]) -> Output {
        let mut command = self.command();
        command.args(arguments);
        command.output().unwrap()
    }
    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command.current_dir(&self.0);
        if let Some(llvm) = llvm() {
            command.env("CAVO_LLVM_BIN", llvm);
        }
        if let Some(sdk) = sdk() {
            command.env("CAVO_LLAM_SDK", sdk);
        }
        command
    }
    fn build(&self, arguments: &[&str]) -> PathBuf {
        let result = self.run(arguments);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let output = String::from_utf8(result.stdout).unwrap();
        PathBuf::from(output.trim().strip_prefix("built ").unwrap())
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_owned()
}
fn llvm() -> Option<PathBuf> {
    let explicit = std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from);
    let required = explicit.is_some() || std::env::var_os("CAVO_NATIVE_REQUIRED").is_some();
    let path = explicit
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|path| path.join("llc").is_file())
        })
        .filter(|path| {
            Command::new(path.join(if cfg!(windows) { "llc.exe" } else { "llc" }))
                .arg("--version")
                .output()
                .is_ok_and(|output| {
                    output.status.success()
                        && String::from_utf8_lossy(&output.stdout)
                            .split_whitespace()
                            .any(|word| word == cavo_compiler::native::LLVM_VERSION)
                })
        });
    assert!(
        path.is_some() || !required,
        "native CLI tests require LLVM {}",
        native::LLVM_VERSION,
    );
    path
}
fn sdk() -> Option<PathBuf> {
    let path = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .or_else(|| {
            let path = root().join("target/cavo-native-sdk/llam-3.0.0");
            path.join("cavo-sdk.json").is_file().then_some(path)
        });
    assert!(
        path.is_some() || std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
        "required LLAM SDK missing"
    );
    path
}

#[test]
fn managed_native_build_qualifies_alternate_instruction_selectors() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let mut selectors = vec!["--isel=fast"];
    if cfg!(target_arch = "aarch64") {
        selectors.push("--isel=global");
    }
    for selector in selectors {
        let binary = fixture.build(&["build", "--runtime=llam", selector, "app.cavo"]);
        assert_eq!(Command::new(binary).status().unwrap().code(), Some(42));
    }
}

#[test]
fn managed_link_optimizations_keep_qualified_images() {
    if std::env::var_os("CAVO_LINK_OPTIMIZATION_REQUIRED").is_none() {
        return;
    }
    assert!(llvm().is_some());
    let options = native::Options {
        llam_sdk: Some(sdk().expect("the link optimization test needs the qualified LLAM SDK")),
        ..native::Options::default()
    };
    let fixture = Fixture::new();
    for flags in [
        &["-O0", "--lto=full"][..],
        &["-O2", "--lto=full", "--icf=safe"],
        &["-O2", "--lto=thin", "--icf=safe"],
        &["-O2", "--icf=safe"],
    ] {
        let args = ["build"]
            .into_iter()
            .chain(flags.iter().copied())
            .chain(["app.cavo"])
            .collect::<Vec<_>>();
        let image = fixture.build(&args);
        assert!(native::verify_image(&image, &options).unwrap() > 0);
        assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    }
}

#[test]
fn managed_native_sanitizers_execute_admitted_tasks() {
    let Some(sdk) = std::env::var_os("CAVO_FIBER_SANITIZER_SDK") else {
        return;
    };
    let fixture = Fixture::new();
    for flags in ["--sanitize=address", "--sanitize=thread"] {
        for optimization in ["-O0", "-O2"] {
            let result = fixture
                .command()
                .env("CAVO_LLAM_SDK", &sdk)
                .env(
                    "ASAN_OPTIONS",
                    "halt_on_error=1:detect_stack_use_after_return=1",
                )
                .env("TSAN_OPTIONS", "halt_on_error=1")
                .args(["run", flags, optimization, "app.cavo"])
                .output()
                .unwrap();
            assert_eq!(
                result.status.code(),
                Some(42),
                "{flags} {optimization}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
}

#[test]
fn separately_sealed_cavo_images_use_a_typed_managed_call() {
    let Some(sdk) = std::env::var_os("CAVO_SHARED_LIBRARY_SDK") else {
        return;
    };
    let fixture = Fixture::new();
    let library_name = format!("managed-provider.{}", std::env::consts::DLL_EXTENSION);
    fs::write(
        fixture.0.join("provider.cavo"),
        "extern \"C\" { i32 increment(i32 value) { return value + 1; } }",
    )
    .unwrap();
    let result = fixture
        .command()
        .env("CAVO_LLAM_SDK", &sdk)
        .args([
            "build",
            "--release",
            "--emit=shared",
            "-o",
            &library_name,
            "provider.cavo",
        ])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    let source = "extern \"C\" { i32 increment(i32 value); } i32 main() { return increment(41); }";
    fs::write(fixture.0.join("app.cavo"), source).unwrap();
    let summary = managed_summary(source, &fixture.0.join(&library_name));
    let digest = cavo_compiler::external::Summaries::digest(&summary).to_string();
    fs::write(fixture.0.join("provider.cavosum"), summary).unwrap();
    let result = fixture
        .command()
        .env("CAVO_LLAM_SDK", &sdk)
        .args([
            "run",
            "--release",
            "--link-managed",
            &library_name,
            "--summary",
            "provider.cavosum",
            "--trust-summary",
            &digest,
            "app.cavo",
        ])
        .output()
        .unwrap();
    assert_eq!(
        result.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn managed_summary(source: &str, library: &Path) -> String {
    use cavo_compiler::{
        Compilation,
        external::{digest::sha256, interface},
    };
    let mut compilation = Compilation::default();
    let file = compilation.sources.add("app.cavo", source.into()).unwrap();
    compilation.parse(file);
    let program = compilation.check_types().expect("checked managed import");
    let interface =
        interface::interfaces(&program, &compilation.symbols, &compilation.sources).unwrap();
    let external = interface
        .iter()
        .find(|function| function.abi == "C")
        .unwrap();
    let library = sha256(&fs::read(library).unwrap());
    format!(
        r#"{{"schema":1,"id":"test-managed-library","version":"1","artifact":"{library}",
        "functions":[{{"name":"{}","abi":"C","signature":"{}","returns":[],
        "effects":{{"no_retain":true,"no_free":true,"no_callback":true,"no_unwind":true,
        "no_suspend":true,"no_block":true,"no_allocate":true,"preserves_validity":true,"reads":[],"writes":[]}}}}]}}"#,
        external.name, external.signature
    )
}

#[test]
fn native_build_run_and_owned_paths_work_at_debug_and_release() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    for release in [false, true] {
        let args = if release {
            vec!["build", "--runtime=none", "--release", "app.cavo"]
        } else {
            vec!["build", "--runtime=none", "app.cavo"]
        };
        let path = fixture.build(&args);
        assert!(path.starts_with(fixture.0.join("target/cavo")));
        let profile = if release { "release" } else { "debug" };
        assert!(
            path.components()
                .any(|component| component.as_os_str() == profile)
        );
        assert_eq!(Command::new(path).status().unwrap().code(), Some(42));
        let args = if release {
            vec!["run", "--runtime=none", "--release", "app.cavo"]
        } else {
            vec!["run", "--runtime=none", "app.cavo"]
        };
        assert_eq!(fixture.run(&args).status.code(), Some(42));
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn native_cli_runs_with_fatal_ubsan_support() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let result = fixture.run(&["run", "--sanitize=undefined", "app.cavo"]);
    assert_eq!(
        result.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn requested_ir_and_objects_are_the_only_retained_codegen_files() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let ir = fixture.build(&["build", "--emit=llvm-ir", "app.cavo"]);
    assert!(fs::read_to_string(ir).unwrap().contains("Cavo checked MIR"));
    let object = fixture.build(&["build", "--runtime=none", "--emit=obj", "app.cavo"]);
    assert!(fs::metadata(object).unwrap().len() > 0);
    let executable = fixture.build(&["build", "--runtime=none", "app.cavo"]);
    for entry in fs::read_dir(executable.parent().unwrap()).unwrap() {
        let path = entry.unwrap().path();
        assert!(
            !path
                .file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with(".cavo-native")
        );
        assert_ne!(path.file_name().unwrap(), "optimized.ll");
        assert_ne!(path.file_name().unwrap(), "program.mir");
    }
}

#[test]
fn clean_preserves_modified_unowned_sources_and_sdk_data() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let path = fixture.build(&["build", "--runtime=none", "app.cavo"]);
    let original = fs::read(&path).unwrap();
    let mut changed = original.clone();
    changed.push(0);
    fs::write(&path, changed).unwrap();
    let foreign = path.parent().unwrap().join("user-data.txt");
    fs::write(&foreign, "keep").unwrap();
    let sdk = fixture.0.join("target/cavo-native-sdk");
    fs::create_dir_all(&sdk).unwrap();
    fs::write(sdk.join("keep"), "dependency").unwrap();
    let result = fixture.run(&["clean"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(
        path.exists()
            && foreign.exists()
            && sdk.join("keep").exists()
            && fixture.0.join("app.cavo").exists()
    );
    fs::write(&path, original).unwrap();
    let result = fixture.run(&["clean"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(!path.exists());
    assert!(foreign.exists() && sdk.join("keep").exists());
}

#[test]
fn clean_rejects_forged_traversal_and_serializes_with_active_operations() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    fixture.build(&["build", "--runtime=none", "app.cavo"]);
    let lock = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(fixture.0.join("target/cavo/.cavo-lock"))
        .unwrap();
    lock.lock().unwrap();
    assert_eq!(fixture.run(&["clean"]).status.code(), Some(1));
    lock.unlock().unwrap();
    let source = fixture.0.join("app.cavo");
    let record = fixture
        .0
        .join("target/cavo/.ownership")
        .join(format!("{}.json", "a".repeat(64)));
    let digest = cavo_compiler::external::digest::sha256(&fs::read(&source).unwrap());
    fs::write(&record, format!("{{\"schema\":1,\"tool\":\"cavoite\",\"path\":\"../../app.cavo\",\"sha256\":\"{digest}\"}}")).unwrap();
    assert_eq!(fixture.run(&["clean"]).status.code(), Some(1));
    assert!(source.exists() && record.exists());
}

#[cfg(unix)]
#[test]
fn clean_does_not_follow_file_or_parent_symlinks() {
    use std::os::unix::fs::symlink;
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let path = fixture.build(&["build", "--runtime=none", "app.cavo"]);
    let saved = fixture.0.join("saved-executable");
    fs::rename(&path, &saved).unwrap();
    symlink(fixture.0.join("app.cavo"), &path).unwrap();
    assert_eq!(fixture.run(&["clean"]).status.code(), Some(1));
    assert!(
        fixture.0.join("app.cavo").exists()
            && fs::symlink_metadata(&path)
                .unwrap()
                .file_type()
                .is_symlink()
    );
    fs::remove_file(&path).unwrap();
    fs::rename(&saved, &path).unwrap();
    let parent = path.parent().unwrap();
    let outside = fixture.0.join("moved-profile");
    fs::rename(parent, &outside).unwrap();
    symlink(&outside, parent).unwrap();
    assert_eq!(fixture.run(&["clean"]).status.code(), Some(1));
    assert!(outside.join(path.file_name().unwrap()).exists());
}

#[test]
fn native_failures_preserve_previous_output_and_have_stage_specific_errors() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let path = fixture.build(&["build", "--runtime=none", "app.cavo"]);
    let before = fs::read(&path).unwrap();
    fs::write(fixture.0.join("app.cavo"), "i32 main() { return true; }").unwrap();
    let result = fixture.run(&["build", "--runtime=none", "app.cavo"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&result.stderr).contains("E-TYPE-MISMATCH"));
    assert_eq!(before, fs::read(&path).unwrap());
    fs::write(fixture.0.join("app.cavo"), "i32 main() { return 42; }").unwrap();
    let result = fixture.run(&["build", "--llam-sdk", "missing-sdk", "app.cavo"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&result.stderr).contains("E-LLAM-SDK"));
    assert_eq!(before, fs::read(&path).unwrap());
}

#[test]
fn managed_build_run_and_doctor_report_real_admission() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let path = fixture.build(&["build", "app.cavo"]);
    assert_eq!(Command::new(path).status().unwrap().code(), Some(42));
    assert_eq!(fixture.run(&["run", "app.cavo"]).status.code(), Some(42));
    let result = fixture.run(&["doctor"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report = String::from_utf8(result.stdout).unwrap();
    for expected in [
        "Rust:",
        &format!("LLVM: {}", native::LLVM_VERSION),
        "target:",
        "sysroot:",
        &format!("LLAM: {}", native::LLAM_RELEASE),
        "public ABI: 2.7",
        "managed compiler ABI: 1.0",
        "SDK producer: sha256:",
        "image verifier: sha256:",
        "requested policy: async-required",
        "effective policy: async-required",
        "runtime admission probe: passed",
    ] {
        assert!(report.contains(expected), "missing {expected}: {report}");
    }
    assert!(
        !fs::read_dir(fixture.0.join("target/cavo"))
            .unwrap()
            .any(|entry| entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".cavo-native"))
    );
}

#[test]
fn native_option_validation_does_not_silently_enable_other_profiles() {
    let fixture = Fixture::new();
    for arguments in [
        vec!["run", "--emit=obj", "app.cavo"],
        vec!["check", "-O2", "app.cavo"],
        vec!["build", "--offline", "app.cavo"],
        vec!["build", "--runtime=cooperative", "app.cavo"],
        vec!["build", "--lto", "app.cavo"],
        vec!["build", "--lto=thin", "--emit=obj", "app.cavo"],
        vec!["build", "--icf=all", "app.cavo"],
        vec!["build", "-fsanitize=address", "app.cavo"],
        vec!["sdk", "--llam-source", ".", "--llam-build", ".", "-O0"],
        vec![
            "sdk",
            "--llam-source",
            ".",
            "--llam-build",
            ".",
            "--no-probe",
        ],
    ] {
        assert_eq!(
            fixture.run(&arguments).status.code(),
            Some(2),
            "{arguments:?}"
        );
    }
    let grammar = fixture.run(&["--grammar"]);
    assert!(grammar.status.success());
    assert!(String::from_utf8_lossy(&grammar.stdout).contains("frozen source grammar"));
}

#[test]
fn dotted_names_and_explicit_outputs_keep_their_requested_identity() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    fs::rename(fixture.0.join("app.cavo"), fixture.0.join("app.test.cavo")).unwrap();
    let ir = fixture.build(&["build", "--emit=llvm-ir", "app.test.cavo"]);
    assert_eq!(ir.file_name().unwrap(), "app.test.ll");
    let explicit = fixture.build(&["build", "--runtime=none", "-o", "chosen", "app.test.cavo"]);
    assert_eq!(explicit, fixture.0.join("chosen"));
    assert_eq!(Command::new(&explicit).status().unwrap().code(), Some(42));
    assert!(fixture.run(&["clean"]).status.success());
    assert!(!ir.exists() && explicit.exists());
}

#[test]
fn package_build_obeys_the_lock_and_places_outputs_beside_the_manifest() {
    if llvm().is_none() {
        return;
    }
    let fixture = Fixture::new();
    fs::create_dir(fixture.0.join("pkg")).unwrap();
    fs::create_dir(fixture.0.join("pkg/src")).unwrap();
    fs::rename(
        fixture.0.join("app.cavo"),
        fixture.0.join("pkg/src/main.cavo"),
    )
    .unwrap();
    fs::write(
        fixture.0.join("pkg/Cavo.toml"),
        "[package]\nname = \"sample\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    let result = fixture.run(&["lock", "--manifest-path", "pkg/Cavo.toml", "--offline"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let path = fixture.build(&[
        "build",
        "--manifest-path",
        "pkg/Cavo.toml",
        "--locked",
        "--offline",
        "--runtime=none",
    ]);
    assert!(path.starts_with(fixture.0.join("pkg/target/cavo")));
    assert_eq!(Command::new(&path).status().unwrap().code(), Some(42));
    fs::write(
        fixture.0.join("pkg/src/main.cavo"),
        "i32 main() { return 7; }",
    )
    .unwrap();
    let result = fixture.run(&[
        "build",
        "--manifest-path",
        "pkg/Cavo.toml",
        "--locked",
        "--runtime=none",
    ]);
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&result.stderr).contains("Cavo.lock"));
    assert_eq!(Command::new(path).status().unwrap().code(), Some(42));
}

#[test]
fn doctor_does_not_claim_an_unrun_probe_passed() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let result = fixture.run(&["doctor", "--no-probe"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("effective policy: not measured (--no-probe)"));
    assert!(text.contains("runtime admission probe: not run"));
    assert!(!fixture.0.join("target").exists());
}
