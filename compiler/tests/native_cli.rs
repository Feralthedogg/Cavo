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
            let path = root()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY);
            path.join("cavo-sdk.json").is_file().then_some(path)
        });
    assert!(
        path.is_some() || std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
        "required LLAM SDK missing"
    );
    path
}

#[test]
fn managed_run_exports_a_bounded_task_trace() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("app.cavo"),
        r#"
        i32 work(i32 input) { return input + 1; }
        i32 main() {
            i32 result = 0;
            for (i32 n = 0; n < 1024; n += 1) {
                scope {
                    match (spawn work(n)) {
                        .Ok(task) => {
                            match (task.join()) {
                                .Ok(value) => { result = value; },
                                _ => { return 1; },
                            }
                        },
                        .Err(_) => { return 2; },
                    }
                }
            }
            return result - 982;
        }
        "#,
    )
    .unwrap();
    let trace = "작업.cavotrace";
    let arguments = ["run", "-O2", "--trace", trace, "app.cavo"];
    let plain = fixture.run(&["run", "-O2", "app.cavo"]);
    assert_eq!(plain.status.code(), Some(42), "{plain:?}");
    let traced = fixture.run(&arguments);
    assert_eq!(traced.status.code(), Some(42), "{traced:?}");
    assert_eq!(traced.stdout, plain.stdout);
    assert_eq!(traced.stderr, plain.stderr);

    let summary = fixture.run(&["trace", trace]);
    assert!(summary.status.success(), "{summary:?}");
    let summary = String::from_utf8(summary.stdout).unwrap();
    assert!(summary.contains("image sha256:") && summary.contains("  state "));
    let path = fixture.0.join(trace);
    let saved = fs::read_to_string(&path).unwrap();
    assert!(saved.contains("\"to\":\"DEAD\""));
    if saved.lines().nth(1).unwrap().contains("\"schema\":2") {
        assert!(
            summary.contains("child tasks recorded ")
                && !summary.contains("child tasks recorded 0\n")
        );
        assert!(saved.lines().any(|event| {
            event.contains("\"from\":\"NEW\"")
                && event.contains("\"parent\":")
                && !event.contains("\"parent\":0,")
        }));
    }
    assert!(
        saved
            .lines()
            .any(|line| line.contains("\"dropped\":") && !line.ends_with("\"dropped\":0}"))
    );
    assert_eq!(fixture.run(&arguments).status.code(), Some(125));
    assert_eq!(fs::read_to_string(&path).unwrap(), saved);

    let (truncated, _) = saved.trim_end().rsplit_once('\n').unwrap();
    fs::write(path, format!("{truncated}\n")).unwrap();
    let broken = fixture.run(&["trace", trace]);
    assert_eq!(broken.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&broken.stderr).contains("E-TRACE-INPUT"));
}

#[test]
fn managed_native_schedule_replays_the_checked_transitions() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    let source = r#"
        i32 child(i32 value) {
            i32 total = 0;
            for (i32 n = 0; n < value; n += 1) { total += n; }
            return 42 + total - 820;
        }
        i32 main() {
            scope {
                auto task = match (spawn child(41)) {
                    .Ok(task) => move task,
                    .Err(_) => { return 1; },
                };
                i32 total = 0;
                for (i32 n = 0; n < 9; n += 1) { total += n; }
                return match (task.join()) {
                    .Ok(result) => result + total - 78,
                    _ => 2,
                };
            }
        }
        "#;
    let file = fixture.0.join("app.cavo");
    fs::write(&file, source).unwrap();
    let record = [
        "test",
        "--schedule",
        "native-record",
        "--record-schedule",
        "record",
        "app.cavo",
    ];
    let replay = [
        "test",
        "--schedule",
        "native-replay",
        "--replay",
        "record",
        "app.cavo",
    ];
    let recorded = fixture.run(&record);
    assert!(recorded.status.success(), "{recorded:?}");
    assert!(String::from_utf8_lossy(&recorded.stdout).contains("native task transitions"));
    let replayed = fixture.run(&replay);
    assert!(replayed.status.success(), "{replayed:?}");
    assert!(String::from_utf8_lossy(&replayed.stdout).contains("replayed"));

    let receipt = fixture.0.join("record");
    let evidence = fs::read_to_string(&receipt).unwrap();
    let without_yields = fixture.run(&[
        "test",
        "--schedule",
        "native-record",
        "--yield-every",
        "0",
        "--record-schedule",
        "without-yields",
        "app.cavo",
    ]);
    assert!(without_yields.status.success(), "{without_yields:?}");
    let baseline = fs::read_to_string(fixture.0.join("without-yields")).unwrap();
    let events = |text: &str| text.lines().last().unwrap().parse::<u64>().unwrap();
    assert!(events(&evidence) > events(&baseline));

    let mut lines = evidence.lines().collect::<Vec<_>>();
    let wrong_sequence = format!("sha256:{}", "00".repeat(32));
    lines[4] = &wrong_sequence;
    fs::write(&receipt, format!("{}\n", lines.join("\n"))).unwrap();
    let diverged = fixture.run(&replay);
    assert!(!diverged.status.success(), "{diverged:?}");
    assert!(String::from_utf8_lossy(&diverged.stderr).contains("native schedule diverged"));

    fs::write(&receipt, evidence).unwrap();
    fs::write(&file, source.replace("child(41)", "child(40)")).unwrap();
    let changed = fixture.run(&replay);
    assert!(!changed.status.success(), "{changed:?}");
    assert!(String::from_utf8_lossy(&changed.stderr).contains("source or compiler changed"));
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
    fs::write(
        fixture.0.join("app.cavo"),
        "i32 child(i32 n) { return n + 1; } i32 main() { scope { auto a = spawn child(41); return match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, Result::Err(_) => 81 }, Result::Err(_) => 82 }; } }",
    )
    .unwrap();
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

#[test]
fn managed_dynamic_frame_errors_suggest_only_the_missing_supertraits() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    for (bounds, missing) in [
        ("", &["Sync", "SuspendSafe"][..]),
        (": Sync", &["SuspendSafe"][..]),
        (": SuspendSafe", &["Sync"][..]),
    ] {
        let source = format!(
            "trait Shape{bounds} {{ i32 area(&self); }} struct Item {{ i32 n; }} impl Shape for Item {{ i32 area(&self) {{ return self.n; }} }} i32 read(&dyn Shape value) {{ return value.area(); }} i32 main() {{ Item value = Item {{ n: 42 }}; return read(&value); }}"
        );
        fs::write(fixture.0.join("app.cavo"), source).unwrap();
        let result = fixture.run(&["build", "app.cavo"]);
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1), "{error}");
        assert!(error.contains("error[E-CODEGEN-FRAME]"), "{error}");
        assert!(
            error.contains("= note: live value does not satisfy"),
            "{error}"
        );
        for property in ["Sync", "SuspendSafe"] {
            let help = format!("= help: add `{property}` to the supertraits of `Shape`");
            assert_eq!(
                error.contains(&help),
                missing.contains(&property),
                "{bounds}: {error}"
            );
        }
        assert!(!error.contains("owning transfer contract"), "{error}");
    }
}

#[test]
fn managed_frames_over_half_a_task_stack_name_the_local_to_move() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    // The strided stores keep the array in the frame at O2 as well.
    let array = |size: usize| {
        format!(
            "import std::env;\nu8 touch(usize n) {{\n    u8[{size}] big = [0; {size}];\n    for (usize i = 0; i < {size}; i += 512) {{ big[i] = n as u8; }}\n    return big[n * 512] + 6;\n}}\ni32 main() {{ return touch(env::args_len()) as i32; }}\n"
        )
    };
    fs::write(fixture.0.join("app.cavo"), array(40000)).unwrap();
    for profile in [
        &["build", "app.cavo"][..],
        &["build", "--release", "app.cavo"],
    ] {
        let result = fixture.run(profile);
        let error = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1), "{profile:?}: {error}");
        for expected in [
            "error[E-NATIVE-STACK-FRAME]: `touch` needs a ",
            "-byte stack frame, over the 32768-byte limit for managed frames",
            "u8[40000] big = [0; 40000];",
            "= note: `big` occupies 40000 bytes of the frame",
            "= note: a managed task stack has 65536 usable bytes",
            "= help: keep large data in heap storage such as `Vec`",
        ] {
            assert!(error.contains(expected), "missing {expected}: {error}");
        }
    }
    // A native thread stack is not a managed task stack.
    for profile in [
        &["build", "--runtime=none", "app.cavo"][..],
        &["build", "--runtime=none", "--release", "app.cavo"],
    ] {
        let path = fixture.build(profile);
        assert_eq!(Command::new(path).status().unwrap().code(), Some(7));
    }
    let heap = "import std::env;\nu8 touch(usize n) {\n    auto big = match (vec::zeroed_bytes(40000)) { Result::Ok(bytes) => move bytes, Result::Err(_) => { return 9; } };\n    return big.as_slice()[n] + 7;\n}\ni32 main() { return touch(env::args_len()) as i32; }\n";
    for source in [array(4096), heap.to_owned()] {
        fs::write(fixture.0.join("app.cavo"), source).unwrap();
        for profile in [
            &["build", "app.cavo"][..],
            &["build", "--release", "app.cavo"],
        ] {
            let path = fixture.build(profile);
            assert_eq!(Command::new(path).status().unwrap().code(), Some(7));
        }
    }
}

#[test]
fn incremental_managed_frame_errors_point_to_the_source_local() {
    if llvm().is_none() || sdk().is_none() {
        return;
    }
    let fixture = Fixture::new();
    fs::write(
        fixture.0.join("Cavo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nsources = [\"app.cavo\"]\n",
    )
    .unwrap();
    fs::write(
        fixture.0.join("app.cavo"),
        r#"module app;
u8 touch(usize index) {
    u8[40000] big = [0; 40000];
    big[index] = 7;
    return big[index];
}
i32 main() { return touch(512) as i32; }
"#,
    )
    .unwrap();
    let result = fixture
        .command()
        .args([
            "build",
            "--no-std",
            "--runtime=llam",
            "--manifest-path",
            "Cavo.toml",
            "--offline",
        ])
        .env_remove("CAVO_NO_INCREMENTAL")
        // Cargo's loader overrides would bypass the native cache path.
        .env_remove("DYLD_FALLBACK_LIBRARY_PATH")
        .env_remove("LD_LIBRARY_PATH")
        .env("CAVO_CACHE_TRACE", "1")
        .output()
        .unwrap();
    let error = String::from_utf8(result.stderr).unwrap();
    assert_eq!(result.status.code(), Some(1), "{error}");
    assert!(
        error.contains("separate native fallback (E-NATIVE-STACK-FRAME:"),
        "{error}"
    );
    assert!(
        error.contains("error[E-NATIVE-STACK-FRAME]: `touch`"),
        "{error}"
    );
    assert!(error.contains("`big` occupies 40000 bytes"), "{error}");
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
        &format!("public ABI: {}", native::LLAM_PUBLIC_ABI),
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
        vec!["doctor", "--llam-archive", "llam.tar.xz"],
        vec![
            "sdk",
            "--llam-archive",
            "llam.tar.xz",
            "--llam-asan-build",
            ".",
        ],
        vec![
            "sdk",
            "--llam-archive",
            "llam.tar.xz",
            "--llam-source",
            ".",
            "--llam-build",
            ".",
        ],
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
    let grammar = String::from_utf8(grammar.stdout).unwrap();
    assert!(grammar.contains("Cavo S1") && grammar.contains("source_file ="));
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
