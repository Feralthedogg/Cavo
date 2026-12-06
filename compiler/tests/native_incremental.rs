use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

struct Project(PathBuf);

impl Project {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target")
            .join(format!(
                "native-incremental-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
        fs::create_dir(&root).unwrap();
        let project = Self(root);
        project.put("app/Cavo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\ndep = { path = \"../lib\" }\n");
        project.put(
            "lib/Cavo.toml",
            "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
        );
        project.put(
            "app/src/main.cavo",
            "module app; import dep::math; i32 main() { return math::value() as i32; }",
        );
        project.put(
            "lib/src/lib.cavo",
            "module math; @effects(bounded, pure) pub i32 value() { return 7; }",
        );
        project
    }

    fn put(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn call(&self, mode: &str, runtime: &str, flags: &[&str]) -> Output {
        self.call_with_std(mode, runtime, flags, None)
    }

    fn call_with_std(
        &self,
        mode: &str,
        runtime: &str,
        flags: &[&str],
        donor: Option<&Path>,
    ) -> Output {
        self.call_compiler(
            Path::new(env!("CARGO_BIN_EXE_cavoite")),
            mode,
            runtime,
            flags,
            donor,
        )
    }

    fn call_compiler(
        &self,
        compiler: &Path,
        mode: &str,
        runtime: &str,
        flags: &[&str],
        donor: Option<&Path>,
    ) -> Output {
        self.command(compiler, mode, runtime, flags, donor)
            .output()
            .unwrap()
    }

    fn command(
        &self,
        compiler: &Path,
        mode: &str,
        runtime: &str,
        flags: &[&str],
        donor: Option<&Path>,
    ) -> Command {
        let mut command = Command::new(compiler);
        // Cold-cache tests also run against SDKs that ship standard objects.
        command.env("CAVO_PREBUILT_STD", donor.unwrap_or(&self.0));
        command.arg(mode);
        if !runtime.is_empty() {
            command.arg(runtime);
        }
        command
            .args(["--offline", "--manifest-path"])
            .arg(self.0.join("app/Cavo.toml"))
            .args(flags)
            .env("CAVO_CACHE_TRACE", "1")
            .env_remove("DYLD_FALLBACK_LIBRARY_PATH")
            .env_remove("LD_LIBRARY_PATH");
        command
    }

    fn clean(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .arg("clean")
            .current_dir(self.0.join("app"))
            .output()
            .unwrap()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn trace(result: &Output, status: i32) -> String {
    let log = String::from_utf8_lossy(&result.stderr);
    assert_eq!(result.status.code(), Some(status), "{log}");
    log.into_owned()
}

fn missing_native(result: &Output) -> bool {
    std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
        && ["E-LLVM-TOOLS", "E-LLVM-VERSION", "E-LLAM-SDK"]
            .into_iter()
            .any(|code| String::from_utf8_lossy(&result.stderr).contains(code))
}

#[cfg(unix)]
fn llvm_tool_wrappers(project: &Project) -> Option<PathBuf> {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .or_else(|| std::env::var_os("LLAM_LLVM_BIN"))
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .chain(std::env::split_paths(
                    &std::env::var_os("PATH").unwrap_or_default(),
                ))
                .find(|bin| bin.join("clang").is_file() && bin.join("llc").is_file())
        })?;
    let llvm = llvm.canonicalize().ok()?;
    let wrapper = r#"#!/bin/sh
tool=${0##*/}
fail() {
    printf '%s\n' "$1" >>"$CAVO_TEST_TOOL_CALLS"
    printf 'injected %s failure\n' "$1" >&2
    exit 23
}
case "$tool:$CAVO_TEST_FAIL_PHASE" in
    opt:opt)
        case "$1" in -passes=*) fail opt ;; esac
        ;;
    clang:link)
        for arg do
            case "$arg" in */program) fail link ;; esac
        done
        ;;
esac
exec "$CAVO_TEST_REAL_LLVM/$tool" "$@"
"#;
    for tool in ["clang", "opt"] {
        project.put(&format!("llvm/{tool}"), wrapper);
        fs::set_permissions(
            project.0.join("llvm").join(tool),
            fs::Permissions::from_mode(0o755),
        )
        .unwrap();
    }
    for tool in ["llc", "llvm-link", "llvm-nm", "llvm-objcopy"] {
        symlink(llvm.join(tool), project.0.join("llvm").join(tool)).unwrap();
    }
    Some(llvm)
}

#[cfg(unix)]
#[test]
fn native_tool_errors_preserve_the_last_successful_build() {
    let project = Project::new();
    let Some(llvm) = llvm_tool_wrappers(&project) else {
        assert!(std::env::var_os("CAVO_NATIVE_REQUIRED").is_none());
        return;
    };
    let executable = project.0.join("app/target/verified");
    let calls = project.0.join("tool-calls");
    let build = |phase: &str| {
        project
            .command(
                Path::new(env!("CARGO_BIN_EXE_cavoite")),
                "build",
                "--runtime=none",
                &["--no-std", "-O2"],
                None,
            )
            .arg("--llvm-bin")
            .arg(project.0.join("llvm"))
            .arg("-o")
            .arg(&executable)
            .env("CAVO_TEST_REAL_LLVM", &llvm)
            .env("CAVO_TEST_FAIL_PHASE", phase)
            .env("CAVO_TEST_TOOL_CALLS", &calls)
            .output()
            .unwrap()
    };
    let first = build("");
    if missing_native(&first) {
        return;
    }
    trace(&first, 0);
    let original = fs::read(&executable).unwrap();

    project.put(
        "lib/src/lib.cavo",
        "module math; @effects(bounded, pure) pub i32 value() { return 9; }",
    );
    for phase in ["opt", "link"] {
        fs::write(&calls, "").unwrap();
        let log = trace(&build(phase), 1);
        assert!(log.contains("E-LLVM-TOOL"), "{log}");
        assert!(log.contains(&format!("injected {phase} failure")), "{log}");
        assert!(!log.contains("fallback"), "{log}");
        assert_eq!(fs::read_to_string(&calls).unwrap().trim(), phase);
        assert_eq!(fs::read(&executable).unwrap(), original);
    }

    trace(&build(""), 0);
    assert_eq!(Command::new(&executable).status().unwrap().code(), Some(9));
    let log = trace(&build(""), 0);
    assert!(log.contains("executable hit"), "{log}");
}

#[test]
fn warned_build_reuses_the_executable_and_replays_diagnostics() {
    fn diagnostic_text(log: &str) -> String {
        log.lines()
            .filter(|line| !line.starts_with("cavo cache:") && !line.starts_with("cavo timing:"))
            .collect::<Vec<_>>()
            .join("\n")
    }

    let project = Project::new();
    let runtime = "--runtime=none";
    let flags = ["--no-std"];
    let source = concat!(
        "module app; import dep::math;\n",
        "@must_use(\"observe this status\") i32 observed() { return 0; }\n",
        "i32 main() { observed(); return math::value(); }\n",
    );
    project.put("app/src/main.cavo", source);
    let cold = project.call("build", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let expected = diagnostic_text(&trace(&cold, 0));
    assert!(
        expected.contains("W-MUST-USE") && expected.contains("observe this status"),
        "{expected}"
    );

    for (mode, status) in [("build", 0), ("run", 7)] {
        let hit = trace(&project.call(mode, runtime, &flags), status);
        assert!(
            hit.contains("executable hit") && !hit.contains("whole-check-mono"),
            "{hit}"
        );
        assert_eq!(diagnostic_text(&hit), expected);
    }

    let receipt = find_cache(&project.0.join("app/target/cavo/incremental"), |name| {
        name.starts_with("native-warnings-") && name.ends_with(".check")
    });
    let mut damaged = fs::read(&receipt).unwrap();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&receipt, damaged).unwrap();
    let recovered = trace(&project.call("build", runtime, &flags), 0);
    assert!(
        !recovered.contains("executable hit") && recovered.contains("link hit"),
        "{recovered}"
    );
    assert_eq!(diagnostic_text(&recovered), expected);

    project.put(
        "app/src/main.cavo",
        &source.replace("observe this status", "observe the revised status"),
    );
    let revised = trace(&project.call("build", runtime, &flags), 0);
    assert!(!revised.contains("executable hit"), "{revised}");
    let hit = trace(&project.call("build", runtime, &flags), 0);
    assert!(
        hit.contains("executable hit") && hit.contains("observe the revised status"),
        "{hit}"
    );
    assert_eq!(diagnostic_text(&hit), diagnostic_text(&revised));
    assert!(project.clean().status.success());
    assert!(!receipt.exists());
}

#[test]
fn reuse_certified_image_when_link_inputs_are_equal() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["--no-std"];
    let source = "module math; @effects(bounded, pure) pub i32 value() { return 7; }";
    project.put("lib/src/lib.cavo", source);
    let first = project.call("build", runtime, &flags);
    if missing_native(&first) {
        return;
    }
    let log = trace(&first, 0);
    assert!(log.contains("admission verified"), "{log}");
    let built = String::from_utf8(first.stdout).unwrap();
    let executable = Path::new(built.trim().strip_prefix("built ").unwrap());
    let original = fs::metadata(executable).unwrap().modified().unwrap();
    project.put(
        "lib/src/lib.cavo",
        &format!("{source}\n// no executable change\n"),
    );
    let log = trace(&project.call("run", runtime, &flags), 7);
    assert!(
        log.contains("link hit") && log.contains("admission hit"),
        "{log}"
    );
    assert_eq!(
        fs::metadata(executable).unwrap().modified().unwrap(),
        original
    );
    project.put("lib/src/lib.cavo", &source.replace("return 7", "return 9"));
    let log = trace(&project.call("run", runtime, &flags), 9);
    assert!(
        log.contains("link built") && log.contains("admission verified"),
        "{log}"
    );
}

#[test]
fn native_package_rebuild_scope() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["--no-std", "-O2"];
    let source = |value, ty| {
        format!(
            "module math; i32 helper() {{ return {value}; }} @effects(bounded, pure) pub {ty} value() {{ return helper() as {ty}; }}"
        )
    };
    project.put("lib/src/lib.cavo", &source(7, "i32"));
    let first = project.call("build", runtime, &flags);
    if missing_native(&first) {
        return;
    }
    let log = trace(&first, 0);
    assert!(
        log.contains("native package lib checked") && log.contains("native package app checked"),
        "{log}"
    );
    let cache = project.0.join("app/target/cavo/incremental");
    assert!(fs::read_dir(&cache).unwrap().any(|entry| {
        entry
            .unwrap()
            .path()
            .extension()
            .is_some_and(|e| e == "cavi")
    }));

    project.put("lib/src/lib.cavo", &source(8, "i32"));
    let log = trace(&project.call("run", runtime, &flags), 8);
    assert!(
        log.contains("native package lib checked") && log.contains("native package app hit"),
        "{log}"
    );
    assert!(
        log.contains("timing: mono lib") && !log.contains("timing: mono app"),
        "{log}"
    );
    assert!(!log.contains("fallback"), "{log}");

    project.put("lib/src/lib.cavo", &source(9, "i64"));
    let log = trace(&project.call("run", runtime, &flags), 9);
    assert!(
        log.contains("native package lib checked") && log.contains("native package app checked"),
        "{log}"
    );
    assert!(
        log.contains("timing: mono app") && log.contains("admission verified"),
        "{log}"
    );
}

#[test]
fn native_reuses_verified_std_body_checks() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    let cold = project.call("build", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 0);
    assert_eq!(log.matches("timing: stdlib verified").count(), 1, "{log}");
    assert!(log.contains("native stdlib lib bodies reused"), "{log}");
    assert!(log.contains("native stdlib app bodies reused"), "{log}");
    let proof = project.0.join("app/target/cavo/incremental/stdlib.check");
    let published = fs::read(&proof).unwrap();
    assert_eq!(published.len(), 40);

    let source = "module math; @effects(bounded, pure) pub i64 value() { return 9; }";
    project.put("lib/src/lib.cavo", source);
    let log = trace(&project.call("run", runtime, &flags), 9);
    assert_eq!(log.matches("timing: stdlib hit").count(), 1, "{log}");
    assert!(log.contains("native package app checked"), "{log}");
    assert!(log.contains("native stdlib app bodies reused"), "{log}");

    let mut damaged = published.clone();
    damaged[8] ^= 1;
    fs::write(&proof, damaged).unwrap();
    project.put("lib/src/lib.cavo", &format!("{source}\n// comment\n"));
    let log = trace(&project.call("run", runtime, &flags), 9);
    assert_eq!(log.matches("timing: stdlib verified").count(), 1, "{log}");
    assert!(log.contains("admission hit"), "{log}");
    assert_eq!(fs::read(&proof).unwrap(), published);

    project.put(
        "app/src/main.cavo",
        r#"module app; import dep::math;
        i32 main() {
            Vec<i32> values = Vec::new();
            String text = String::new();
            return math::value() as i32 + values.len() as i32 + text.len() as i32
                + std::str::len("Cavo") as i32;
        }"#,
    );
    let log = trace(&project.call("run", runtime, &flags), 13);
    assert!(
        log.contains("native stdlib app standard interfaces applied"),
        "{log}"
    );
    assert!(!log.contains("native stdlib app bodies reused"), "{log}");
}

#[test]
fn build_seeds_source_check_for_the_graph_and_unchanged_dependencies() {
    let project = Project::new();
    project.put("lib/src/lib.cavo", "module math; pub struct Value { pub i32 n; } @effects() @bounded pub i32 value() { return 7; }");
    let built = project.call("build", "--runtime=llam", &["-O2"]);
    if missing_native(&built) {
        return;
    }
    let log = trace(&built, 0);
    assert!(!log.contains("fallback"), "{log}");
    let interfaces = project.0.join("app/target/cavo/incremental");
    assert!(fs::read_dir(&interfaces).unwrap().flatten().any(|entry| {
        fs::read(entry.path()).ok().is_some_and(|bytes| {
            bytes.starts_with(b"CAVI\x01") && matches!(bytes.get(101), Some(2 | 3))
        })
    }));
    let checked = trace(&project.call("check", "", &[]), 0);
    assert!(checked.contains("whole-graph check hit"), "{checked}");

    let main = "module app; import dep::math; i32 main() { return math::value() + 1; }";
    project.put("app/src/main.cavo", main);
    let changed = trace(&project.call("check", "", &[]), 0);
    assert!(
        changed.contains("package lib hit") && changed.contains("package app checked"),
        "{changed}"
    );
    project.put(
        "lib/src/lib.cavo",
        "module math; @effects() @bounded pub bool value() { return true; }",
    );
    let invalid = trace(&project.call("check", "", &[]), 1);
    assert!(
        !invalid.contains("whole-graph check hit") && invalid.contains("error"),
        "{invalid}"
    );
}

const BUNDLED_DB_APP: &str = r#"
    module app;
    import std::db;
    Result<i32, db::DbError> run() {
        auto store = db::Database::new()?;
        store.put("key", "value")?;
        auto observed = store.transact([&store](&mut db::Transaction tx) -> Result<bool, db::DbError> @effects(db::ScanFull) {
            return Result::Ok(match (store.current()) {
                Option::Some(context) => context.transaction == tx.id() && context.snapshot == tx.snapshot(),
                Option::None => false,
            });
        })?;
        if (!observed || store.current().is_some()) { return Result::Ok(3); }
        auto rows = store.scan("key", 1)?;
        if (rows.len() != 1) { return Result::Ok(1); }
        auto value = store.get_bytes(std::str::as_bytes("key"))?;
        match (move value) {
            Option::Some(bytes) => {
                if (slice::eq_bytes(bytes.as_slice(), std::str::as_bytes("value"))) {
                    auto offset = sync::Mutex::new(40)?;
                    auto guard = offset.lock();
                    u64 version = store.version();
                    return Result::Ok(*guard.get() + version as i32);
                }
            },
            Option::None => {},
        };
        return Result::Ok(1);
    }
    i32 main() { return match (run()) { Result::Ok(value) => value, _ => 2 }; }
"#;

#[test]
fn root_body_edits_rebuild_only_the_selected_function_and_instances() {
    let project = Project::new();
    let app = "app/src/main.cavo";
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    let source = r#"module app;
        @effects() @bounded i32 increment() { return 1; }
        @effects() @bounded T first<T: Copy>(T a, T b) { return a; }
        @effects() @bounded T identity<T: Copy>(T value) { return value; }
        @effects() @bounded bool unused() { return true; }
        i32 main() {
            return first::<i32>(40, 42) + increment()
                + if (identity::<bool>(first::<bool>(true, true))) { 0 } else { 100 };
        }"#;
    project.put(app, source);
    let cold = project.call("run", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 41);
    assert!(log.contains("::increment built"), "{log}");
    assert!(!log.contains("fallback"), "{log}");

    let changed = source.replace("return 1;", "return 2;");
    project.put(app, &changed);
    let log = trace(&project.call("run", runtime, &flags), 42);
    assert!(log.contains("native package app hit"), "{log}");
    assert!(log.contains("::increment built"), "{log}");
    assert!(
        log.contains("::first<i32> hit")
            && log.contains("::first<bool> hit")
            && log.contains("::identity<bool> hit"),
        "{log}"
    );
    assert!(
        !log.contains("timing: check app") && !log.contains("fallback"),
        "{log}"
    );

    let changed = changed.replace("return a;", "return b;");
    project.put(app, &changed);
    let log = trace(&project.call("run", runtime, &flags), 44);
    assert!(
        log.contains("native package app hit") && log.contains("::increment hit"),
        "{log}"
    );
    assert!(
        log.contains("::first<i32> built")
            && log.contains("::first<bool> built")
            && log.contains("::identity<bool> hit"),
        "{log}"
    );

    project.put(app, &changed.replace("return true;", "return 7;"));
    let log = trace(&project.call("run", runtime, &flags), 1);
    assert!(log.contains("error[E-"), "{log}");
}

#[test]
fn root_scalar_callee_edits_invalidate_only_the_using_specializations() {
    let project = Project::new();
    let app = "app/src/main.cavo";
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    let source = r#"module app;
        @effects() @bounded T select<T: Copy>(T x, T y) { return x; }
        @effects() @bounded T pass<T: Copy>(T x, T y) { return select::<T>(x, y); }
        @effects() @bounded i32 helper(i32 x) { return pass(x, 9); }
        @effects() @bounded bool unchanged() { return true; }
        i32 main() { return helper(7) + if (unchanged()) { 0 } else { 100 }; }
    "#;
    project.put(app, source);
    let cold = project.call("run", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 7);
    assert!(
        log.contains("::helper built") && !log.contains("fallback"),
        "{log}"
    );

    let edited = source.replace("return x;", "return y;");
    project.put(app, &edited);
    let log = trace(&project.call("run", runtime, &flags), 9);
    assert!(
        log.contains("native package app hit")
            && log.contains("::helper built")
            && log.contains("::unchanged hit")
            && log.contains("timing: mono ")
            && !log.contains("timing: check app")
            && !log.contains("fallback"),
        "{log}"
    );

    project.put(app, &edited.replace("return y;", "return missing();"));
    let log = trace(&project.call("build", runtime, &flags), 1);
    assert!(log.contains("error[E-"), "{log}");
}

#[test]
fn format_text_only_root_edits_reuse_checked_executable_code() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    let app = "app/src/main.cavo";
    let source = r#"module app;
        i32 main() {
            i32 count = 41;
            auto result = io::println(f"first {count}!");
            return if (result.is_ok()) { 0 } else { 1 };
        }"#;
    project.put(app, source);
    let cold = project.call("run", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 0);
    assert!(log.contains("object root-format-text built"), "{log}");
    assert!(String::from_utf8_lossy(&cold.stdout).contains("first 41!"));

    let changed = source.replace("first ", r"새 {{텍스트}}\t");
    project.put(app, &changed);
    let edited = project.call("run", runtime, &flags);
    let log = trace(&edited, 0);
    assert!(log.contains("native package app hit"), "{log}");
    assert!(log.contains("object root-format-text built"), "{log}");
    assert!(
        !log.contains("timing: check app") && !log.contains("fallback"),
        "{log}"
    );
    assert!(String::from_utf8_lossy(&edited.stdout).contains("새 {텍스트}\t41!"));

    project.put(app, &changed.replace("41", "42"));
    let edited = project.call("run", runtime, &flags);
    let log = trace(&edited, 0);
    assert!(log.contains("native package app checked"), "{log}");
    assert!(log.contains("object root-format-text hit"), "{log}");
    assert!(String::from_utf8_lossy(&edited.stdout).contains("새 {텍스트}\t42!"));
}

#[test]
fn bundled_database_interface_and_object_survive_root_edits() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    let app = "app/src/main.cavo";
    project.put(app, BUNDLED_DB_APP);
    let cold = project.call("run", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 41);
    assert!(
        log.contains("timing: stdlib core-built") && log.contains("timing: stdlib db-built"),
        "{log}"
    );
    assert!(!log.contains("fallback"), "{log}");
    let cache = project.0.join("app/target/cavo");
    let interface = cache.join("incremental/stdlib-db.cavi");
    let object = cache.join("deps/llam-release-stdlib-db.o");
    let core = cache.join("deps/llam-release-stdlib-core.o");
    let core_interface = cache.join("incremental/stdlib-core.cavi");
    let core_modified = fs::metadata(&core).unwrap().modified().unwrap();
    assert!(core_interface.exists());
    let original = fs::read(&interface).unwrap();
    assert_bundled_transaction_methods(&original);
    let modified = fs::metadata(&object).unwrap().modified().unwrap();

    let source = BUNDLED_DB_APP.replace("new(40)", "new(41)");
    project.put(app, &source);
    let check = trace(&project.call("check", "", &[]), 0);
    assert!(check.contains("stdlib-db interface hit"), "{check}");
    let log = trace(&project.call("run", runtime, &flags), 42);
    assert!(
        log.contains("timing: stdlib core-hit") && log.contains("timing: stdlib db-hit"),
        "{log}"
    );
    assert!(log.contains("native package lib hit"), "{log}");
    assert!(log.contains("object stdlib-db hit"), "{log}");
    assert!(!log.contains("fallback"), "{log}");
    assert_eq!(fs::read(&interface).unwrap(), original);
    assert_eq!(fs::metadata(&object).unwrap().modified().unwrap(), modified);

    let mut damaged = original.clone();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&interface, damaged).unwrap();
    project.put(app, &format!("{source}\n// force a fresh cache lookup\n"));
    let log = trace(&project.call("run", runtime, &flags), 42);
    assert!(log.contains("timing: stdlib db-built"), "{log}");
    assert_eq!(fs::read(&interface).unwrap(), original);
    assert_eq!(
        fs::metadata(&core).unwrap().modified().unwrap(),
        core_modified
    );
    verify_prebuilt_consumer(&cache);
    verify_prebuilt_source_checks(&cache);
    verify_profile_isolation(&cache);
    trace(&project.clean(), 0);
    assert!(!interface.exists() && !object.exists() && !core_interface.exists() && !core.exists());
}

fn assert_bundled_transaction_methods(interface: &[u8]) {
    use cavo_compiler::stdlib::{IMPORTED, SOURCES};
    let (index, &(_, _, source)) = IMPORTED
        .iter()
        .enumerate()
        .find(|(_, (_, path, _))| *path == "<std/db/transaction.cavo>")
        .unwrap();
    let file = ((SOURCES.len() + index) as u32).to_le_bytes();
    // An ordinary file tag denotes an SDK definition. An image entry has
    // its high bit set and a checked-file marker has no source offset.
    let (entries, tail) = interface[72..].as_chunks::<8>();
    assert!(tail.is_empty());
    let methods: Vec<_> = entries
        .iter()
        .filter(|entry| entry[..4] == file)
        .filter_map(|entry| {
            source.get(u32::from_le_bytes(entry[4..].try_into().unwrap()) as usize..)
        })
        .collect();
    for method in ["with_layout(", "current("] {
        assert!(
            methods.iter().any(|source| source.starts_with(method)),
            "expected SDK definition of Database::{method}"
        );
    }
}

// Only the dependency names std::db. The formatted text puts the executable
// on the split-root path, and its status observes the actual database value.
fn verify_prebuilt_consumer(cache: &Path) {
    let project = Project::new();
    let library = BUNDLED_DB_APP
        .replace("module app;", "module math;")
        .replace("i32 main()", "@effects(db::ScanFull) pub i32 value()");
    project.put("lib/src/lib.cavo", &library);
    let app = r#"module app; import dep::math;
        i32 main() { i32 value = math::value();
            auto result = io::println(f"db {value}"); return if (result.is_ok()) { value } else { 3 }; }"#;
    project.put("app/src/main.cavo", app);
    let result = project.call_with_std("run", "--runtime=llam", &["-O2"], Some(cache));
    let log = trace(&result, 41);
    for name in ["core", "db"] {
        assert!(
            log.contains(&format!("timing: stdlib {name}-imported")),
            "{log}"
        );
        assert!(
            !log.contains(&format!("timing: check stdlib-{name}")),
            "{log}"
        );
    }
    assert!(
        log.contains("object root-format-text built") && !log.contains("fallback"),
        "{log}"
    );
    assert!(String::from_utf8_lossy(&result.stdout).contains("db 41"));
    project.put(
        "app/src/main.cavo",
        &app.replace("db {value}", "version {value}"),
    );
    let result = project.call("run", "--runtime=llam", &["-O2"]);
    let log = trace(&result, 41);
    assert!(
        log.contains("native package app hit") && log.contains("timing: stdlib db-hit"),
        "{log}"
    );
    assert!(String::from_utf8_lossy(&result.stdout).contains("version 41"));
    trace(&project.clean(), 0);
    assert!(cache.join("deps/llam-release-stdlib-db.o").exists());

    verify_damaged_prebuilt(&project, cache);
    project.put(
        "app/src/main.cavo",
        &format!("{app}\n&i32 unused() {{ i32 local = 1; return &local; }}"),
    );
    let log = trace(&project.call("check", "", &[]), 1);
    assert!(log.contains("E-BORROW-RETURN"), "{log}");
}

fn verify_prebuilt_source_checks(cache: &Path) {
    let project = Project::new();
    let app = "app/src/main.cavo";
    project.put(app, BUNDLED_DB_APP);
    let result = source_only_command(&project)
        .env("CAVO_PREBUILT_STD", cache)
        .output()
        .unwrap();
    let source_log = trace(&result, 0);
    assert_source_interfaces(&source_log);

    let sdk = project.0.join("source-sdk");
    let installed = install_source_interfaces(cache, &sdk);
    let check_installed = || {
        source_only_command(&project)
            .env("CAVO_LLAM_SDK", &sdk)
            .output()
            .unwrap()
    };
    let changed = BUNDLED_DB_APP.replace("new(40)", "new(41)");
    project.put(app, &changed);
    let installed_log = trace(&check_installed(), 0);
    assert_source_interfaces(&installed_log);

    let database = installed.join("stdlib-db.cavi");
    let mut damaged = fs::read(&database).unwrap();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&database, damaged).unwrap();
    project.put(app, &format!("{changed}\n// force a new source receipt\n"));
    let fallback = trace(&check_installed(), 0);
    assert!(
        fallback.contains("stdlib-core source interface imported"),
        "{fallback}"
    );
    assert!(
        !fallback.contains("stdlib-db source interface imported"),
        "{fallback}"
    );

    let consumer = project.0.join("app/target/cavo");
    assert!(!consumer.join("deps").exists());
    assert!(!consumer.join("incremental/stdlib-core.cavi").exists());
    assert!(!consumer.join("incremental/stdlib-db.cavi").exists());
}

fn assert_source_interfaces(log: &str) {
    for name in ["core", "db"] {
        assert!(
            log.contains(&format!("stdlib-{name} source interface imported")),
            "{log}"
        );
    }
}

fn install_source_interfaces(cache: &Path, sdk: &Path) -> PathBuf {
    let interfaces = cache.join("incremental");
    let core = fs::read(interfaces.join("stdlib-core.cavi")).unwrap();
    let revision = cavo_compiler::external::Digest(core[8..40].try_into().unwrap()).to_string();
    let revision = revision.strip_prefix("sha256:").unwrap();
    let destination = sdk
        .join("lib/cavo/std")
        .join(revision)
        .join("0".repeat(64))
        .join("incremental");
    fs::create_dir_all(&destination).unwrap();
    for name in ["stdlib-core.cavi", "stdlib-db.cavi"] {
        fs::copy(interfaces.join(name), destination.join(name)).unwrap();
    }
    destination
}

fn verify_damaged_prebuilt(project: &Project, cache: &Path) {
    // Damage an object with a valid interface and action. Rebuild that unit
    // from embedded source while still importing the independent core.
    let donor = cache.join("deps/llam-release-stdlib-db.o");
    let mut bytes = fs::read(&donor).unwrap();
    bytes[0] ^= 1;
    fs::write(&donor, &bytes).unwrap();
    let result = project.call_with_std("run", "--runtime=llam", &["-O2"], Some(cache));
    let log = trace(&result, 41);
    assert!(
        log.contains("timing: stdlib core-imported") && log.contains("timing: stdlib db-built"),
        "{log}"
    );
    assert_eq!(fs::read(&donor).unwrap(), bytes);
    bytes[0] ^= 1;
    fs::write(donor, bytes).unwrap();
}

// A release action copied under a debug filename is still a release action.
fn verify_profile_isolation(cache: &Path) {
    let project = Project::new();
    project.put(
        "app/src/main.cavo",
        r#"module app;
        i32 main() { return std::str::len("Cavo") as i32; }"#,
    );
    for ext in ["action", "meta", "o"] {
        fs::copy(
            cache.join(format!("deps/llam-release-stdlib-core.{ext}")),
            cache.join(format!("deps/llam-debug-stdlib-core.{ext}")),
        )
        .unwrap();
    }
    let log = trace(
        &project.call_with_std("run", "--runtime=llam", &["-O0"], Some(cache)),
        4,
    );
    assert!(
        log.contains("timing: stdlib core-built") && !log.contains("timing: stdlib db-"),
        "{log}"
    );
}

fn bundled_app_source(expected: i32) -> String {
    format!(
        r#"module app;
import std::json;
import std::regex;
import std::url;

@effects(*)
Result<i32, json::Error> parse_count() {{
    auto builder = json::Builder::new();
    if (builder.begin_object(none).is_err()
        || builder.add(some("n"), json::Scalar::I64({expected})).is_err()
        || builder.end().is_err())
    {{
        return Result::Ok(0);
    }}
    auto built = match ((move builder).finish()) {{
        Result::Ok(d) => move d,
        Result::Err(_) => {{ return Result::Ok(0); }},
    }};
    auto encoded = json::encode(&built)?;
    auto doc = json::parse(encoded.as_slice())?;
    i64 n = match (doc.root().get("n")) {{
        Option::Some(v) => match (v.as_i64()) {{ Option::Some(x) => x, Option::None => 0 }},
        Option::None => 0,
    }};
    auto re = match (regex::compile("^[a-z]+$")) {{
        Result::Ok(r) => move r,
        Result::Err(_) => {{ return Result::Ok(0); }},
    }};
    bool matched = match (re.is_match("items")) {{
        Result::Ok(found) => found,
        Result::Err(_) => false,
    }};
    auto parsed = match (url::parse("https://example.com/items")) {{
        Result::Ok(u) => move u,
        Result::Err(_) => {{ return Result::Ok(0); }},
    }};
    bool scheme_ok = match (parsed.scheme()) {{
        Option::Some(s) => std::str::len(s) == 5,
        Option::None => false,
    }};
    return Result::Ok(if (matched && scheme_ok) {{ n as i32 }} else {{ 0 }});
}}

@effects(*)
i32 main() {{
    return match (parse_count()) {{
        Result::Ok(code) => code,
        Result::Err(_) => 1,
    }};
}}"#
    )
}

#[test]
fn bundled_app_interface_and_object_survive_root_edits() {
    let project = Project::new();
    let app = "app/src/main.cavo";
    project.put(app, &bundled_app_source(41));
    let cold = project.call("run", "--runtime=llam", &["-O2"]);
    if missing_native(&cold) {
        return;
    }
    let log = trace(&cold, 41);
    assert!(
        log.contains("timing: stdlib core-built") && log.contains("timing: stdlib app-built"),
        "{log}"
    );
    assert!(!log.contains("fallback"), "{log}");
    let cache = project.0.join("app/target/cavo");
    let interface = cache.join("incremental/stdlib-app.cavi");
    let object = cache.join("deps/llam-release-stdlib-app.o");
    let modified = fs::metadata(&object).unwrap().modified().unwrap();

    project.put(app, &bundled_app_source(42));
    let check = trace(&project.call("check", "", &[]), 0);
    assert!(check.contains("stdlib-app interface hit"), "{check}");
    let log = trace(&project.call("run", "--runtime=llam", &["-O2"]), 42);
    assert!(
        log.contains("timing: stdlib core-hit") && log.contains("timing: stdlib app-hit"),
        "{log}"
    );
    assert!(log.contains("object stdlib-app hit"), "{log}");
    assert!(!log.contains("fallback"), "{log}");
    assert_eq!(fs::metadata(&object).unwrap().modified().unwrap(), modified);
    trace(&project.clean(), 0);
    assert!(!interface.exists() && !object.exists());
}

// Build the second cavoite from the same Rust sources, with only
// fixtures/std_generic_handlers.patch applied to its bundled standard library.
#[test]
#[ignore = "requires CAVO_TEST_EDITED_STD_CAVOITE built with fixtures/std_generic_handlers.patch"]
fn standard_generic_edit_rechecks_only_its_handler() {
    let edited = PathBuf::from(
        std::env::var_os("CAVO_TEST_EDITED_STD_CAVOITE").expect("path to the edited cavoite"),
    );
    let project = Project::new();
    project.put(
        "app/Cavo.toml",
        "[package]\nname = \"std_generic_handlers\"\nversion = \"0.1.0\"\n",
    );
    project.put(
        "app/src/main.cavo",
        include_str!("fixtures/std_generic_handlers.cavo"),
    );
    let runtime = "--runtime=llam";
    let cold = trace(&project.call("run", runtime, &["-O2"]), 31);
    assert!(
        cold.contains("root function handle_stream built")
            && cold.contains("root function handle_independent built")
            && cold.contains("admission verified"),
        "{cold}"
    );
    let slot = native_body_inputs(&cold)
        .position(|name| name == "handle_independent")
        .expect("independent handler slot");
    let object_suffix = format!("-fn-{slot}.o");
    let independent = find_cache(&project.0.join("app/target/cavo/deps"), |name| {
        name.ends_with(&object_suffix)
    });
    let original = cached_unit_files(&independent);

    let rebuilt = trace(
        &project.call_compiler(&edited, "run", runtime, &["-O2"], None),
        37,
    );
    let dirty_handlers: Vec<_> = native_body_inputs(&rebuilt)
        .filter(|&name| name != "main")
        .collect();
    assert_eq!(dirty_handlers, ["handle_stream"], "{rebuilt}");
    let hit_suffix = format!("-fn-{slot} hit");
    assert!(
        rebuilt.contains("timing: mono handle_stream ")
            && rebuilt.contains("timing: ir handle_stream ")
            && rebuilt.lines().any(|line| line.ends_with(&hit_suffix))
            && rebuilt.contains("admission verified")
            && !rebuilt.contains("scope retry")
            && !rebuilt.contains("source fallback"),
        "{rebuilt}"
    );
    assert_eq!(cached_unit_files(&independent), original);
    eprintln!(
        "Cold units {:?}, dirty handlers {:?}, reused object slot {slot}, exit 31 -> 37",
        native_body_inputs(&cold).collect::<Vec<_>>(),
        dirty_handlers,
    );
}

fn native_body_inputs(trace: &str) -> impl Iterator<Item = &str> {
    trace
        .lines()
        .filter_map(|line| line.strip_prefix("cavo cache: native body inputs "))
        .flat_map(str::split_ascii_whitespace)
}

fn cached_unit_files(path: &Path) -> [(Vec<u8>, std::time::SystemTime); 3] {
    ["o", "meta", "action"].map(|extension| {
        let path = path.with_extension(extension);
        (
            fs::read(&path).unwrap(),
            fs::metadata(path).unwrap().modified().unwrap(),
        )
    })
}

#[test]
fn clean_removes_owned_and_stale_native_caches() {
    let project = Project::new();
    let install = |name| {
        project.put("lib/src/lib.cavo", &format!(
            "module math; @effects() @bounded pub T {name}<T: Copy>(T value) {{ return value; }}"
        ));
        project.put(
            "app/src/main.cavo",
            &format!(
                "module app; import dep::math; i32 main() {{ return math::{name}::<i32>(7); }}"
            ),
        );
    };
    let runtime = "--runtime=none";
    install("before");
    let first = project.call("run", runtime, &["-O2"]);
    if missing_native(&first) {
        return;
    }
    trace(&first, 7);
    let root = project.0.join("app/target/cavo");
    let deps = root.join("deps");
    let old = find_cache(&deps, |name| {
        name.contains("__cavo_inst_") && name.ends_with(".o")
    });
    let receipt = old.with_extension("meta");
    let action = old.with_extension("action");
    install("after");
    trace(&project.call("run", runtime, &["-O2"]), 7);
    assert!(old.exists() && receipt.exists() && action.exists());
    let orphan = deps.join("none-release-orphan.meta");
    fs::copy(&receipt, &orphan).unwrap();

    let manual = deps.join("user.o");
    fs::write(&manual, "user artifact").unwrap();
    let managed = find_cache(&deps, |name| {
        name.contains("__cavo_inst_") && name.ends_with(".o") && old.file_name().unwrap() != name
    });
    let bytes = fs::read(&managed).unwrap();
    fs::write(&managed, [bytes.as_slice(), b"modified"].concat()).unwrap();
    let log = trace(&project.clean(), 1);
    assert!(log.contains("modified cache object"), "{log}");
    assert!(!old.exists() && !receipt.exists() && !action.exists() && !orphan.exists());
    assert!(!root.join("incremental").exists());
    assert!(managed.exists() && managed.with_extension("meta").exists());
    assert_eq!(fs::read(&manual).unwrap(), b"user artifact");

    fs::write(&managed, bytes).unwrap();
    let cleaned = project.clean();
    trace(&cleaned, 0);
    assert!(String::from_utf8_lossy(&cleaned.stdout).contains("owned cache file(s)"));
    assert!(!managed.exists() && !managed.with_extension("meta").exists() && manual.exists());
}

#[cfg(unix)]
#[test]
fn clean_preserves_linked_cache_paths() {
    use std::os::unix::fs::symlink;
    let project = Project::new();
    let target = project.0.join("app/target/cavo");
    let outside = project.0.join("unowned");
    fs::create_dir_all(&target).unwrap();
    fs::create_dir(&outside).unwrap();
    let mut standard = vec![0; 40];
    standard[..8].copy_from_slice(b"CAVOSTD1");
    fs::write(outside.join("stdlib.check"), &standard).unwrap();
    symlink(&outside, target.join("incremental")).unwrap();
    let log = trace(&project.clean(), 1);
    assert!(
        log.contains("cache must be an ordinary project directory"),
        "{log}"
    );
    assert_eq!(fs::read(outside.join("stdlib.check")).unwrap(), standard);
}

fn find_cache(directory: &Path, selected: impl Fn(&str) -> bool) -> PathBuf {
    fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| selected(path.file_name().unwrap().to_str().unwrap()))
        .expect("built cache entry")
}

fn generic_library(value: i32, dormant: i32) -> String {
    format!(
        "module math;\n\
         @effects() @bounded pub T identity<T: Copy>(T value) {{ return value; }}\n\
         @effects() @bounded pub i32 fixed<T: Copy>(T value) {{ return {value}; }}\n\
         @effects() @bounded pub i32 dormant<T: Copy>(T value) {{ return {dormant}; }}\n"
    )
}

#[test]
fn native_generic_rebuild_scope() {
    let project = Project::new();
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    project.put("app/src/main.cavo",
        "module app; import dep::math; i32 main() { if (math::identity::<bool>(true)) { return math::fixed::<i32>(1) + math::identity::<i32>(3); } return 1; }");
    project.put("lib/src/lib.cavo", &generic_library(7, 29));
    let first = project.call("build", runtime, &flags);
    if missing_native(&first) {
        return;
    }
    let log = trace(&first, 0);
    assert!(
        log.contains("::fixed<i32> built")
            && log.contains("::identity<bool> built")
            && log.contains("::identity<i32> built"),
        "{log}"
    );

    project.put("lib/src/lib.cavo", &generic_library(9, 29));
    let log = trace(&project.call("run", runtime, &flags), 12);
    assert!(
        log.contains("native package lib checked") && log.contains("native package app hit"),
        "{log}"
    );
    assert!(
        log.contains("::fixed<i32> built")
            && log.contains("::identity<bool> hit")
            && log.contains("::identity<i32> hit"),
        "{log}"
    );
    assert!(
        !log.contains("timing: mono app") && !log.contains("dormant<"),
        "{log}"
    );

    project.put("lib/src/lib.cavo", &generic_library(9, 31));
    let log = trace(&project.call("run", runtime, &flags), 12);
    assert!(
        log.contains("native package app hit") && log.contains("::fixed<i32> hit"),
        "{log}"
    );
    assert!(
        log.contains("timing: link hit") && log.contains("timing: admission hit"),
        "{log}"
    );
    assert!(!log.contains("fallback"), "{log}");

    project.put(
        "lib/src/lib.cavo",
        &(generic_library(9, 31) + "@effects() @bounded pub i32 unrelated() { return 22; }"),
    );
    let log = trace(&project.call("run", runtime, &flags), 12);
    assert!(
        log.contains("native package app checked") && log.contains("::fixed<i32> hit"),
        "{log}"
    );
    assert!(
        log.contains("::identity<bool> hit") && log.contains("::identity<i32> hit"),
        "{log}"
    );
}

#[test]
fn native_incremental_timings() {
    let project = Project::new();
    let first = project.call("build", "--runtime=llam", &["--no-std", "-O2"]);
    if missing_native(&first) {
        return;
    }
    let log = trace(&first, 0);
    for phase in [
        "prepare",
        "interface",
        "check",
        "mono",
        "ir",
        "object-precheck",
        "objects",
        "link-inputs",
        "link",
        "admission",
    ] {
        let prefix = format!("cavo timing: {phase} ");
        let line = log
            .lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing {phase}\n{log}"));
        let parts: Vec<_> = line.split_whitespace().collect();
        let elapsed = parts[parts.len() - 2].parse::<f64>().unwrap();
        assert!(elapsed.is_finite() && elapsed >= 0.0, "{line}");
        println!("{line}");
    }
}

#[test]
fn corrupt_cavi_and_object_force_a_checked_native_rebuild() {
    let project = Project::new();
    let runtime = "--runtime=none";
    let flags = ["--no-std", "-O2"];
    let first = project.call("build", runtime, &flags);
    if missing_native(&first) {
        return;
    }
    trace(&first, 0);
    let graph =
        cavo_compiler::packages::resolve(&project.0.join("app/Cavo.toml"), false, true).unwrap();
    let library = &graph.packages[0].namespace;
    let root = project.0.join("app/target/cavo");
    fs::write(
        root.join(format!("incremental/{library}.cavi")),
        b"CAVI\x01",
    )
    .unwrap();
    fs::write(
        root.join(format!("deps/none-release-{library}.o")),
        b"corrupt",
    )
    .unwrap();
    project.put(
        "app/src/main.cavo",
        "module app; import dep::math; i32 main() { return math::value(); }",
    );
    let log = trace(&project.call("run", runtime, &flags), 7);
    assert!(
        log.contains("native package lib checked")
            && log.contains(&format!("object {library} built")),
        "{log}"
    );
}

#[test]
fn explicit_output_uses_incremental_cache_and_stays_unowned_on_clean() {
    let project = Project::new();
    let explicit = project.0.join("app/target/custom-out");
    let explicit_arg = explicit.to_str().unwrap();
    let first = project.call("build", "--runtime=none", &["--no-std", "-o", explicit_arg]);
    if missing_native(&first) {
        return;
    }
    trace(&first, 0);
    assert!(explicit.exists());
    assert_eq!(Command::new(&explicit).status().unwrap().code(), Some(7));
    let mtime = fs::metadata(&explicit).unwrap().modified().unwrap();

    let warm = project.call("build", "--runtime=none", &["--no-std", "-o", explicit_arg]);
    let warm_log = trace(&warm, 0);
    assert!(
        warm_log.contains("executable hit") && !warm_log.contains("object"),
        "{warm_log}"
    );
    assert_eq!(fs::metadata(&explicit).unwrap().modified().unwrap(), mtime);

    fs::remove_file(&explicit).unwrap();
    let restored = project.call("build", "--runtime=none", &["--no-std", "-o", explicit_arg]);
    let restored_log = trace(&restored, 0);
    assert!(restored_log.contains("executable hit"), "{restored_log}");
    assert_eq!(Command::new(&explicit).status().unwrap().code(), Some(7));

    trace(&project.clean(), 0);
    assert!(explicit.exists());
}

#[test]
fn managed_o2_split_cgu_keeps_impl_methods_cached_without_fallback() {
    let project = Project::new();
    project.put(
        "lib/src/lib.cavo",
        r#"
module math;
pub struct Counter { pub i32 base; }
impl Counter {
    @effects(bounded, pure) pub i32 first(&self) { return self.base ^ 3; }
    @effects(bounded, pure) pub i32 second(&self) { return self.base ^ 5; }
}
@effects(bounded, pure) pub i32 seed() { return 1; }
"#,
    );
    let app_source = |prefix: &str, base: i32| {
        format!(
            r#"
module app;
import dep::math;
{prefix}
i32 choose(i32 flag, &math::Counter counter) {{
    if (flag > 0) {{ return counter.first(); }}
    return counter.second();
}}
i32 main() {{
    math::Counter c = math::Counter {{ base: {base} }};
    return choose(math::seed(), &c);
}}
"#
        )
    };
    project.put("app/src/main.cavo", &app_source("", 4));
    let flags = ["--no-std", "-O2"];
    let first = project.call("build", "--runtime=llam", &flags);
    if missing_native(&first) {
        return;
    }
    let cold_log = trace(&first, 0);
    assert!(
        !cold_log.contains("whole-module fallback"),
        "expected split CGUs to pass -O2 managed qualification:\n{cold_log}"
    );
    let graph =
        cavo_compiler::packages::resolve(&project.0.join("app/Cavo.toml"), false, true).unwrap();
    let library = &graph.packages[0].namespace;
    let app = &graph.packages[graph.root].namespace;
    assert!(
        cold_log.contains(&format!("object {library} built"))
            && cold_log.contains(&format!("object {app} built")),
        "{cold_log}"
    );

    // Shifting DefIds in `app` must keep `lib`'s impl-method CGU cached.
    project.put(
        "app/src/main.cavo",
        &app_source("i32 shift_ids() { return 11; }", 6),
    );
    let edited = project.call("run", "--runtime=llam", &flags);
    let edit_log = trace(&edited, 5);
    assert!(
        !edit_log.contains("whole-module fallback"),
        "unexpected fallback on edit:\n{edit_log}"
    );
    assert!(
        edit_log.contains(&format!("object {library} hit"))
            && edit_log.contains(&format!("object {app} built")),
        "{edit_log}"
    );
}

#[test]
fn separate_native_impl_and_trait_methods_cut_off_without_fallback() {
    let project = Project::new();
    let lib_source = |mask: i32, extra: &str| {
        format!(
            r#"
module math;
pub struct Counter {{ pub i32 base; }}
pub trait Measure {{
    @effects() @bounded i32 measure(&self);
}}
impl Counter {{
    @effects() @bounded i32 helper(&self) {{ return self.base ^ {mask}; }}
    {extra}
    @effects() @bounded pub i32 total(&self) {{ return self.helper(); }}
}}
impl Measure for Counter {{
    @effects() @bounded i32 measure(&self) {{ return self.base ^ 1; }}
}}
"#
        )
    };
    project.put("lib/src/lib.cavo", &lib_source(2, ""));
    project.put(
        "app/src/main.cavo",
        r#"
module app;
import dep::math;
i32 main() {
    math::Counter c = math::Counter { base: 4 };
    return c.total() + c.measure();
}
"#,
    );
    let flags = ["--no-std", "-O2"];
    let first = project.call("run", "--runtime=llam", &flags);
    if missing_native(&first) {
        return;
    }
    let cold_log = trace(&first, 11);
    assert!(
        !cold_log.contains("separate native fallback")
            && !cold_log.contains("whole-module fallback"),
        "{cold_log}"
    );
    let graph =
        cavo_compiler::packages::resolve(&project.0.join("app/Cavo.toml"), false, true).unwrap();
    let library = &graph.packages[0].namespace;
    let app = &graph.packages[graph.root].namespace;
    assert!(
        cold_log.contains(&format!("object {library} built"))
            && cold_log.contains(&format!("object {app} built")),
        "{cold_log}"
    );

    // Editing a private inherent helper and shifting DefIds must trigger early cutoff.
    project.put(
        "lib/src/lib.cavo",
        &lib_source(
            3,
            "@effects() @bounded i32 unused_shift(&self) { return self.base ^ 9; }",
        ),
    );
    let edit_log = trace(&project.call("run", "--runtime=llam", &flags), 12);
    assert!(!edit_log.contains("fallback"), "{edit_log}");
    assert!(
        edit_log.contains(&format!("object {library} built"))
            && edit_log.contains("native package app hit")
            && edit_log.contains(&format!("object {app} hit")),
        "{edit_log}"
    );
}

#[test]
fn separate_native_derive_finishes_and_drop_across_packages() {
    let project = Project::new();
    let lib_source = |bonus: i32| {
        format!(
            r#"
module math;
@derive(Debug)
pub struct Point {{ pub i32 x; }}

@must_finish
pub struct Ticket {{ i32 code; }}

impl Drop for Ticket {{
    @effects() @bounded
    void drop(&mut self) {{}}
}}

impl Ticket {{
    @effects(*)
    pub Self open(i32 code) {{ return Self {{ code }}; }}

    @finishes @effects(*)
    pub i32 commit(move self) {{ return self.code + {bonus}; }}
}}
"#
        )
    };
    project.put("lib/src/lib.cavo", &lib_source(0));
    project.put(
        "app/src/main.cavo",
        r#"
module app;
import std::fmt;
import dep::math;

i32 main() {
    auto p = math::Point { x: 4 };
    auto formatted = fmt::try_format::<64>(f"{p:?}");
    auto ticket = math::Ticket::open(13);
    i32 code = ticket.commit();
    return if (formatted.is_ok()) { code } else { 1 };
}
"#,
    );
    let flags = ["-O2"];
    let first = project.call("run", "--runtime=llam", &flags);
    if missing_native(&first) {
        return;
    }
    let cold_log = trace(&first, 13);
    assert!(
        !cold_log.contains("separate native fallback")
            && !cold_log.contains("whole-module fallback"),
        "{cold_log}"
    );
    let graph =
        cavo_compiler::packages::resolve(&project.0.join("app/Cavo.toml"), false, true).unwrap();
    let library = &graph.packages[0].namespace;
    let app = &graph.packages[graph.root].namespace;
    assert!(
        cold_log.contains(&format!("object {library} built"))
            && cold_log.contains(&format!("object {app} built")),
        "{cold_log}"
    );

    project.put("lib/src/lib.cavo", &lib_source(4));
    let edit_log = trace(&project.call("run", "--runtime=llam", &flags), 17);
    assert!(!edit_log.contains("fallback"), "{edit_log}");
    assert!(
        edit_log.contains(&format!("object {library} built"))
            && edit_log.contains("native package app hit")
            && edit_log.contains(&format!("object {app} hit")),
        "{edit_log}"
    );
}

#[test]
fn library_function_value_falls_back_cleanly_to_split_cgu() {
    let project = Project::new();
    project.put(
        "lib/src/lib.cavo",
        r#"
module math;
@effects() @bounded i32 inc(i32 x) { return x ^ 3; }
@effects() @bounded pub i32 apply_inc(i32 x) {
    fn(i32) -> i32 @effects() @bounded f = inc;
    return f(x);
}

"#,
    );
    project.put(
        "app/src/main.cavo",
        r#"
module app;
import dep::math;
i32 main() { return math::apply_inc(9); }
"#,
    );
    let first = project.call("run", "--runtime=llam", &["--no-std", "-O2"]);
    if missing_native(&first) {
        return;
    }
    let log = trace(&first, 10);
    assert!(
        log.contains("separate native fallback") && !log.contains("whole-module fallback"),
        "{log}"
    );
}

fn root_with_dynamic_dispatch(target: &str) -> String {
    use std::fmt::Write;

    let mut source = r#"module app;
        trait Read: Sync + SuspendSafe { i32 read(&self); }
        struct First { i32 value; }
        struct Second { i32 value; }
        impl Read for First { i32 read(&self) { return self.value; } }
        impl Read for Second { i32 read(&self) { return self.value + 2; } }
        i32 invoke(&dyn Read item) { return item.read(); }
    "#
    .to_owned();
    writeln!(
        source,
        "i32 handle() {{ auto item = {target} {{ value: 7 }}; return invoke(&item); }}"
    )
    .unwrap();
    // Keep the input IR above the root partition threshold. Each independent
    // function is an identity at runtime, so the exit status is the dispatch result.
    for i in 0..8 {
        writeln!(source, "i32 keep_{i}(i32 value) {{").unwrap();
        for literal in 1..=32 {
            writeln!(
                source,
                "value = value ^ {literal}; value = value ^ {literal};"
            )
            .unwrap();
        }
        source.push_str("return value; }\n");
    }
    source.push_str("i32 main() { i32 result = handle();\n");
    for i in 0..8 {
        writeln!(source, "result = keep_{i}(result);").unwrap();
    }
    source.push_str("return result; }\n");
    source
}

#[test]
fn root_partition_reuses_objects_when_dynamic_targets_change() {
    let project = Project::new();
    let app = "app/src/main.cavo";
    let runtime = "--runtime=llam";
    let flags = ["-O2"];
    project.put(app, &root_with_dynamic_dispatch("First"));
    let cold = project.call("run", runtime, &flags);
    if missing_native(&cold) {
        return;
    }
    let cold = trace(&cold, 7);
    assert!(
        cold.contains("-body-") && !cold.contains("fallback"),
        "{cold}"
    );

    project.put(app, &root_with_dynamic_dispatch("Second"));
    let edited = trace(&project.call("run", runtime, &flags), 9);
    assert!(
        edited.lines().any(|line| {
            line.starts_with("cavo cache: object ")
                && line.contains("-body-")
                && line.ends_with(" hit")
        }) && edited.contains("admission verified")
            && !edited.contains("fallback"),
        "{edited}"
    );
}

#[test]
fn trait_handler_body_reuses_the_checked_image_and_rechecks_new_calls() {
    let project = Project::new();
    let file = "app/src/main.cavo";
    let source = r#"module app;
        import dep::math;
        struct Counter { i32 value; }
        @must_finish struct Ticket { i32 code; }
        impl Drop for Ticket { @effects() @bounded void drop(&mut self) {} }
        impl Ticket { @finishes i32 close(move self) { return self.code; } }
        trait Read: Sync + SuspendSafe { i32 read(&self); }
        @effects(*) i32 offset(&Counter c) { return c.value + math::value(); }
        @effects(*) i32 response(&Counter c) { return offset(c); }
        @effects(*) i32 negative(&Counter input) { return offset(input); }
        impl Read for Counter { i32 read(&self) {
            if (self.value < 0) { return negative(self); }
            return response(self);
        } }
        i32 invoke(&dyn Read r) { return r.read(); }
        i32 main() { auto c = Counter { value: 4 }; return invoke(&c); }
    "#;
    project.put(file, source);
    let run = || project.call("run", "--runtime=llam", &["-O2"]);
    let cold = run();
    if missing_native(&cold) {
        return;
    }
    let cold = trace(&cold, 11);
    assert!(
        cold.contains("root function response built")
            && cold.contains("root function negative built")
            && !cold.contains("fallback"),
        "{cold}"
    );

    let branch = source.replace(
        "return offset(c);",
        "if (c.value > 0) { return math::value() + 1; } return offset(c);",
    );
    project.put(file, &branch);
    let edited = trace(&run(), 8);
    assert!(
        edited.contains("native package app hit")
            && edited.contains("root function response built")
            && !edited.contains("root function negative built")
            && !edited.contains("timing: mono app ")
            && !edited.contains("fallback"),
        "{edited}"
    );

    project.put(file, &branch.replace("math::value() + 1", "\"wrong type\""));
    let invalid = run();
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("E-"));
    project.put(
        file,
        &source.replace(
            "return offset(c);",
            "auto abandoned = Ticket { code: 1 }; return offset(c);",
        ),
    );
    let unfinished = run();
    assert!(!unfinished.status.success());
    assert!(String::from_utf8_lossy(&unfinished.stderr).contains("E-RESOURCE-FINISH"));
    project.put(
        file,
        &source.replace("c.value + math::value()", "c.value + math::value() + 2"),
    );
    let helper = trace(&run(), 13);
    assert!(
        helper.contains("native package app started") && !helper.contains("fallback"),
        "{helper}"
    );
    project.put(
        file,
        &source
            .replace("return offset(input);", "return input.value;")
            .replace("self.value < 0", "self.value > 0"),
    );
    let image = trace(&run(), 4);
    assert!(
        image.contains("function scope retry") && image.contains("admission verified"),
        "{image}"
    );
}

const SCOPED_CHECK_APP: &str = r#"module app;
    import dep::math;
    struct Counter { i32 value; }
    trait Read: Sync + SuspendSafe { i32 read(&self); }
    @effects(*) i32 offset(&Counter c) { return c.value + math::value(); }
    i32 extra() { return 1; }
    i32 extra_total() { return extra(); }
    @effects(*) i32 response(&Counter c) { return offset(c) + extra_total(); }
    @effects(*) i32 other(&Counter c) { return offset(c); }
    impl Read for Counter { i32 read(&self) {
        if (self.value < 0) { return other(self); }
        return response(self);
    } }
    i32 invoke(&dyn Read r) { return r.read(); }
    i32 main() { auto c = Counter { value: 4 }; return invoke(&c); }
"#;

fn source_only_command(project: &Project) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
    command
        .args(["check", "--offline", "--manifest-path"])
        .arg(project.0.join("app/Cavo.toml"))
        .env_remove("CAVO_NO_INCREMENTAL")
        .env_remove("CAVO_PREBUILT_STD")
        .env("CAVO_CACHE_TRACE", "1")
        .env("CAVO_LLVM_BIN", project.0.join("absent-llvm"))
        .env("CAVO_LLAM_SDK", project.0.join("absent-sdk"));
    command
}

fn source_only_check(project: &Project) -> Output {
    source_only_command(project).output().unwrap()
}

fn coverage_diagnostics(log: &str) -> Vec<&str> {
    log.split("\n\n")
        .filter_map(|block| {
            let start = block.find("warning[W-MIR-")?;
            Some(&block[start..])
        })
        .collect()
}

#[test]
fn source_check_replays_coverage_after_isolated_handler_edits() {
    let project = Project::new();
    project.put(
        "app/Cavo.toml",
        include_str!("../../examples/todo-api/Cavo.toml"),
    );
    project.put(
        "app/src/json_api.cavo",
        include_str!("../../examples/todo-api/src/json_api.cavo"),
    );
    project.put(
        "app/src/store.cavo",
        include_str!("../../examples/todo-api/src/store.cavo"),
    );
    let source = include_str!("../../examples/todo-api/main.cavo");
    project.put("app/main.cavo", source);
    let cold = trace(&source_only_check(&project), 0);
    assert!(cold.contains("check root-support"), "{cold}");
    let coverage = coverage_diagnostics(&cold);
    assert!(!coverage.is_empty(), "{cold}");
    assert!(
        coverage
            .iter()
            .any(|warning| warning.contains("routes.add(\"GET\", \"/todos\"")),
        "{cold}"
    );

    let status = "return send_json(move writer, 200, body.as_slice());";
    let edited = source.replacen(status, &format!("\n\n    {status}"), 1);
    project.put("app/main.cavo", &edited);
    let changed = trace(&source_only_check(&project), 0);
    assert!(
        changed.contains("root function handle_health checked"),
        "{changed}"
    );
    assert!(!changed.contains("check root-support"), "{changed}");
    assert_eq!(
        changed.matches("cavo cache: root function ").count(),
        1,
        "{changed}"
    );
    let updated = coverage_diagnostics(&changed);
    let full = source_only_command(&project)
        .env("CAVO_NO_INCREMENTAL", "1")
        .output()
        .unwrap();
    let full = trace(&full, 0);
    let canonical = coverage_diagnostics(&full);
    assert_eq!(updated.len(), coverage.len(), "{changed}");
    assert!(
        updated.iter().all(|warning| canonical.contains(warning)),
        "{changed}\n{full}"
    );
    let replayed = trace(&source_only_check(&project), 0);
    assert!(replayed.contains("whole-graph check hit"), "{replayed}");
    assert_eq!(coverage_diagnostics(&replayed), updated);
}

#[test]
fn source_check_reports_coverage_gaps_in_dependencies() {
    let project = Project::new();
    project.put(
        "lib/src/lib.cavo",
        r#"module math;
import std::http;
@derive(Copy) enum Endpoint { Health, List }
@effects(*) Result<void, http::Error> configure() {
    auto routes = http::Router::<Endpoint>::new();
    routes.add("GET", "/health", Endpoint::Health)?;
    return routes.add("GET", "/todos", Endpoint::List);
}
@effects(bounded, pure) pub i32 value() { return 7; }
"#,
    );
    let first = trace(&source_only_check(&project), 0);
    assert!(first.contains("package lib requires full check"), "{first}");
    let coverage = coverage_diagnostics(&first);
    let dependency_path = ["lib", "src", "lib.cavo"].join(std::path::MAIN_SEPARATOR_STR);
    assert!(
        coverage
            .iter()
            .any(|warning| warning.contains(&dependency_path)),
        "{first}"
    );
    let cached = trace(&source_only_check(&project), 0);
    assert!(cached.contains("whole-graph check hit"), "{cached}");
    assert_eq!(coverage_diagnostics(&cached), coverage);
}

#[test]
fn source_check_reuses_the_parse_when_the_entry_has_no_native_receipt() {
    let project = Project::new();
    // Calling the handler directly makes `main` eligible for its own native
    // slot. The first source-only check must keep it in the shared image.
    let source = SCOPED_CHECK_APP.replace("return invoke(&c);", "return response(&c);");
    project.put("app/src/main.cavo", &source);
    let log = trace(&source_only_check(&project), 0);
    assert!(log.contains("root function response checked"), "{log}");
    assert!(!log.contains("root function main checked"), "{log}");
    assert_eq!(
        log.matches("cavo timing: plan-syntax app ").count(),
        1,
        "{log}"
    );
}

#[test]
fn standalone_root_check_uses_body_proofs_and_rejects_invalid_edits() {
    let project = Project::new();
    let file = "app/src/main.cavo";
    let source = SCOPED_CHECK_APP.replace(
        "trait Read:",
        "@must_use(\"observe this status\") i32 observed() { return 0; } trait Read:",
    );
    project.put(file, &source);
    let cold = trace(&source_only_check(&project), 0);
    assert!(
        cold.contains("check root-support") && cold.contains("root function response checked"),
        "{cold}"
    );
    let edited = source.replace("offset(c) + extra_total()", "offset(c) + extra_total() + 1");
    project.put(file, &edited);
    let log = trace(&source_only_check(&project), 0);
    assert!(
        log.contains("root function response checked")
            && !log.contains("root function other checked")
            && !log.contains("check root-support"),
        "{log}"
    );
    assert!(!project.0.join("app/target/cavo/deps").exists());

    let dir = project.0.join("app/target/cavo/incremental");
    let receipt = find_cache(&dir, |n| n.ends_with(".functions"));
    let valid = fs::read(&receipt).unwrap();
    let warn = edited.replace("return offset(c) +", "observed(); return offset(c) +");
    project.put(file, &warn);
    for _ in 0..2 {
        let warning = trace(&source_only_check(&project), 0);
        assert!(warning.contains("W-MUST-USE"), "{warning}");
        assert_eq!(fs::read(&receipt).unwrap(), valid);
    }

    let bad = edited.replace("offset(c) + extra_total() + 1", "\"wrong\"");
    project.put(file, &bad);
    let failed = source_only_check(&project);
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("E-TYPE-MISMATCH"));
    project.put(file, &edited.replace("return 1;", "return \"bad scalar\";"));
    assert!(!source_only_check(&project).status.success());

    // A damaged selective receipt cannot grant callers a checked declaration.
    assert_eq!(fs::read(&receipt).unwrap(), valid);
    let mut rec = fs::read(&receipt).unwrap();
    *rec.last_mut().unwrap() ^= 1;
    fs::write(&receipt, rec).unwrap();
    project.put(file, &source);
    let repaired = trace(&source_only_check(&project), 0);
    assert!(repaired.contains("check root-support"), "{repaired}");
    project.put(
        "lib/src/lib.cavo",
        "module math; @effects(bounded, pure) pub bool value() { return true; }",
    );
    assert!(!source_only_check(&project).status.success());
    assert!(project.clean().status.success());
    assert!(!receipt.exists());
}

#[test]
fn standalone_root_check_revalidates_other_frames_when_a_handler_introduces_a_scope() {
    let project = Project::new();
    let file = "app/src/main.cavo";
    let base = SCOPED_CHECK_APP.replace(
        "trait Read:",
        "ptr<i32> unknown(ptr<i32> p) { return p; } trait Read:",
    );
    project.put(file, &base);
    assert!(trace(&source_only_check(&project), 0).contains("root function response checked"));
    let scoped = base.replace(
        "return offset(c) + extra_total();",
        "scope { } return offset(c) + extra_total();",
    );
    project.put(file, &scoped);
    let err = trace(&source_only_check(&project), 1);
    assert!(
        err.contains("E-TASK-LIVE") && err.contains("unknown"),
        "{err}"
    );
}

#[test]
fn standalone_root_check_after_a_build_selects_its_certified_dependency_view() {
    let project = Project::new();
    project.put("app/src/main.cavo", SCOPED_CHECK_APP);
    project.put(
        "lib/src/lib.cavo",
        r#"module math; import std::db;
            pub trait Read: Sync + SuspendSafe { @effects(*) i32 read(&self); }
            @effects(*) pub i32 dispatch(&dyn Read r) { return r.read(); }
            @effects(bounded, pure) pub i32 value() { return 7; }"#,
    );
    let source = trace(&source_only_check(&project), 0);
    assert!(
        source.contains("root function response checked"),
        "{source}"
    );
    let build = project.call("run", "--runtime=llam", &["-O2"]);
    if missing_native(&build) {
        return;
    }
    let built = trace(&build, 12);
    assert!(built.contains("root function response built"), "{built}");
    let dir = project.0.join("app/target/cavo/incremental");
    let source_view = find_cache(&dir, |n| {
        n.starts_with("__cavo_pkg_") && n.ends_with(".cavi") && !n.ends_with(".native.cavi")
    });
    let native_view = source_view.with_extension("native.cavi");
    // Native exports include the dynamic dispatch implementation.
    assert_ne!(
        fs::read(&source_view).unwrap()[69..101],
        fs::read(&native_view).unwrap()[69..101]
    );
    project.put(
        "app/src/main.cavo",
        &SCOPED_CHECK_APP.replace("return offset(c) +", "return 1 + offset(c) +"),
    );
    let edited = trace(&source_only_check(&project), 0);
    assert!(
        edited.contains("root function response checked") && !edited.contains("check root-support"),
        "{edited}"
    );
}

#[test]
fn root_context_reuses_unrelated_bodies_and_keeps_transitive_dependencies() {
    let project = Project::new();
    let file = "app/src/main.cavo";
    project.put(file, SCOPED_CHECK_APP);
    let run = || project.call("run", "--runtime=llam", &["-O2"]);
    let first = run();
    if missing_native(&first) {
        return;
    }
    let initial = trace(&first, 12);
    assert!(
        initial.contains("root function response built")
            && initial.contains("root function other built"),
        "{initial}"
    );

    let main = SCOPED_CHECK_APP.replace("return invoke(&c);", "return invoke(&c) + 1;");
    project.put(file, &main);
    let changed = trace(&run(), 13);
    assert!(
        changed.contains("timing: check app ")
            && !changed.contains("check root-functions")
            && !changed.contains("function scope retry"),
        "{changed}"
    );

    project.put(file, &main.replace("return 1;", "return 3;"));
    let helper = trace(&run(), 15);
    assert!(
        helper.contains("root function response built")
            && !helper.contains("root function other built"),
        "{helper}"
    );

    // A caller may name main. Even dormant call targets must use its new body.
    let entry = SCOPED_CHECK_APP
        .replace(
            "return offset(c) + extra_total();",
            "return offset(c) + main();",
        )
        .replace(
            "auto c = Counter { value: 4 }; return invoke(&c);",
            "return 12;",
        );
    project.put(file, &entry);
    let linked = trace(&run(), 12);
    assert!(linked.contains("root function response built"), "{linked}");
    project.put(file, &entry.replace("return 12;", "return 14;"));
    let inbound = trace(&run(), 14);
    assert!(
        inbound.contains("root function response built")
            && !inbound.contains("root function other built"),
        "{inbound}"
    );
}

#[test]
fn private_file_helper_rebuilds_without_rechecking_its_callers() {
    let project = Project::new();
    let main = SCOPED_CHECK_APP
        .replace("i32 extra() { return 1; }", "")
        .replace("return extra();", "return extra(\"a\");");
    let helper = "module app; @effects(*) i32 extra(&str text) { return 1; }";
    project.put("app/src/main.cavo", &main);
    project.put("app/src/helper.cavo", helper);
    let run = || project.call("run", "--runtime=llam", &["-O2"]);
    let cold = run();
    if missing_native(&cold) {
        return;
    }
    let cold = trace(&cold, 12);
    assert!(cold.contains("root function extra built"), "{cold}");

    project.put(
        "app/src/helper.cavo",
        &helper.replace("return 1", "return 3"),
    );
    let edited = trace(&run(), 14);
    assert!(
        edited.contains("native package app hit")
            && edited.contains("native body inputs extra\n")
            && edited.contains("root function extra built")
            && !edited.contains("timing: mono app ")
            && !edited.contains("scope retry"),
        "{edited}"
    );
    let warm = trace(&run(), 14);
    assert!(!warm.contains("native body inputs"), "{warm}");

    project.put(
        "app/src/helper.cavo",
        &helper.replace("return 1", "return \"invalid\""),
    );
    let invalid = run();
    assert_ne!(invalid.status.code(), Some(14));
    assert!(
        String::from_utf8_lossy(&invalid.stderr).contains("E-"),
        "{invalid:?}"
    );
}

#[test]
fn entry_edits_reuse_the_dispatch_image_and_request_only_new_specializations() {
    let project = Project::new();
    let file = "app/src/main.cavo";
    let base = SCOPED_CHECK_APP.replace("i32 main()", "@effects(*) i32 dispatch()");
    // The broad effect declaration makes peek an image callee.
    let source = format!(
        "{base}
        @effects(*) i32 peek<T: Copy>(T tag) {{ return 0; }}
        i32 main() {{
            auto c = Counter {{ value: 0 }};
            return dispatch() + peek::<bool>(true) + math::fixed::<bool>(true);
        }}"
    );
    let library = format!(
        "{}\n@effects(bounded, pure) pub i32 value() {{ return 7; }}",
        generic_library(3, 81)
    );
    project.put("lib/src/lib.cavo", &library);
    project.put(file, &source);
    let run = || project.call("run", "--runtime=llam", &["-O2"]);
    let first = run();
    if missing_native(&first) {
        return;
    }
    let cold = trace(&first, 15);
    assert!(
        cold.contains("root function main built") && !cold.contains("scope retry"),
        "{cold}"
    );
    project.put(
        file,
        &source.replace("return dispatch() +", "return dispatch() + 1 +"),
    );
    let reused = trace(&run(), 16);
    assert!(
        reused.contains("native package app hit")
            && reused.contains("entry concrete functions main\n")
            && reused.contains("::fixed<bool> hit"),
        "{reused}"
    );
    let generic = source.replace(
        "math::fixed::<bool>(true)",
        "peek::<i32>(2) + math::fixed::<i32>(2)",
    );
    project.put(file, &generic);
    let edited = trace(&run(), 15);
    assert!(
        edited.contains("native package app hit")
            && edited.contains("::fixed<i32> built")
            && !edited.contains("::fixed<bool>")
            && edited.contains("entry concrete functions main, peek\n")
            && !edited.contains("timing: mono app ")
            && !edited.contains("root function response built")
            && !edited.contains("scope retry"),
        "{edited}"
    );
    project.put(
        "lib/src/lib.cavo",
        &library.replace("return 3;", "return 6;"),
    );
    let specialization = trace(&run(), 18);
    assert!(
        specialization.contains("::fixed<i32> built")
            && !specialization.contains("root function main built")
            && !specialization.contains("timing: mono app "),
        "{specialization}"
    );
    // The catalog supplied peek<bool>. A new nominal argument follows the
    // ordinary concrete checker, even though the template name is identical.
    project.put(
        file,
        &generic.replace("peek::<i32>(2)", "peek::<Counter>(move c)"),
    );
    let bad_bound = run();
    assert!(!bad_bound.status.success());
    assert!(String::from_utf8_lossy(&bad_bound.stderr).contains("E-"));
    project.put(
        file,
        &generic.replace("math::fixed::<i32>(2)", "math::fixed::<i32>(false)"),
    );
    let bad = run();
    assert!(!bad.status.success() && String::from_utf8_lossy(&bad.stderr).contains("E-TYPE"));
}
