use cavo_compiler::{Compilation, packages};
use std::{
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

struct Project(PathBuf);
impl Project {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let base = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target/package-tests");
        std::fs::create_dir_all(&base).unwrap();
        let root = base.join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&root).unwrap();
        Self(root)
    }
    fn put(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    fn manifest(&self) -> PathBuf {
        self.0.join("app/Cavo.toml")
    }
    fn setup(&self, visibility: &str) {
        self.put("app/Cavo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nlibrary = { path = \"../lib\" }\n");
        self.put(
            "app/src/main.cavo",
            "module app; import library::math; i32 main() { return math::value(); }",
        );
        self.put(
            "lib/Cavo.toml",
            "[package]\nname = \"library\"\nversion = \"0.1.0\"\n",
        );
        self.put(
            "lib/src/lib.cavo",
            &format!(
                "module math; @effects(bounded, pure) {visibility} i32 value() {{ return 7; }}"
            ),
        );
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn compile(graph: &packages::Graph) -> Compilation {
    let mut compilation = Compilation::default();
    for source in graph.sources().unwrap() {
        let file = compilation.sources.add(source.name, source.text).unwrap();
        compilation.parse(file);
    }
    compilation.check_mir();
    compilation
}

#[test]
fn path_packages_have_stable_namespaces_and_content_pinned_locks() {
    let project = Project::new();
    project.setup("pub");
    project.put("lib/src/extra.cavo", "module extra; // 한글\n");
    let first = packages::resolve(&project.manifest(), false, true).unwrap();
    // The digest includes the manifest and sorted source names and bytes separated by NULs.
    assert_eq!(
        first.packages[0].digest,
        "sha256:62330cbf74fe45afc1a556c9959da2fb9fb4d43fb5ff10fc402f262ff29a7241",
    );
    let compilation = compile(&first);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    first.write_lock().unwrap();
    let locked = packages::resolve(&project.manifest(), true, true).unwrap();
    assert_eq!(first.lock_text(), locked.lock_text());
    project.put(
        "lib/src/lib.cavo",
        "module math; @effects(bounded, pure) pub i32 value() { return 9; }",
    );
    assert!(
        packages::resolve(&project.manifest(), true, true)
            .unwrap_err()
            .contains("Cavo.lock")
    );
    let changed = packages::resolve(&project.manifest(), false, true).unwrap();
    assert_eq!(first.packages[0].namespace, changed.packages[0].namespace);
}

#[test]
fn package_visibility_does_not_leak_through_dependency_aliases() {
    for visibility in ["", "pub(package)"] {
        let project = Project::new();
        project.setup(visibility);
        let graph = packages::resolve(&project.manifest(), false, true).unwrap();
        let compilation = compile(&graph);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-NAME-PRIVATE"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn cycles_escaping_sources_and_unpinned_git_are_rejected_before_checking() {
    let project = Project::new();
    project.setup("pub");
    project.put("lib/Cavo.toml", "[package]\nname = \"library\"\nversion = \"0.1.0\"\n[dependencies]\napp = { path = \"../app\" }\n");
    assert!(
        packages::resolve(&project.manifest(), false, true)
            .unwrap_err()
            .contains("cycle")
    );
    project.put("lib/Cavo.toml", "[package]\nname = \"library\"\nversion = \"0.1.0\"\nsources = [\"../app/src/main.cavo\"]\n");
    assert!(
        packages::resolve(&project.manifest(), false, true)
            .unwrap_err()
            .contains("source paths")
    );
    project.put("app/Cavo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nlib = { git = \"https://example.com/lib.git\", rev = \"main\" }\n");
    assert!(
        packages::resolve(&project.manifest(), false, true)
            .unwrap_err()
            .contains("commit ID")
    );
}

#[test]
fn offline_git_miss_does_not_create_a_partial_checkout() {
    let project = Project::new();
    project.setup("pub");
    project.put("app/Cavo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nlib = { git = \"https://example.com/lib.git\", rev = \"0123456789012345678901234567890123456789\" }\n");
    let error = packages::resolve(&project.manifest(), false, true).unwrap_err();
    assert!(error.contains("offline package cache"), "{error}");
    assert!(!project.0.join("app/target/cavo/git").exists());
}

#[test]
fn a_local_copy_trait_cannot_grant_copy_to_a_dependency_type() {
    let project = Project::new();
    project.setup("pub");
    project.put(
        "lib/src/lib.cavo",
        "module math; pub struct Token { i32 value; }",
    );
    project.put("app/src/main.cavo","module app; import library::math; @lang(copy) trait Copy {} impl Copy for math::Token {} void main() {}");
    let graph = packages::resolve(&project.manifest(), false, true).unwrap();
    let compilation = compile(&graph);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-IMPL-ORPHAN"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn cli_lock_check_and_capsule_round_trip_work_without_source_dependencies() {
    let project = Project::new();
    project.setup("pub");
    let manifest = concat!(
        "[package]\r\n",
        "name = 'app'\r\n",
        "version = \"0.1.0\"\r\n",
        "sources = [\r\n",
        "    \"src/main.cavo\", # main module\r\n",
        "    'extra/[#],helper.cavo',\r\n",
        "]\r\n",
        "[dependencies]\r\n",
        "library = {\r\n",
        "    path = \"../lib\", # local library\r\n",
        "}\r\n",
    );
    project.put("app/Cavo.toml", manifest);
    project.put(
        "app/extra/[#],helper.cavo",
        "module helper; i32 extra() { return 35; }",
    );
    let binary = env!("CARGO_BIN_EXE_cavoite");
    let run = |args: &[&str]| {
        std::process::Command::new(binary)
            .args(args)
            .arg("--manifest-path")
            .arg(project.manifest())
            .output()
            .unwrap()
    };
    let lock = run(&["lock", "--offline"]);
    assert!(
        lock.status.success(),
        "{}",
        String::from_utf8_lossy(&lock.stderr)
    );
    let check = run(&["check", "--locked", "--offline"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let module = run(&["--emit=module", "--locked", "--offline"]);
    assert!(
        module.status.success(),
        "{}",
        String::from_utf8_lossy(&module.stderr)
    );
    project.put("module.cavm", &String::from_utf8(module.stdout).unwrap());
    let imported = cavo_compiler::modular::capsule::Module::decode(
        &std::fs::read_to_string(project.0.join("module.cavm")).unwrap(),
    )
    .unwrap();
    assert_eq!(imported.sources().len(), 3);
    project.put(
        "app/Cavo.toml",
        &manifest.replace("# main module", "# entry module"),
    );
    let stale = run(&["check", "--locked", "--offline"]);
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("Cavo.lock"));
    // All proof inputs are in the capsule. Its reader never opens the original
    // package files, even after those temporary source fixtures disappear.
    std::fs::remove_dir_all(project.0.join("lib")).unwrap();
    assert!(
        cavo_compiler::modular::capsule::Module::decode(
            &std::fs::read_to_string(project.0.join("module.cavm")).unwrap()
        )
        .is_ok()
    );
}

#[test]
fn malformed_manifest_lists_report_the_original_line_and_column() {
    let project = Project::new();
    for (list, position, message) in [
        (
            "[\n    \"src/main.cavo\"\n    \"other.cavo\"\n]",
            "6:5",
            "expected ','",
        ),
        (
            "[\n    \"src/main.cavo\n]",
            "5:5",
            "unterminated manifest string",
        ),
        (
            "[\"src/main.cavo\", ,]",
            "4:29",
            "manifest value must be a quoted string",
        ),
        (
            "[\"src/main.cavo\"] version = \"0.1.0\"",
            "4:29",
            "expected end of manifest entry",
        ),
    ] {
        project.put(
            "app/Cavo.toml",
            &format!("[package]\nname = \"app\"\nversion = \"0.1.0\"\nsources = {list}\n"),
        );
        let error = packages::resolve(&project.manifest(), false, true).unwrap_err();
        assert!(
            error.ends_with(&format!("Cavo.toml:{position}: {message}")),
            "{error}"
        );
    }
}

#[test]
fn cli_renders_package_diagnostics_in_the_original_files() {
    let project = Project::new();
    project.setup("pub");
    let main =
        "i32 main() { /* 한국어 🦊 */ return match (library::data::choose()) { Done => 0 }; }";
    let dependency = "module data; pub enum Choice { Done } @effects() pub Choice choose() { return Choice::Done; }";
    project.put("app/src/main.cavo", main);
    project.put("lib/src/lib.cavo", dependency);

    let mut check = std::process::Command::new(env!("CARGO_BIN_EXE_cavoite"));
    check
        .args(["check", "--offline", "--manifest-path"])
        .arg(project.manifest())
        .env_remove("CAVO_CACHE_TRACE")
        .env_remove("CAVO_NO_INCREMENTAL");
    let output = check.output().unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stderr}");
    assert!(
        stderr.contains("warning[W-MATCH-VARIANT-BINDING]"),
        "{stderr}"
    );
    for (arrow, path, source) in [
        ("-->", "app/src/main.cavo", main),
        (":::", "lib/src/lib.cavo", dependency),
    ] {
        let file = project.0.join(path).canonicalize().unwrap();
        let column = source.split_once("Done").unwrap().0.chars().count() + 1;
        assert!(
            stderr.contains(&format!("{arrow} {}:1:{column}", file.display())),
            "{stderr}"
        );
        assert!(stderr.contains(&format!("1 | {source}")), "{stderr}");
    }
    assert!(!stderr.contains("__cavo_pkg_"), "{stderr}");

    let cached = check.env("CAVO_CACHE_TRACE", "1").output().unwrap();
    let replay = String::from_utf8(cached.stderr).unwrap();
    assert!(cached.status.success(), "{replay}");
    assert_eq!(cached.stdout, output.stdout);
    assert_eq!(
        replay.strip_prefix("cavo cache: whole-graph check hit\n"),
        Some(stderr.as_str()),
    );
}

#[test]
fn cli_reports_original_parse_errors_before_package_namespace_resolution() {
    let project = Project::new();
    project.setup("pub");
    project.put(
        "lib/src/z-extra.cavo",
        "// broken function signature\ni32 value( -> i32 { 0 }\n",
    );
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args(["check", "--offline", "--manifest-path"])
        .arg(project.manifest())
        .output()
        .unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let path = project
        .0
        .join("lib/src/z-extra.cavo")
        .canonicalize()
        .unwrap();
    assert!(
        stderr.contains("error[E-PARSE-001]: expected a type"),
        "{stderr}"
    );
    assert!(
        stderr.contains(&format!("--> {}:2:12", path.display())),
        "{stderr}"
    );
    assert!(stderr.contains("2 | i32 value( -> i32 { 0 }"), "{stderr}");
}

#[test]
fn compact_package_headers_cut_off_private_builds_and_recover_corruption() {
    let project = Project::new();
    project.setup("pub");
    let library = |body: &str, ty: &str| {
        format!(
            "module math; i32 helper() {{ {body} }} @effects(bounded, pure) pub {ty} value() {{ return helper() as {ty}; }}"
        )
    };
    project.put("lib/src/lib.cavo", &library("return 7;", "i32"));
    let check = || {
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .args(["check", "--offline", "--no-std", "--manifest-path"])
            .arg(project.manifest())
            .env("CAVO_CACHE_TRACE", "1")
            .output()
            .unwrap();
        (
            result.status.success(),
            String::from_utf8(result.stderr).unwrap(),
        )
    };
    let (success, first) = check();
    assert!(
        success && first.contains("library checked") && first.contains("app checked"),
        "{first}"
    );
    let (success, warm) = check();
    assert!(
        success && warm.contains("library hit") && warm.contains("app hit"),
        "{warm}"
    );
    project.put("lib/src/lib.cavo", &library("return 13;", "i32"));
    let (success, private) = check();
    assert!(
        success && private.contains("library checked") && private.contains("app hit"),
        "{private}"
    );
    let graph = packages::resolve(&project.manifest(), false, true).unwrap();
    let cached = project
        .0
        .join("app/target/cavo/incremental")
        .join(format!("{}.cavi", graph.packages[0].namespace));
    let bytes = std::fs::read(&cached).unwrap();
    assert_eq!(&bytes[..5], b"CAVI\x01");
    std::fs::write(&cached, &bytes[..bytes.len() / 2]).unwrap();
    let (success, recovered) = check();
    assert!(
        success && recovered.contains("library checked") && recovered.contains("app hit"),
        "{recovered}"
    );
    project.put("lib/src/lib.cavo", &library("return true;", "i32"));
    assert!(!check().0);
    project.put("lib/src/lib.cavo", &library("return 7;", "i64"));
    let (success, public) = check();
    assert!(
        !success && public.contains("library checked") && !public.contains("app hit"),
        "{public}"
    );
}

#[test]
fn changing_generic_body_invalidates_downstream_package_checks() {
    let project = Project::new();
    project.setup("pub");
    let source = |body| {
        format!("module math; @effects() @bounded pub T identity<T: Copy>(T value) {{ {body} }}")
    };
    project.put("lib/src/lib.cavo", &source("return value;"));
    project.put(
        "app/src/main.cavo",
        "module app; import library::math; i32 main() { return math::identity::<i32>(8); }",
    );
    let check = || {
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .args(["check", "--offline", "--manifest-path"])
            .arg(project.manifest())
            .env("CAVO_CACHE_TRACE", "1")
            .output()
            .unwrap();
        let log = String::from_utf8(result.stderr).unwrap();
        assert!(result.status.success(), "{log}");
        log
    };
    assert!(check().contains("app checked"));
    project.put("lib/src/lib.cavo", &source("T temp = value; return temp;"));
    let changed = check();
    assert!(
        changed.contains("library checked") && changed.contains("app checked"),
        "{changed}"
    );
}

#[test]
fn native_incremental_reuses_package_and_runtime_objects() {
    native_incremental_case("--runtime=none");
}

#[test]
fn managed_incremental_reuses_package_and_runtime_objects() {
    if std::env::var_os("CAVO_LLAM_SDK").is_some() {
        native_incremental_case("--runtime=llam");
    }
}

fn native_incremental_case(runtime: &str) {
    let project = Project::new();
    project.setup("pub");
    let code = |n, preceding| {
        format!(
            "module math; {preceding} i32 helper() {{ return {n}; }} @effects(bounded, pure) pub i32 value() {{ return helper(); }}"
        )
    };
    project.put("lib/src/lib.cavo", &code(7, ""));
    let invoke = |mode| {
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .args([mode, runtime, "--offline", "--no-std", "--manifest-path"])
            .arg(project.manifest())
            .env("CAVO_CACHE_TRACE", "1")
            .env_remove("DYLD_FALLBACK_LIBRARY_PATH")
            .env_remove("LD_LIBRARY_PATH")
            .output()
            .unwrap();
        (
            result.status.code(),
            String::from_utf8(result.stderr).unwrap(),
        )
    };
    let (first, cold) = invoke("build");
    if std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
        && ["E-LLVM-TOOLS", "E-LLVM-VERSION"]
            .iter()
            .any(|code| cold.contains(code))
    {
        return;
    }
    assert_eq!(first, Some(0), "{cold}");
    let graph = packages::resolve(&project.manifest(), false, true).unwrap();
    let library = &graph.packages[0].namespace;
    let app = &graph.packages[graph.root].namespace;
    assert!(
        cold.contains(&format!("object {library} built"))
            && cold.contains(&format!("object {app} built")),
        "{cold}"
    );
    let (run, warm) = invoke("run");
    assert_eq!(run, Some(7), "{warm}");
    assert!(
        warm.contains("executable hit") && !warm.contains("object"),
        "{warm}"
    );
    // An unrelated declaration shifts DefIds. Cross-object Cavo symbols
    // retain their package-qualified identities and the caller stays cached.
    project.put("lib/src/lib.cavo", &code(9, "i32 unused() { return 101; }"));
    let (run, changed) = invoke("run");
    assert_eq!(run, Some(9), "{changed}");
    assert!(
        changed.contains(&format!("object {library} built"))
            && changed.contains(&format!("object {app} hit")),
        "{changed}"
    );
    assert!(
        changed.contains("host.c hit") && changed.contains("support.c hit"),
        "{changed}"
    );
    assert!(!changed.contains("fallback"), "{changed}");
}

#[test]
fn package_workspace_imports_std_db_and_exported_effect_aliases() {
    let project = Project::new();
    project.put(
        "app/Cavo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nstore = { path = \"../store\" }\n",
    );
    project.put(
        "store/Cavo.toml",
        "[package]\nname = \"store\"\nversion = \"0.1.0\"\n",
    );
    project.put(
        "store/src/lib.cavo",
        r#"
module kv;
import std::db;

pub effect KvWrite = effect(db::StoreIo);

@effects(KvWrite)
pub Result<u64, db::DbError> put_pair(&db::Database handle, &str k, &str v) {
    return handle.put(k, v);
}
"#,
    );
    project.put(
        "app/src/main.cavo",
        r#"
module app;
import std::db;
import store::kv;

i32 main() {
    auto handle = match (db::Database::new()) { Result::Ok(v) => move v, Result::Err(_) => { return 1; } };
    return match (kv::put_pair(&handle, "pkg", "ok")) { Result::Ok(_) => 0, Result::Err(_) => 2 };
}
"#,
    );
    let binary = env!("CARGO_BIN_EXE_cavoite");
    let run = |args: &[&str]| {
        std::process::Command::new(binary)
            .args(args)
            .arg("--manifest-path")
            .arg(project.manifest())
            .output()
            .unwrap()
    };
    let lock = run(&["lock", "--offline"]);
    assert!(
        lock.status.success(),
        "{}",
        String::from_utf8_lossy(&lock.stderr)
    );
    let check = run(&["check", "--locked", "--offline"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}
