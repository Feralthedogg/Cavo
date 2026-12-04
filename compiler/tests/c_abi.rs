use cavo_compiler::{
    Compilation,
    native::{self, Options, OutputKind, Runtime},
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture {
    root: PathBuf,
    llvm: PathBuf,
}
impl Fixture {
    fn new() -> Option<Self> {
        let explicit = std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from);
        let required = explicit.is_some() || std::env::var_os("CAVO_NATIVE_REQUIRED").is_some();
        let llvm = explicit.or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .iter()
                .map(PathBuf::from)
                .find(|path| path.join("clang").is_file())
        });
        assert!(
            llvm.is_some() || !required,
            "C ABI qualification requires pinned LLVM"
        );
        let llvm = llvm?;
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!(
                "c-abi-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir(&root).unwrap();
        Some(Self { root, llvm })
    }
    fn options(&self) -> Options {
        Options {
            runtime: Runtime::None,
            llvm_bin: Some(self.llvm.clone()),
            ..Options::default()
        }
    }
    fn clang(&self) -> Command {
        let mut command = Command::new(self.llvm.join("clang"));
        if cfg!(target_os = "macos") {
            let sdk = Command::new("xcrun")
                .arg("--show-sdk-path")
                .output()
                .unwrap();
            assert!(sdk.status.success());
            command
                .arg("-isysroot")
                .arg(String::from_utf8(sdk.stdout).unwrap().trim());
        }
        command.args(["-std=c11", "-Wall", "-Wextra", "-Werror"]);
        command
    }
    fn native_cli(&self, mode: &str) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command
            .arg(mode)
            .arg("--llvm-bin")
            .arg(&self.llvm)
            .arg("--runtime=none")
            .current_dir(&self.root);
        command
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.root).unwrap();
    }
}

fn program(source: &str) -> (Compilation, cavo_compiler::mono::Program) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("c-abi.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_monomorphized()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, program)
}

#[test]
fn managed_shared_library_exports_qualified_c_functions() {
    let Some(sdk) = std::env::var_os("CAVO_SHARED_LIBRARY_SDK").map(PathBuf::from) else {
        return;
    };
    let fixture = Fixture::new().expect("shared library qualification requires LLVM");
    let name = format!("libprovider.{}", std::env::consts::DLL_EXTENSION);
    let image = fixture.root.join(&name);
    fs::write(
        fixture.root.join("provider.cavo"),
        "extern \"C\" { @effects(*) i32 increment(i32 n) { return n + 1; } }",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .current_dir(&fixture.root)
        .args(["build", "--emit=shared", "--release", "--llam-sdk"])
        .arg(&sdk)
        .args(["-o", &name, "provider.cavo"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let options = native::Options {
        llam_sdk: Some(sdk.clone()),
        ..native::Options::default()
    };
    assert!(native::verify_image(&image, &options).unwrap() > 0);
    let symbols = if cfg!(windows) {
        Command::new(fixture.llvm.join("llvm-readobj.exe"))
            .arg("--coff-exports")
            .arg(&image)
            .output()
    } else {
        Command::new(fixture.llvm.join("llvm-nm"))
            .args(["--extern-only", "--defined-only"])
            .arg(&image)
            .output()
    }
    .unwrap();
    assert!(symbols.status.success());
    let exports = String::from_utf8(symbols.stdout).unwrap();
    assert!(exports.contains("__llam_managed_export.increment"));
    assert!(!exports.contains("__cavo_f_"));
    assert_managed_client(&fixture, &sdk, &name);
}

fn assert_managed_client(fixture: &Fixture, sdk: &Path, library: &str) {
    let source = fixture.root.join("managed-client.cavo");
    fs::write(
        &source,
        "extern \"C\" { @effects(*) i32 increment(i32 n); }\n\
         i32 main() { return increment(41); }\n",
    )
    .unwrap();
    let report = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .current_dir(&fixture.root)
        .args([
            "summary-draft",
            "--artifact",
            library,
            "managed-client.cavo",
        ])
        .output()
        .unwrap();
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let reviewed = review_pure_c_draft(&String::from_utf8(report.stdout).unwrap());
    let digest = cli_summary_identity(fixture, &reviewed);
    let run = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .current_dir(&fixture.root)
        .args(["run", "--release", "--llam-sdk"])
        .arg(sdk)
        .args([
            "--link-managed",
            library,
            "--summary",
            "library.cavosum",
            "--trust-summary",
        ])
        .arg(digest)
        .arg("managed-client.cavo")
        .output()
        .unwrap();
    assert_eq!(
        run.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

fn trust_externals(compilation: &mut Compilation, artifact: &str) {
    let hir = compilation.check_types().unwrap();
    let functions = cavo_compiler::external::interface::interfaces(
        &hir,
        &compilation.symbols,
        &compilation.sources,
    )
    .unwrap();
    let functions = functions.iter().filter(|function| function.abi == "C").map(|function| {
        format!("{{\"name\":\"{}\",\"abi\":\"C\",\"signature\":\"{}\",\"effects\":{{\"no_cancel\":true,\"bounded\":true,\"no_retain\":true,\"no_free\":true,\"no_callback\":true,\"no_unwind\":true,\"no_suspend\":true,\"no_block\":true,\"no_allocate\":true,\"preserves_validity\":true,\"reads\":[],\"writes\":[],\"stores\":[]}},\"returns\":[]}}", function.name, function.signature)
    }).collect::<Vec<_>>().join(",");
    let text = format!(
        "{{\"schema\":3,\"id\":\"c-abi-fixture\",\"version\":\"1\",\"artifact\":\"{artifact}\",\"functions\":[{functions}]}}"
    );
    let digest = compilation
        .add_external_summary("c-abi.cavosum", text)
        .unwrap();
    compilation.trust_summary(digest);
}

fn prepare_cli_c_object(fixture: &Fixture) -> PathBuf {
    fs::write(
        fixture.root.join("app.cavo"),
        "extern \"C\" { @effects(*) i32 foreign_value(); } i32 main() { return foreign_value(); }",
    )
    .unwrap();
    fs::write(
        fixture.root.join("library.c"),
        "int foreign_value(void) { return 50; }\n",
    )
    .unwrap();
    let output = fixture
        .native_cli("c-object")
        .args(["--c-source", "library.c", "-o", "library.o", "app.cavo"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fixture.root.join("library.o")
}

fn cli_summary_identity(fixture: &Fixture, text: &str) -> String {
    fs::write(fixture.root.join("library.cavosum"), text).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .arg("summary-id")
        .arg(fixture.root.join("library.cavosum"))
        .output()
        .unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

fn review_pure_c_draft(draft: &str) -> String {
    draft
        .replace("\"reads\": null", "\"reads\": []")
        .replace("\"writes\": null", "\"writes\": []")
        .replace("\"stores\": null", "\"stores\": []")
        .replace(": null", ": true")
}

fn cli_c_client(fixture: &Fixture, digest: &str) -> std::process::Output {
    fixture
        .native_cli("build")
        .args([
            "--summary",
            "library.cavosum",
            "--trust-summary",
            digest,
            "--link-object",
            "library.o",
            "-o",
            "client",
            "app.cavo",
        ])
        .output()
        .unwrap()
}

fn reject_unbounded_contract_call(fixture: &Fixture, reviewed: &str) {
    fs::write(
        fixture.root.join("app.cavo"),
        "extern \"C\" { @effects(*) i32 foreign_value(); } i32 main() { contract { return foreign_value(); } }",
    )
    .unwrap();
    let unbounded = reviewed.replace("\"bounded\": true", "\"bounded\": false");
    let digest = cli_summary_identity(fixture, &unbounded);
    let result = cli_c_client(fixture, &digest);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("E-CONTRACT-CONTROL"),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn reject_untrusted_client(fixture: &Fixture, digest: &str) {
    let result = fixture
        .native_cli("run")
        .args([
            "--summary",
            "library.cavosum",
            "--link-object",
            "library.o",
            "-o",
            "client",
            "app.cavo",
        ])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(
        error.contains("E-SUMMARY-UNTRUSTED") && error.contains(digest),
        "{error}"
    );
    assert!(
        error.contains("--trust-summary") && error.contains("= help:"),
        "{error}"
    );
    assert!(!error.contains("E-CODEGEN-COVERAGE"), "{error}");
    assert_eq!(
        fs::read(fixture.root.join("client")).unwrap(),
        b"previous artifact"
    );
}

#[test]
fn cli_c_summary_requires_review_and_explicit_identity_before_linking() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let object = prepare_cli_c_object(&fixture);
    let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
        .args(["summary-draft", "--artifact"])
        .arg(&object)
        .arg(fixture.root.join("app.cavo"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let draft = String::from_utf8(output.stdout).unwrap();
    let draft_id = cli_summary_identity(&fixture, &draft);
    fs::write(fixture.root.join("client"), b"previous artifact").unwrap();
    let denied = cli_c_client(&fixture, &draft_id);
    assert!(
        !denied.status.success(),
        "an unreviewed draft authorized linking"
    );
    assert!(
        String::from_utf8_lossy(&denied.stderr).contains("E-SUMMARY-EFFECT"),
        "{}",
        String::from_utf8_lossy(&denied.stderr)
    );
    assert_eq!(
        fs::read(fixture.root.join("client")).unwrap(),
        b"previous artifact"
    );
    // This fixture's reviewed C body returns one constant and touches no storage.
    let reviewed = review_pure_c_draft(&draft);
    let reviewed_id = cli_summary_identity(&fixture, &reviewed);
    assert_ne!(draft_id, reviewed_id);
    reject_untrusted_client(&fixture, &reviewed_id);
    let built = cli_c_client(&fixture, &reviewed_id);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let result = Command::new(fixture.root.join("client")).output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(50),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    reject_unbounded_contract_call(&fixture, &reviewed);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn managed_native_build_links_fatal_ubsan_for_c_objects() {
    let sdk = std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from);
    if sdk.is_none() {
        assert!(std::env::var_os("CAVO_MANAGED_REQUIRED").is_none());
        return;
    }
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let c = fixture.root.join("library.c");
    fs::write(&c, "int foreign_value(int value) { return value + 1; }\n").unwrap();
    let cavo = |value| {
        format!(
            "extern \"C\" {{ @effects(*) i32 foreign_value(i32 n); }} \
             i32 main() {{ return foreign_value({value}); }}"
        )
    };
    let (mut compilation, _) = program(&cavo(41));
    let object = fixture.root.join("library.o");
    let options = Options {
        runtime: Runtime::Llam,
        llam_sdk: sdk,
        sanitizer: native::Sanitizer::Undefined,
        ..fixture.options()
    };
    let artifact = native::compile_c(&mut compilation, &options, &c, &object).unwrap();
    for (value, expected) in [(41, Some(42)), (i32::MAX, None)] {
        let (mut compilation, _) = program(&cavo(value));
        trust_externals(&mut compilation, &artifact.identity.to_string());
        let mut executable = compilation.check_executable().unwrap();
        let output = fixture.root.join(format!("sanitized-{value}"));
        let options = Options {
            c_objects: vec![object.clone()],
            ..options.clone()
        };
        native::build(
            &mut executable,
            &compilation.symbols,
            &options,
            OutputKind::Executable,
            &output,
        )
        .unwrap();
        let result = Command::new(output).output().unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), expected, "{error}");
        if expected.is_none() {
            assert!(error.contains("ubsan: add-overflow"), "{error}");
        }
    }
}

#[test]
fn cavo_calls_a_c_scalar_through_the_platform_adapter() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(
            "c-call.cavo",
            "extern \"C\" { @effects(*) i32 abs(i32 value); } i32 main() { return abs(-42); }"
                .into(),
        )
        .unwrap();
    compilation.parse(file);
    trust_externals(&mut compilation, &format!("sha256:{}", "0".repeat(64)));
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let output = fixture.root.join("call");
    native::build(
        &mut program,
        &compilation.symbols,
        &fixture.options(),
        OutputKind::Executable,
        &output,
    )
    .unwrap();
    assert_eq!(Command::new(output).status().unwrap().code(), Some(42));
}

fn c_object_fixture(
    fixture: &Fixture,
    source: &str,
    c_source: &str,
) -> (Compilation, native::CObject, PathBuf) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("c-object.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let c_path = fixture.root.join("library.c");
    fs::write(&c_path, c_source).unwrap();
    let object = fixture.root.join("library.o");
    let artifact =
        native::compile_c(&mut compilation, &fixture.options(), &c_path, &object).unwrap();
    (compilation, artifact, object)
}

#[test]
fn qualified_c_objects_round_trip_aggregates_and_bind_the_actual_artifact() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let source = "@repr(C) struct Pair { i32 value; f64 fraction; } extern \"C\" { @effects(*) Pair c_pair(Pair input); } i32 main() { Pair value = c_pair(Pair { value: 14, fraction: 0.5 }); return value.value; }";
    let (mut compilation, artifact, object) = c_object_fixture(
        &fixture,
        source,
        "#include \"cavo_abi.h\"\nPair c_pair(Pair input) { input.f0 *= 3; return input; }",
    );
    trust_externals(&mut compilation, &artifact.identity.to_string());
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut options = fixture.options();
    options.c_objects.push(object);
    let binary = fixture.root.join("qualified");
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &binary,
    )
    .unwrap();
    assert_eq!(Command::new(binary).status().unwrap().code(), Some(42));
}

#[test]
fn mismatched_c_objects_are_rejected_before_the_previous_output_changes() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let source =
        "extern \"C\" { @effects(*) i32 c_scale(i32 value); } i32 main() { return c_scale(14); }";
    let (mut compilation, artifact, object) = c_object_fixture(
        &fixture,
        source,
        "#include \"cavo_abi.h\"\nint32_t c_scale(int32_t input) { return input * 3; }",
    );
    trust_externals(&mut compilation, &format!("sha256:{}", "0".repeat(64)));
    let mut program = compilation.check_executable().unwrap();
    let mut options = fixture.options();
    options.c_objects.push(object);
    let output = fixture.root.join("preserved");
    fs::write(&output, "previous output").unwrap();
    let error = native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &output,
    )
    .err()
    .unwrap();
    assert_eq!(error.code, "E-C-ABI-ARTIFACT");
    assert_eq!(fs::read_to_string(&output).unwrap(), "previous output");
    assert_ne!(
        artifact.identity.to_string(),
        format!("sha256:{}", "0".repeat(64))
    );
}

fn run_c_client(source: &str, client: impl FnOnce(&native::Build) -> String) {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let (compilation, mut program) = program(source);
    let object = fixture.root.join("cavo.o");
    let build = native::build(
        &mut program,
        &compilation.symbols,
        &fixture.options(),
        OutputKind::Object,
        &object,
    )
    .unwrap();
    fs::write(fixture.root.join("cavo_abi.h"), &build.c_abi.header).unwrap();
    let c_source = fixture.root.join("client.c");
    fs::write(&c_source, client(&build)).unwrap();
    let binary = fixture.root.join("client");
    let support = Path::new(env!("CARGO_MANIFEST_DIR")).join("runtime/support.c");
    let compiled = fixture
        .clang()
        .arg(&c_source)
        .arg(object)
        .arg(support)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let result = Command::new(binary).output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn c_client_calls_cavo_scalars_small_integer_extensions_and_pointers() {
    run_c_client(
        "extern \"C\" { @effects(*) i8 small(i8 value) { return value; } @effects(*) bool boolean(bool value) { return value; } @effects(*) f64 floating(f64 value) { return value; } @effects(*) i128 wide(i128 value) { return value; } @effects(*) void increment(&mut i32 value) { *value += 1; } }",
        |_| {
            "#include \"cavo_abi.h\"\nint main(void) { int32_t n = 41; increment(&n); __int128 big = ((__int128)1 << 100) + 19; return !(small(-127) == -127 && boolean(1) && !boolean(0) && floating(2.5) == 2.5 && wide(big) == big && n == 42); }".into()
        },
    );
}

#[test]
fn c_client_round_trips_register_structs_hfa_unions_and_sret_arrays() {
    let source = "@repr(C) struct Pair { i32 first; f64 second; } @repr(C) struct Hfa { f64 first; f64 second; } @repr(C) union Word { u64 word; f64 real; } @repr(C) struct Large { u64[5] values; } extern \"C\" { @effects(*) Pair pair(Pair value) { return move value; } @effects(*) Hfa hfa(Hfa value) { return move value; } @effects(*) Word word(Word value) { return move value; } @effects(*) Large large(Large value) { return move value; } }";
    run_c_client(source, |build| {
        let c_type = |name| {
            let function = build
                .c_abi
                .functions
                .iter()
                .find(|function| function.name == name)
                .unwrap();
            build.c_abi.type_name(function.result).unwrap()
        };
        format!(
            "#include \"cavo_abi.h\"\nint main(void) {{ {pair} a = {{17, 2.5}}; a = pair(a); {hfa} b = {{1.25, 42.5}}; b = hfa(b); {word} c = {{ .f0 = UINT64_C(123456789)}}; c = word(c); {large} d = {{{{1,2,3,4,42}}}}; d = large(d); return !(a.f0 == 17 && a.f1 == 2.5 && b.f0 == 1.25 && b.f1 == 42.5 && c.f0 == UINT64_C(123456789) && d.f0[4] == 42); }}",
            pair = c_type("pair"),
            hfa = c_type("hfa"),
            word = c_type("word"),
            large = c_type("large")
        )
    });
}

#[test]
fn c_header_assertions_and_type_names_are_stable_across_rebuilds() {
    let source = "@repr(C) @align(32) struct Aligned { u64 value; } extern \"C\" { @effects(*) Aligned identity(Aligned value) { return move value; } }";
    let (first, mut first_program) = program(source);
    let (second, mut second_program) = program(source);
    let first = cavo_compiler::codegen::emit_object(
        &mut first_program,
        &first.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap();
    let second = cavo_compiler::codegen::emit_object(
        &mut second_program,
        &second.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap();
    assert_eq!(first.c_abi.identity, second.c_abi.identity);
    assert_eq!(first.c_abi.header, second.c_abi.header);
    assert!(
        first.c_abi.header.contains("_Static_assert(sizeof(")
            && first.c_abi.header.contains("offsetof(")
    );
}

#[test]
fn unfinished_variadic_adapters_do_not_emit_an_incomplete_c_call() {
    let (compilation, mut program) = program(
        "extern \"C\" { @effects(*) i32 variadic(i32 count, ...); } i32 main() { return 0; }",
    );
    let error = cavo_compiler::codegen::emit_object(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .err()
    .unwrap();
    assert!(
        error
            .message
            .contains("variadic C adapter generation is not connected")
    );
}
