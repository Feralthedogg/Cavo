use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

fn compilation(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("string.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn diagnostics(compilation: &Compilation) -> String {
    compilation
        .diagnostics
        .iter()
        .map(|d| d.render(&compilation.sources))
        .collect()
}

fn accepts(source: &str) {
    let mut compilation = compilation(source);
    assert!(
        compilation.check_executable().is_some(),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

fn rejects(source: &str, code: &str) {
    let mut compilation = compilation(source);
    assert!(compilation.check_executable().is_none(), "{source}");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with(code)),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

struct Image(PathBuf);
impl Image {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let path = root.join(format!(
            "atomic-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn execute(&self, source: &str, options: &Options) -> String {
        let mut compilation = compilation(source);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{}", diagnostics(&compilation)));
        let output = self.0.join("program");
        native::build(
            &mut program,
            &compilation.symbols,
            options,
            OutputKind::Executable,
            &output,
        )
        .unwrap_or_else(|e| panic!("{e:#?}"));
        let stdout = self.0.join("stdout");
        let capture = fs::File::create(&stdout).unwrap();
        let mut child = Command::new(output)
            .stdout(Stdio::from(capture))
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(0));
                return fs::read_to_string(stdout).unwrap();
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("atomic program did not terminate");
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}
impl Drop for Image {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn options(runtime: Runtime, optimization: Optimization) -> Option<Options> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|p| p.join("llc").is_file())
        });
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || runtime == Runtime::Llam && !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "atomic tests require LLVM and qualified SDK"
        );
        return None;
    }
    Some(Options {
        llvm_bin: llvm,
        llam_sdk: Some(sdk),
        runtime,
        optimization,
        ..Options::default()
    })
}

#[test]
fn scalar_atomics_are_affine_and_typed() {
    accepts(
        "i32 main() { auto a = std::sync::atomic::Atomic::new(1); return a.load(std::sync::atomic::Ordering::SeqCst) - 1; }",
    );
    rejects(
        "i32 main() { auto a = std::sync::atomic::Atomic::new(1.0); return 0; }",
        "E-ATOMIC-TYPE",
    );
    rejects(
        "i32 main() { std::sync::atomic::Atomic<i32> a = std::sync::atomic::Atomic {}; return 0; }",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "impl<T> Copy for std::sync::atomic::Atomic<T> {} i32 main() { return 0; }",
        "E-COPY",
    );
}

#[test]
fn invalid_atomic_orders_are_source_errors() {
    for operation in [
        "a.load(atomic::Ordering::Release)",
        "a.store(2, atomic::Ordering::Acquire)",
        "a.compare_exchange(1, 2, atomic::Ordering::Relaxed, atomic::Ordering::Acquire)",
        "a.compare_exchange(1, 2, atomic::Ordering::SeqCst, atomic::Ordering::Release)",
        "std::sync::atomic::fence(atomic::Ordering::Relaxed)",
    ] {
        rejects(
            &format!(
                "import std::sync::atomic; i32 main() {{ auto a = atomic::Atomic::new(1); {operation}; return 0; }}"
            ),
            "E-ATOMIC-ORDER",
        );
    }
}

const API: &str = r#"
import std::sync::atomic;
i32 main() {
    auto a = atomic::Atomic::new(1);
    a.store(7, atomic::Ordering::Release);
    if (a.load(atomic::Ordering::Acquire) != 7) { return 11; }
    if (a.swap(9, atomic::Ordering::AcqRel) != 7) { return 12; }
    if (a.fetch_add(3, atomic::Ordering::Relaxed) != 9) { return 13; }
    if (a.fetch_sub(2, atomic::Ordering::SeqCst) != 12) { return 14; }
    if (a.fetch_and(7, atomic::Ordering::Acquire) != 10) { return 15; }
    if (a.fetch_or(8, atomic::Ordering::Release) != 2) { return 16; }
    if (a.fetch_xor(3, atomic::Ordering::AcqRel) != 10) { return 17; }
    match (a.compare_exchange(9, 20, atomic::Ordering::SeqCst, atomic::Ordering::Acquire)) {
        Result::Ok(old) => { if (old != 9) { return 18; } }, Result::Err(_) => { return 19; }
    };
    match (a.compare_exchange(9, 30, atomic::Ordering::AcqRel, atomic::Ordering::Relaxed)) {
        Result::Err(old) => { if (old != 20) { return 21; } }, Result::Ok(_) => { return 22; }
    };
    std::sync::atomic::fence(atomic::Ordering::SeqCst);
    u8 max = 255; auto octet = atomic::Atomic::new(max);
    if (octet.fetch_add(1, atomic::Ordering::Relaxed) != 255 || octet.load(atomic::Ordering::Relaxed) != 0) { return 23; }
    auto flag = atomic::Atomic::new(false);
    flag.store(true, atomic::Ordering::Release);
    if (!flag.load(atomic::Ordering::Acquire) || !flag.swap(false, atomic::Ordering::SeqCst)) { return 24; }
    u64 high = 18446744073709551615;
    auto wide = atomic::Atomic::new(high);
    if (wide.fetch_add(1, atomic::Ordering::Relaxed) != high || wide.load(atomic::Ordering::SeqCst) != 0) { return 25; }
    i16 top = 32767; i16 bottom = -32768;
    auto short = atomic::Atomic::new(top);
    if (short.fetch_add(1, atomic::Ordering::Relaxed) != top || short.load(atomic::Ordering::SeqCst) != bottom) { return 26; }
    match (flag.compare_exchange(false, true, atomic::Ordering::Release, atomic::Ordering::Relaxed)) {
        Result::Ok(previous) => { if (previous) { return 27; } }, Result::Err(_) => { return 28; }
    };
    return 0;
}
"#;

#[test]
fn native_atomic_values_and_orders() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = options(runtime, optimization) else {
                continue;
            };
            Image::new().execute(API, &options);
        }
    }
}

#[test]
fn native_atomic_rmw_keeps_checked_orders_and_target_requirements() {
    let mut compilation = compilation(API);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{}", diagnostics(&compilation)));
    for (target, runtime, inline) in [
        ("arm64-apple-darwin", Runtime::Llam, true),
        ("x86_64-unknown-linux-gnu", Runtime::Llam, true),
        ("aarch64-unknown-linux-gnu", Runtime::None, true),
        ("aarch64-unknown-linux-gnu", Runtime::Llam, false),
    ] {
        let ir = cavo_compiler::codegen::emit_with_runtime(
            &mut program,
            &compilation.symbols,
            target,
            runtime,
        )
        .unwrap()
        .llvm_ir;
        assert_eq!(
            ir.contains("call i64 @cavo_rt_atomic_rmw"),
            !inline,
            "{target}"
        );
        if !inline {
            assert!(!ir.contains(" = atomicrmw ") && !ir.contains(" = cmpxchg "));
            continue;
        }
        for (instruction, order) in [
            ("atomicrmw xchg", "acq_rel, align 4"),
            ("atomicrmw add", "monotonic, align 1"),
            ("atomicrmw add", "monotonic, align 2"),
            ("atomicrmw add", "monotonic, align 8"),
            ("atomicrmw sub", "seq_cst, align 4"),
            ("atomicrmw and", "acquire, align 4"),
            ("atomicrmw or", "release, align 4"),
            ("atomicrmw xor", "acq_rel, align 4"),
            ("cmpxchg", "seq_cst acquire, align 4"),
            ("cmpxchg", "acq_rel monotonic, align 4"),
            ("cmpxchg", "release monotonic, align 1"),
        ] {
            assert!(
                ir.lines()
                    .any(|line| line.contains(instruction) && line.ends_with(order)),
                "{target} {runtime:?}: missing {instruction} {order}"
            );
        }
    }
}

#[test]
fn atomic_borrows_moves_and_effects_remain_checked() {
    rejects(
        "import std::sync::atomic; i32 main() { auto a = atomic::Atomic::new(1); auto r = &a; auto b = move a; return r.load(atomic::Ordering::Relaxed); }",
        "E-BORROW",
    );
    rejects(
        "import std::sync::atomic; @effects() i32 read(&atomic::Atomic<i32> a) { return a.load(atomic::Ordering::Relaxed); } i32 main() { return 0; }",
        "E-EFFECT",
    );
    rejects(
        "import std::sync::atomic; i32 main() { auto a = atomic::Atomic::new(false); a.fetch_add(true, atomic::Ordering::Relaxed); return 0; }",
        "E-ATOMIC-TYPE",
    );
    rejects(
        "import std::sync::atomic; i32 main() { auto a = atomic::Atomic::new(1); auto order = atomic::Ordering::SeqCst; return a.load(order); }",
        "E-ATOMIC-ORDER",
    );
    accepts(
        "import std::sync::atomic; i32 main() { auto a = atomic::Atomic::new(1); return a.load((atomic::Ordering::SeqCst)) - 1; }",
    );
}

#[test]
fn forged_intrinsic_and_storage_shapes_are_rejected() {
    rejects(
        "@intrinsic(atomic_load) i32 bad(&i32 value, std::sync::atomic::Ordering order); i32 main() { return 0; }",
        "E-INTRINSIC",
    );
    rejects(
        "@intrinsic(atomic_store) void bad(&std::sync::atomic::Atomic<i32> a, bool b, std::sync::atomic::Ordering o); i32 main() { return 0; }",
        "E-INTRINSIC",
    );
    rejects(
        "@lang(atomic_storage) struct Fake<T> { T value; } i32 main() { return 0; }",
        "E-LANG-ATOMIC",
    );
    rejects(
        "@lang(atomic_ordering) enum Fake { Relaxed, Acquire } i32 main() { return 0; }",
        "E-LANG-ATOMIC",
    );
}

const SHARED: &str = r#"
import std::sync::atomic;
void bump(&atomic::Atomic<i32> count) {
    for (i32 i = 0; i < 1000; i += 1) { count.fetch_add(1, atomic::Ordering::Relaxed); }
}
i32 main() {
    auto count = atomic::Atomic::new(0);
    scope {
        auto a = spawn bump(&count);
        auto b = spawn bump(&count);
        auto c = spawn bump(&count);
        bump(&count);
        match (move a) { Result::Ok(t) => { t.join(); }, Result::Err(_) => { bump(&count); } };
        match (move b) { Result::Ok(t) => { t.join(); }, Result::Err(_) => { bump(&count); } };
        match (move c) { Result::Ok(t) => { t.join(); }, Result::Err(_) => { bump(&count); } };
    }
    return if (count.load(atomic::Ordering::SeqCst) == 4000) { 0 } else { 71 };
}
"#;

#[test]
fn shared_atomic_counter_executes_on_managed_tasks() {
    for optimization in [Optimization::O0, Optimization::O2] {
        if let Some(options) = options(Runtime::Llam, optimization) {
            Image::new().execute(SHARED, &options);
        }
    }
}

#[test]
fn atomic_public_contracts_export_with_std() {
    use cavo_compiler::modular::capsule::{self, Source};
    capsule::build_with_std(vec![Source {
        name: "counter.cavo".into(),
        text: "module counter; @effects(write_memory) pub i32 read(&std::sync::atomic::Atomic<i32> value) { return value.load(std::sync::atomic::Ordering::Acquire); }".into(),
    }]).unwrap();
}
