use cavo_compiler::{
    Compilation,
    native::{self, Options, OutputKind, Runtime},
};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target/native-tests");
        std::fs::create_dir_all(&root).unwrap();
        let path = root.join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn executable(&self) -> PathBuf {
        self.0.join(if cfg!(windows) {
            "program.exe"
        } else {
            "program"
        })
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn llvm() -> Option<PathBuf> {
    let explicit = std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from);
    let required = explicit.is_some() || std::env::var_os("CAVO_NATIVE_REQUIRED").is_some();
    let root = explicit.or_else(|| {
        ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
            .map(PathBuf::from)
            .into_iter()
            .find(|root| root.join("llc").is_file())
    });
    let root = root.filter(|root| {
        Command::new(root.join(if cfg!(windows) { "llc.exe" } else { "llc" }))
            .arg("--version")
            .output()
            .is_ok_and(|output| {
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout)
                        .split_whitespace()
                        .any(|word| word == native::LLVM_VERSION)
            })
    });
    assert!(
        root.is_some() || !required,
        "native tests require LLVM 23.1.2"
    );
    root
}

fn parsed(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("native.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn run(source: &str, expected: i32) {
    run_at(source, expected, native::Optimization::O2);
}

fn run_at(source: &str, expected: i32, optimization: native::Optimization) {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation = parsed(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let options = Options {
        optimization,
        runtime: Runtime::None,
        llvm_bin: Some(llvm_bin),
        ..Options::default()
    };
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    let result = Command::new(fixture.executable()).output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(expected),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn native_integer_calls_branches_and_loops() {
    run(
        "i32 twice(i32 n) { return n * 2; } i32 main() { i32 n = 0; for (i32 i = 0; i < 6; i += 1) { n += twice(i); } return n; }",
        30,
    );
}

#[test]
fn native_o0_and_o2_preserve_values_and_defined_traps() {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_at(
            "i32 main() { i32 n = 0; for (i32 i = 0; i < 4; i += 1) { n += i; } return n; }",
            6,
            optimization,
        );
        for source in [
            "i32 add(i32 n) { return n + 1; } i32 main() { return add(2147483647); }",
            "i32 div(i32 n, i32 d) { return n / d; } i32 main() { return div(3, 0); }",
            "i32 shift(i32 n, i32 bits) { return n << bits; } i32 main() { return shift(1, 32); }",
            "i32 get(usize n) { i32[2] data = [1, 2]; return data[n]; } i32 main() { return get(2); }",
        ] {
            let fixture = Fixture::new();
            let mut compilation = parsed(source);
            let mut program = compilation
                .check_executable()
                .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
            let options = Options {
                optimization,
                llvm_bin: Some(llvm_bin.clone()),
                runtime: Runtime::None,
                ..Options::default()
            };
            native::build(
                &mut program,
                &compilation.symbols,
                &options,
                OutputKind::Executable,
                &fixture.executable(),
            )
            .unwrap();
            let result = Command::new(fixture.executable()).output().unwrap();
            assert!(
                !result.status.success(),
                "accepted trap at {optimization:?}: {source}"
            );
            assert!(String::from_utf8_lossy(&result.stderr).contains("E-RUNTIME-CHECK"));
        }
    }
}

#[test]
fn raw_llvm_ir_does_not_invent_alias_range_or_arithmetic_facts() {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    let mut compilation = parsed(
        "i32 add(&mut i32 first, &i32 second) { return *first + *second; } i32 main() { i32 a = 1; i32 b = 2; return add(&mut a, &b); }",
    );
    let mut program = compilation.check_executable().unwrap();
    let ir = native::llvm_ir(
        &mut program,
        &compilation.symbols,
        &Options {
            llvm_bin: Some(llvm_bin),
            ..Options::default()
        },
    )
    .unwrap();
    for unproved in [
        " noalias ",
        "getelementptr inbounds",
        " add nsw ",
        " add nuw ",
        " shl nsw ",
        " shl nuw ",
    ] {
        assert!(
            !ir.contains(unproved),
            "unproved fact in emitted IR: {unproved}"
        );
    }
}

const AGGREGATE_ALIASES: &str = r#"
    struct Packet { u8[8] bytes; }

    bool overlaps(&[u8] bytes) {
        auto left = match (slice::range(bytes, 0, 4)) {
            Option::Some(value) => value, _ => { return false; },
        };
        auto right = match (slice::range(bytes, 2, 6)) {
            Option::Some(value) => value, _ => { return false; },
        };
        return left[2] == right[0] && right[1] == left[3] &&
               !slice::eq_bytes(left, right) && !slice::eq_bytes(right, left) &&
               slice::eq_bytes(left, left);
    }

    i32 main() {
        auto data = [Packet { bytes: [1, 2, 3, 4, 5, 6, 7, 8] },
                     Packet { bytes: [8, 7, 6, 5, 4, 3, 2, 1] }];
        slice::swap(&mut data, 0, 0);
        slice::swap(&mut data, 0, 1);
        if (data[0].bytes[0] != 8 || !overlaps(&data[1].bytes)) { return 1; }
        slice::swap(&mut data, 1, 0);
        return if (overlaps(&data[0].bytes) && data[1].bytes[0] == 8) { 42 } else { 2 };
    }
"#;

#[test]
fn aliasing_slices_and_aggregate_moves_preserve_defined_values() {
    let mut compilation = parsed_standard(AGGREGATE_ALIASES);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let ir = cavo_compiler::codegen::emit(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap()
    .llvm_ir;
    assert!(ir.contains("load b64,") && ir.contains("store b64 "));
    assert!(!ir.contains("llvm.memcpy") && !ir.contains(" noalias "));

    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        let fixture = Fixture::new();
        if standard_build(AGGREGATE_ALIASES, &fixture, optimization) {
            let result = Command::new(fixture.executable()).output().unwrap();
            assert_eq!(result.status.code(), Some(42), "{optimization:?}");
        }
        run_standard_managed(AGGREGATE_ALIASES, 42, optimization);
    }
}

#[test]
fn managed_aggregate_copies_preserve_references_padding_and_tail_bytes() {
    let source = r#"
        struct Packet<'a> { u8 tag; &'a i32 value; u8[31] bytes; }
        @packed struct Packed { u8[255] bytes; }
        struct Large { u8[257] bytes; }

        i32 main() {
            i32 value = 19;
            auto packet = Packet { tag: 3, value: &value, bytes: [5u8; 31] };
            auto moved = move packet;
            auto packed = Packed { bytes: [7u8; 255] };
            auto packed_moved = move packed;
            auto large = Large { bytes: [8u8; 257] };
            auto large_moved = move large;
            return *moved.value + (moved.tag as i32) + (moved.bytes[30] as i32)
                + (packed_moved.bytes[254] as i32) + (large_moved.bytes[256] as i32);
        }
    "#;
    let mut compilation = parsed_standard(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let ir = cavo_compiler::codegen::emit(
        &mut program,
        &compilation.symbols,
        "aarch64-unknown-linux-gnu",
    )
    .unwrap()
    .llvm_ir;
    for ty in ["b128", "b64", "b32", "b16", "b8"] {
        assert!(ir.contains(&format!("load {ty},")));
        assert!(ir.contains(&format!("store {ty} ")));
    }
    assert!(ir.lines().any(|line| {
        line.contains("call void @llvm.memmove.") && line.contains("i64 257, i1 false")
    }));

    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_standard_managed(source, 42, optimization);
    }
}

#[test]
fn overlapping_mutable_aggregate_references_and_untyped_clones_are_rejected() {
    let cases = [
        (
            "auto bytes = [1u8, 2, 3]; mem::swap(&mut bytes, &mut bytes); return 0;",
            "E-BORROW-CONFLICT",
        ),
        (
            "auto packet = Packet { bytes: [1, 2, 3, 4] };
             contract { auto duplicate = ptr::read(ptr::as_ptr(&packet));
                        return (packet.bytes[0] + duplicate.bytes[0]) as i32; }",
            "E-TRAIT-BOUND",
        ),
    ];
    for (body, code) in cases {
        let mut compilation = parsed_standard(&format!(
            "struct Packet {{ u8[4] bytes; }} i32 main() {{ {body} }}"
        ));
        assert!(compilation.check_executable().is_none());
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn native_nominal_moves_and_explicit_copies_preserve_value_storage() {
    run(
        "struct Data { i32 value; } i32 main() { Data first = Data { value: 3 }; Data second = move first; return second.value + second.value; }",
        6,
    );
    run(
        "@lang(copy) trait Copy {} struct Data { i32 value; } impl Copy for Data {} i32 main() { Data first = Data { value: 3 }; Data second = first; return first.value + second.value; }",
        6,
    );
}

#[test]
fn native_user_drop_and_owned_iteration_reclaim_each_initialized_element_once() {
    run(
        "@lang(drop) trait Drop { void drop(&mut self); } struct Mark<'a> { &'a mut i32 counter; } impl<'a> Drop for Mark<'a> { void drop(&mut self) { *self.counter += 1; } } i32 main() { i32 a = 0; i32 b = 0; i32 c = 0; { Mark[3] marks = [Mark { counter: &mut a }, Mark { counter: &mut b }, Mark { counter: &mut c }]; for (auto mark in move marks) { break; } } return a + b + c; }",
        3,
    );
}

#[test]
fn native_generic_drop_row_preserves_implicit_cleanup() {
    let source = r#"
        struct Mark<'a> { &'a mut i32 count; }
        impl<'a> Drop for Mark<'a> {
            void drop(&mut self) { *self.count += 1; }
        }
        @effects(drop(T)) @bounded void dispose<T>(T value) {}
        i32 main() {
            i32 count = 0;
            dispose(Mark { count: &mut count });
            return count;
        }
    "#;
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_standard_managed(source, 1, optimization);
    }
}

#[test]
fn native_heap_intrinsics_preserve_typed_initialization_and_free() {
    run(
        "@lang(copy) trait Copy {} @intrinsic(allocate) ptr<T> allocate<T>(usize count); @intrinsic(ptr_initialize) void initialize<T>(ptr<T> p, T value); @intrinsic(ptr_read) T read<T: Copy>(ptr<T> p); @intrinsic(deallocate) void release<T>(ptr<T> p); i32 main() { contract { auto p = allocate::<i32>(1); initialize(p, 19); i32 value = read(p); release(p); return value; } }",
        19,
    );
}

fn parsed_standard(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("stdlib-native.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn standard_build(source: &str, fixture: &Fixture, optimization: native::Optimization) -> bool {
    let Some(llvm_bin) = llvm() else {
        return false;
    };
    let mut compilation = parsed_standard(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    native::build(
        &mut program,
        &compilation.symbols,
        &Options {
            llvm_bin: Some(llvm_bin),
            runtime: Runtime::None,
            optimization,
            ..Options::default()
        },
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    true
}

fn run_standard_managed(source: &str, expected: i32, optimization: native::Optimization) {
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation = parsed_standard(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let options = Options {
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(llam_sdk),
        optimization,
        ..Options::default()
    };
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    let result = Command::new(fixture.executable()).output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(expected),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn standard_managed_mutable_slices_heap_ownership_and_pointer_const_execute() {
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_standard_managed(
            "i32 main() { i32[1] data = [0]; match (slice::get_mut(&mut data, 0)) { Option::Some(value) => { *value = 50; }, Option::None => {} }; return data[0]; }",
            50,
            optimization,
        );
        run_standard_managed(
            "@intrinsic(allocate) ptr<T> allocate<T>(usize count); @intrinsic(deallocate) void release<T>(ptr<T> p); i32 main() { contract { auto p = allocate::<i32>(1); ptr::initialize(p, 50); auto q = ptr::offset(p, 0); i32 copy = ptr::read(ptr::offset_const(q, 0)); i32 value = ptr::take(p); release(p); return value + copy - 50; } }",
            50,
            optimization,
        );
    }
}

#[test]
#[cfg(unix)]
fn standard_managed_exit_status_keeps_the_platform_low_byte() {
    run_standard_managed("i32 main() { return 1233; }", 209, native::Optimization::O2);
}

const CONSUMED_STAMP: &str = r#"
struct Stamp<'a> { &'a mut i32 count; i32 code; }
impl<'a> Drop for Stamp<'a> {
    @effects(write_memory) @bounded void drop(&mut self) { *self.count += 100; }
}

@effects() @bounded
i32 borrow_call<F>(&F cb) where F: Fn() -> i32 @effects() @bounded {
    return cb();
}

@effects(write_memory, poll, cancel, drop(F)) @bounded
i32 consume_call<F>(F cb) where F: FnOnce() -> i32 @effects(write_memory) @bounded {
    return cb();
}

i32 main() {
    i32 count = 0;
    auto stamp = Stamp { count: &mut count, code: 7 };
    auto cb = [move stamp]() -> i32 @effects() @bounded { return stamp.code; };
    i32 shared = borrow_call(&cb);
    i32 consumed = consume_call(move cb);
    return if (shared == 7 && consumed == 7 && count == 100) { 0 } else { 1 };
}
"#;

#[test]
fn consuming_closure_adapter_drops_the_owned_capture_once() {
    let missing_drop = CONSUMED_STAMP.replace(
        "@effects(write_memory, poll, cancel, drop(F))",
        "@effects(write_memory, poll, cancel)",
    );
    let mut compilation = parsed_standard(&missing_drop);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-EFFECT-REFINE")
    );

    let mutable = CONSUMED_STAMP
        .replace(
            "auto cb = [move stamp]() -> i32 @effects() @bounded { return stamp.code; };",
            "i32 calls = 0; auto cb = [move stamp, &mut calls]() -> i32 @effects(write_memory) @bounded { calls += 1; return stamp.code; };",
        )
        .replace("borrow_call(&cb)", "cb()")
        .replace("count == 100", "count == 100 && calls == 2");
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_standard_managed(CONSUMED_STAMP, 0, optimization);
        run_standard_managed(&mutable, 0, optimization);
    }
}

const GENERIC_CONSUMED_CAPTURE: &str = r#"
effect Mutation = effect(write_memory);
struct Counted<'a> { &'a mut i32 count; }
impl<'a> Drop for Counted<'a> {
    @effects(write_memory) @bounded void drop(&mut self) { *self.count += 1; }
}

@effects(E, drop(F), poll, cancel) @bounded
i32 consume<F, effect E>(F cb) where F: FnOnce() -> i32 @effects(E) @bounded {
    return cb();
}

@effects(E, drop(F)) @bounded
i32 consume_bounded<F, effect E>(F cb)
    where F: FnOnce() -> i32 @effects(E) @bounded, E: effect(write_memory) {
    return cb();
}

@effects(drop(T), poll, cancel)
i32 wrap<T>(T captured) {
    auto cb = [move captured]() -> i32 @effects() @bounded { return 7; };
    return consume(move cb);
}

@effects(Mutation) @bounded
i32 good_bounded(&mut i32 count) {
    auto fixed = Counted { count: move count };
    auto cb = [move fixed]() -> i32 @effects() @bounded { return 8; };
    return consume_bounded(move cb);
}

i32 main() {
    i32 count = 0;
    i32 value = wrap(Counted { count: &mut count });
    i32 bounded = good_bounded(&mut count);
    return if (value == 7 && bounded == 8 && count == 2) { 0 } else { 1 };
}
"#;

#[test]
fn generic_consuming_closures_preserve_the_capture_drop_row() {
    for source in [
        GENERIC_CONSUMED_CAPTURE.replace("drop(T), poll", "poll"),
        GENERIC_CONSUMED_CAPTURE
            .replace("E: effect(write_memory)", "E: effect(write_memory, panic)"),
    ] {
        let mut compilation = parsed_standard(&source);
        assert!(compilation.check_mir().is_none());
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-EFFECT-REFINE")
        );
    }
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        run_standard_managed(GENERIC_CONSUMED_CAPTURE, 0, optimization);
    }
}

#[test]
fn managed_frame_heap_facts_do_not_make_raw_inputs_or_non_send_contents_transferable() {
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    for source in [
        "ptr<i32> unknown(ptr<i32> p) { return p; } i32 main() { return 0; }",
        "@intrinsic(allocate) ptr<T> allocate<T>(usize count); @intrinsic(deallocate) void release<T>(ptr<T> p); i32 main() { contract { auto p = allocate::<i32>(1); release(p); ptr<const i32> stale = p; return 0; } }",
        "@thread_bound struct Local { i32 n; } @intrinsic(allocate) ptr<T> allocate<T>(usize count); @intrinsic(deallocate) void release<T>(ptr<T> p); i32 main() { contract { auto p = allocate::<Local>(1); ptr::initialize(p, Local { n: 50 }); Local value = ptr::take(p); release(p); return value.n; } }",
    ] {
        let fixture = Fixture::new();
        std::fs::write(fixture.executable(), b"previous artifact").unwrap();
        let mut compilation = parsed_standard(source);
        let mut program = compilation
            .check_monomorphized()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let options = Options {
            llvm_bin: Some(llvm_bin.clone()),
            llam_sdk: Some(llam_sdk.clone()),
            ..Options::default()
        };
        let error = native::build(
            &mut program,
            &compilation.symbols,
            &options,
            OutputKind::Executable,
            &fixture.executable(),
        )
        .err()
        .unwrap();
        assert_eq!(error.code, "E-CODEGEN-FRAME", "{error}");
        assert_eq!(
            std::fs::read(fixture.executable()).unwrap(),
            b"previous artifact"
        );
    }
}

#[test]
fn native_standard_core_moves_optional_slices_and_reports_assertion_locations() {
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        let fixture = Fixture::new();
        if !standard_build(
            "struct Token { i32 value; } i32 main() { Token a = Token { value: 20 }; Token b = Token { value: 42 }; mem::swap(&mut a, &mut b); Token old = mem::replace(&mut b, Token { value: 7 }); assert(old.value == 20, \"exchange lost its input\"); i32[2] data = [0, a.value]; return match (slice::get(&data, 1)) { Option::Some(value) => *value, Option::None => 0 }; }",
            &fixture,
            optimization,
        ) {
            return;
        }
        let result = Command::new(fixture.executable()).output().unwrap();
        assert_eq!(
            result.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let fixture = Fixture::new();
        assert!(standard_build(
            "i32 main() {\n    assert(false, \"assertion from user source\");\n    return 0;\n}",
            &fixture,
            optimization
        ));
        let result = Command::new(fixture.executable()).output().unwrap();
        assert!(!result.status.success());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            error.contains("assertion from user source")
                && error.contains("stdlib-native.cavo:2:5"),
            "{error}"
        );
    }
}

const TASKS: &str = "@lang(result) enum Outcome<T,E> { Ok(T), Err(E) } @lang(task) struct Work<'scope,T> {} @lang(spawn_error) struct Admission<F> { F capture; } @lang(task_error) enum Fault { Cancelled, Panicked }";

fn scoped_program() -> Compilation {
    parsed(&format!(
        "{TASKS} void child(&i32 value) {{ i32 n = *value; }} void main() {{ i32 value = 1; scope {{ auto receipt = spawn child(&value); }} }}"
    ))
}

#[test]
fn scoped_tasks_without_the_runtime_preserve_the_previous_artifact() {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    let fixture = Fixture::new();
    std::fs::write(fixture.executable(), b"previous artifact").unwrap();
    let mut compilation = scoped_program();
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let options = Options {
        c_objects: Vec::new(),
        llvm_bin: Some(llvm_bin),
        runtime: Runtime::None,
        ..Options::default()
    };
    let error = native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .err()
    .unwrap();
    assert_eq!(error.code, "E-RUNTIME-SCOPE");
    assert_eq!(
        std::fs::read(fixture.executable()).unwrap(),
        b"previous artifact"
    );
}

#[test]
fn scoped_borrows_require_runtime_barrier() {
    let mut compilation = scoped_program();
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    let options = Options {
        c_objects: Vec::new(),
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(llam_sdk),
        runtime: Runtime::Llam,
        optimization: native::Optimization::O2,
        sanitizer: native::Sanitizer::None,
    };
    let fixture = Fixture::new();
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .expect("the required scoped lifetime barrier must work before 0.1 release");
    assert!(
        Command::new(fixture.executable())
            .status()
            .unwrap()
            .success()
    );
}

#[test]
fn incompatible_sdk_profile_is_rejected_before_any_output_is_published() {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    let fixture = Fixture::new();
    let sdk = fixture.0.join("bad-sdk");
    std::fs::create_dir(&sdk).unwrap();
    std::fs::write(
        sdk.join("cavo-sdk.json"),
        "{\"schema\":1,\"runtime\":\"2.0.0\",\"revision\":\"wrong\",\"llvm\":\"23.1.2\"}",
    )
    .unwrap();
    let mut compilation = parsed("i32 main() { return 0; }");
    let mut program = compilation.check_executable().unwrap();
    let options = Options {
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(sdk),
        c_objects: Vec::new(),
        runtime: Runtime::Llam,
        optimization: native::Optimization::O2,
        sanitizer: native::Sanitizer::None,
    };
    let error = native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .err()
    .unwrap();
    assert_eq!(error.code, "E-LLAM-SDK");
    assert!(!fixture.executable().exists());
}

#[test]
fn native_aggregate_and_enum_layouts_preserve_payload_offsets() {
    run(
        "enum Choice { No, Yes(i32) } struct Pair { byte tag; Choice choice; } i32 main() { Pair pair = Pair { tag: 1, choice: Choice::Yes(37) }; return match (pair.choice) { Choice::Yes(value) => value, Choice::No => 0 }; }",
        37,
    );
}

#[test]
fn native_arrays_slices_and_owned_iteration() {
    run(
        "i32 first(&[i32] values) { return values[1]; } i32 main() { i32[3] values = [2, 7, 4]; i32 n = first(&values); for (auto value in move values) { n += value; } return n; }",
        20,
    );
}

#[test]
fn native_scalar_contract_failure_is_fatal() {
    let Some(llvm_bin) = llvm() else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation = parsed(
        "i32 positive(i32 n) requires (n > 0) { return n; } i32 main() { return positive(0); }",
    );
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let options = Options {
        runtime: Runtime::None,
        llvm_bin: Some(llvm_bin),
        ..Options::default()
    };
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    let result = Command::new(fixture.executable()).output().unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("E-RUNTIME-CHECK"));
}

fn managed_sdk() -> Option<PathBuf> {
    use std::sync::OnceLock;
    static SDK: OnceLock<PathBuf> = OnceLock::new();
    if let Some(path) = std::env::var_os("CAVO_LLAM_SDK") {
        return Some(PathBuf::from(path));
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let source = root.parent().unwrap().join("LLAM");
    let build = source.join("build-async-all-os");
    if !build.join("llam_managed_pass.so").is_file() {
        assert!(
            std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "managed tests require a qualified LLAM SDK"
        );
        return None;
    }
    Some(
        SDK.get_or_init(|| {
            let destination = root
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY);
            native::prepare_sdk(&source, &build, &destination).unwrap();
            destination
        })
        .clone(),
    )
}

#[test]
fn qualified_llam_runs_the_generated_entry_without_a_compatibility_fallback() {
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation =
        parsed("i32 twice(i32 n) { return n + n; } i32 main() { return twice(21); }");
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let options = Options {
        runtime: Runtime::Llam,
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(llam_sdk),
        c_objects: Vec::new(),
        optimization: native::Optimization::O2,
        sanitizer: native::Sanitizer::None,
    };
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    let result = Command::new(fixture.executable())
        .env("CAVO_RUNTIME_STATS", "1")
        .output()
        .unwrap();
    assert_eq!(
        result.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        !result.stderr.is_empty(),
        "the real runtime must supply its statistics"
    );
}

#[test]
fn managed_o0_is_qualified_without_repeating_the_ir_pass() {
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation = parsed("i32 main() { i32 value = 21; return value + value; }");
    let mut program = compilation.check_executable().unwrap();
    let options = Options {
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(llam_sdk),
        optimization: native::Optimization::O0,
        ..Options::default()
    };
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    let before = std::fs::read(fixture.executable()).unwrap();
    assert!(native::verify_image(&fixture.executable(), &options).unwrap() > 0);
    assert_eq!(
        before,
        std::fs::read(fixture.executable()).unwrap(),
        "verification modified the sealed image"
    );
    let result = Command::new(fixture.executable()).output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn managed_image_verifier_rejects_missing_or_corrupted_seals() {
    let (Some(llvm_bin), Some(llam_sdk)) = (llvm(), managed_sdk()) else {
        return;
    };
    let fixture = Fixture::new();
    let mut compilation = parsed("i32 main() { return 42; }");
    let mut program = compilation.check_executable().unwrap();
    let mut options = Options {
        llvm_bin: Some(llvm_bin),
        llam_sdk: Some(llam_sdk.clone()),
        ..Options::default()
    };
    options.runtime = Runtime::None;
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    assert_eq!(
        native::verify_image(&fixture.executable(), &options)
            .unwrap_err()
            .code,
        "E-LLAM-VERIFY"
    );
    options.runtime = Runtime::Llam;
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.executable(),
    )
    .unwrap();
    corrupt_managed_identity(&fixture.executable(), &llam_sdk);
    assert_eq!(
        native::verify_image(&fixture.executable(), &options)
            .unwrap_err()
            .code,
        "E-LLAM-VERIFY"
    );
    resign_fixture(&fixture.executable());
    let result = Command::new(fixture.executable()).output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(125),
        "runtime admitted a stale image identity"
    );
    assert!(String::from_utf8_lossy(&result.stderr).contains("E-RUNTIME-START"));
}

fn resign_fixture(image: &Path) {
    if cfg!(target_os = "macos") {
        let result = Command::new("/usr/bin/codesign")
            .args(["--force", "--sign", "-"])
            .arg(image)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

fn corrupt_managed_identity(image: &Path, sdk: &Path) {
    // Use the pinned LLPM2 parser to locate the seal; never guess an ELF/Mach-O
    // section offset or change the SDK/runtime dependency itself.
    let script = r#"
import importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location('llam_verify_fixture', sys.argv[1])
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
path = Path(sys.argv[2])
image = module.read_image(path)
records = module.parse_records(image)
data = bytearray(image.data)
data[records[0].file_offset + 104] ^= 1
path.write_bytes(data)
"#;
    let result = Command::new("python3")
        .args(["-B", "-c", script])
        .arg(sdk.join("libexec/llam/managed_verify.py"))
        .arg(image)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
