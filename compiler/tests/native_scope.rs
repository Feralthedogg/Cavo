use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind},
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let path = root.join(format!(
            "native-scope-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn build(&self, source: &str, optimization: Optimization) -> Option<PathBuf> {
        let options = native_options(optimization)?;
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(self.0.join("scope.cavo"), source.into())
            .unwrap();
        compilation.parse(file);
        let mut program = compilation.check_executable().unwrap_or_else(|| {
            panic!("{:#?}", compilation.diagnostics);
        });
        let executable = self.0.join(if cfg!(windows) {
            "program.exe"
        } else {
            "program"
        });
        native::build(
            &mut program,
            &compilation.symbols,
            &options,
            OutputKind::Executable,
            &executable,
        )
        .unwrap_or_else(|error| {
            panic!("{error}");
        });
        Some(executable)
    }
}
fn native_options(optimization: Optimization) -> Option<Options> {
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
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "native scope tests require qualified LLVM and LLAM SDK"
        );
        return None;
    }
    Some(Options {
        llvm_bin: llvm,
        llam_sdk: Some(sdk),
        optimization,
        ..Options::default()
    })
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn run(source: &str, expected: i32) {
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, optimization) else {
            return;
        };
        execute(&executable, expected);
    }
}

fn execute(executable: &Path, expected: i32) {
    let mut child = Command::new(executable)
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(expected));
            break;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("native scope program did not terminate");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn scoped_join_and_borrowed_children_execute() {
    run(
        "i32 child(i32 n) { return n + 1; } i32 main() { scope { auto a = spawn child(41); return match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, Result::Err(_) => 81 }, Result::Err(_) => 82 }; } }",
        42,
    );
    run(
        "void child(&mut i32 n) { *n = 5; } i32 main() { i32 n = 0; scope { auto a = spawn child(&mut n); } return n; }",
        5,
    );
}

#[test]
fn disjoint_children_allow_wildcard_parent_fallback() {
    run(
        "void fill(&mut i32[4] values, i32 base) { for (usize i = 0; i < 4; i += 1) { values[i] = base; } } i32 main() { i32[4] left = [0; 4]; i32[4] right = [0; 4]; scope { auto l = spawn fill(&mut left, 11); auto r = spawn fill(&mut right, 22); match (move l) { Result::Ok(t) => { auto done = t.join(); }, Result::Err(_) => { fill(&mut left, 11); } }; match (move r) { Result::Ok(t) => { auto done = t.join(); }, Result::Err(_) => { fill(&mut right, 22); } }; } return left[0] + left[3] + right[0] + right[3]; }",
        66,
    );
}

#[test]
fn scalar_loop_values_and_reference_copies_execute_without_foreign_copy_boundaries() {
    run(
        "i32 main() { i32 total = 0; for (i32 i = 0; i < 1000000; i += 1) { total += i & 1; } &mut i32 result = &mut total; *result += 43; return total % 200; }",
        43,
    );
}

#[test]
fn scoped_panic_return_and_repeated_drain_execute() {
    run(
        "i32 child() { panic(\"child panic\"); return 0; } i32 main() { scope { auto a = spawn child(); return match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(_) => 81, Result::Err(task::TaskError::Panicked) => 53, Result::Err(_) => 82 }, Result::Err(_) => 83 }; } }",
        53,
    );
    run(
        "void child() {} i32 main() { scope { auto a = spawn child(); return 51; } }",
        51,
    );
    run(
        "void child(&mut i32 n) { *n += 1; } i32 main() { i32 n = 0; for (i32 i = 0; i < 20; i += 1) { scope { auto a = spawn child(&mut n); } } return n + 20; }",
        40,
    );
}

#[test]
fn plain_and_task_result_destructors_execute() {
    run(
        "struct Quiet { i32 value; } impl Drop for Quiet { void drop(&mut self) { self.value = 0; } } Quiet make() { return Quiet { value: 3 }; } i32 main() { { Quiet q = make(); } return 33; }",
        33,
    );
    run(
        "struct Note<'a> { &'a mut i32 target; } impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.target = 47; } } Note<'a> make<'a>(&'a mut i32 target) { return Note { target: move target }; } i32 main() { i32 n = 0; scope { auto a = spawn make(&mut n); } return n; }",
        47,
    );
}

#[test]
fn result_and_capture_ownership_is_destroyed_exactly_once() {
    let declarations = "struct Note<'a> { &'a mut i32 count; } impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.count += 1; } } Note<'a> child<'a>(Note<'a> value) { return move value; }";
    run(
        &format!(
            "{declarations} i32 main() {{ i32 n = 0; scope {{ auto r = spawn child(Note {{ count: &mut n }}); }} return n + 40; }}"
        ),
        41,
    );
    run(
        &format!(
            "{declarations} i32 main() {{ i32 n = 0; scope {{ auto r = spawn child(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ auto result = t.join(); }}, Result::Err(_) => {{}} }}; }} return n + 40; }}"
        ),
        41,
    );
    run(
        &format!(
            "{declarations} i32 main() {{ i32 n = 0; scope {{ auto r = spawn child(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ t.ignore_result(); }}, Result::Err(_) => {{}} }}; }} return n + 40; }}"
        ),
        41,
    );
}

#[test]
fn cpu_only_children_and_nested_cancellation_terminate() {
    run(
        "void spin() { while (true) {} } i32 main() { scope { auto r = spawn spin(); match (move r) { Result::Ok(t) => { t.cancel(); return match (t.join()) { Result::Err(task::TaskError::Cancelled) => 57, _ => 81 }; }, Result::Err(_) => { return 82; } }; return 83; } }",
        57,
    );
    run(
        "void spin() { while (true) {} } void outer() { scope { auto r = spawn spin(); match (move r) { Result::Ok(t) => { auto result = t.join(); }, Result::Err(_) => {} }; } } i32 main() { scope { auto r = spawn outer(); match (move r) { Result::Ok(t) => { t.cancel(); return match (t.join()) { Result::Err(task::TaskError::Cancelled) => 58, _ => 81 }; }, Result::Err(_) => { return 82; } }; return 83; } }",
        58,
    );
}

#[test]
fn scheduled_notify_and_cancel_leave_one_capture_drop() {
    run(
        r#"
        import std::sync;
        import std::task;

        struct Capture<'a> { &'a mut i32 drops; }
        impl<'a> Drop for Capture<'a> {
            @effects(write_memory) @bounded
            void drop(&mut self) { *self.drops += 1; }
        }

        void worker(&sync::Mutex<bool> ready, &sync::Condvar changed, Capture capture) {
            auto guard = ready.lock();
            *guard.get_mut() = true;
            changed.notify_all();
            loop { guard = changed.wait(move guard); }
        }

        Result<i32, AllocError> exercise(bool notify_first) {
            auto ready = sync::Mutex::new(false)?;
            auto changed = sync::Condvar::new()?;
            i32 drops = 0;
            bool cancelled = false;
            scope {
                auto child = match (spawn worker(&ready, &changed, Capture { drops: &mut drops })) {
                    .Ok(child) => move child,
                    .Err(_) => { return Ok(1); }
                };
                {
                    auto guard = ready.lock();
                    while (!*guard.get()) { guard = changed.wait(move guard); }
                    if (notify_first) { changed.notify_one(); child.cancel(); }
                    else { child.cancel(); changed.notify_one(); }
                }
                cancelled = match (child.join()) { .Err(.Cancelled) => true, _ => false };
            }
            return Ok(if (cancelled && drops == 1) { 0 } else { 2 });
        }

        i32 main() {
            for (usize i = 0; i < 32; i += 1) {
                match (exercise((i & 1) == 0)) { .Ok(0) => {}, _ => { return 1; } }
            }
            return 0;
        }
        "#,
        0,
    );
}

#[test]
fn task_handles_and_reference_results_cross_source_calls() {
    run(
        "i32 child() { return 42; } i32 finish<'s>(task::Task<'s, i32> task) { return match (task.join()) { Result::Ok(n) => n, Result::Err(_) => 81 }; } i32 main() { scope { auto a = spawn child(); return match (move a) { Result::Ok(t) => finish(move t), Result::Err(_) => 82 }; } }",
        42,
    );
    run(
        "&'a mut i32 child<'a>(&'a mut i32 n) { return move n; } i32 main() { i32 n = 0; scope { auto a = spawn child(&mut n); match (move a) { Result::Ok(t) => { match (t.join()) { Result::Ok(value) => { *value = 49; }, Result::Err(_) => {} }; }, Result::Err(_) => {} }; } return n; }",
        49,
    );
}

#[test]
fn reference_results_remain_writable_through_a_join_helper() {
    run(
        r#"
        &'a mut i32 child<'a>(&'a mut i32 n) { return move n; }
        Result<&'a mut i32, task::TaskError> finish<'s, 'a>(task::Task<'s, &'a mut i32> t) {
            return t.join();
        }
        i32 main() {
            i32 n = 0;
            scope {
                auto a = spawn child(&mut n);
                match (move a) {
                    Result::Ok(t) => {
                        match (finish(move t)) {
                            Result::Ok(value) => { *value = 49; },
                            Result::Err(_) => {}
                        };
                    },
                    Result::Err(_) => {}
                };
            }
            return n;
        }
    "#,
        49,
    );
}

#[test]
fn failed_capture_cleanup_allows_the_next_joined_iteration() {
    for arm in [
        "Result::Err(_) => { failed += 1; }",
        "Result::Err(_) => {}",
        "Result::Err(error) => { failed += 1; }",
    ] {
        run(
            &format!(
                r#"
            void bump(&mut i32[256] slots, usize index) {{ slots[index] = 1; }}
            i32 main() {{
                i32[256] slots = [0; 256];
                i32 failed = 0;
                scope {{
                    for (usize i = 0; i < 256; i += 1) {{
                        auto child = spawn bump(&mut slots, i);
                        match (move child) {{
                            Result::Ok(t) => {{ auto joined = t.join(); }},
                            {arm}
                        }};
                    }}
                }}
                if (failed != 0) {{ return 93; }}
                for (usize i = 0; i < 256; i += 1) {{ if (slots[i] != 1) {{ return 94; }} }}
                return 77;
            }}
        "#
            ),
            77,
        );
    }
}

#[test]
fn repeated_same_scope_spawns_keep_shared_multi_and_unjoined_results_stable() {
    let cases = [
        (
            "i32 child(i32 n) { return n * n; } i32 main() { i32 n = 0; scope { auto a = spawn child(3); auto b = spawn child(4); auto c = spawn child(5); n += match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(v) => v, _ => 81 }, _ => 82 }; n += match (move b) { Result::Ok(t) => match (t.join()) { Result::Ok(v) => v, _ => 83 }, _ => 84 }; n += match (move c) { Result::Ok(t) => match (t.join()) { Result::Ok(v) => v, _ => 85 }, _ => 86 }; } return n; }",
            50,
        ),
        (
            "i32 sum(&i32[4] values, usize from) { return values[from] + values[from + 1]; } i32 main() { i32[4] data = [1, 2, 3, 4]; i32 n = 0; scope { auto a = spawn sum(&data, 0); auto b = spawn sum(&data, 2); n += match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(v) => v, _ => 81 }, _ => 82 }; n += match (move b) { Result::Ok(t) => match (t.join()) { Result::Ok(v) => v, _ => 83 }, _ => 84 }; } return n; }",
            10,
        ),
        (
            "void child(&mut i32 n, i32 value) { *n = value; } i32 main() { i32 a = 0; i32 b = 0; scope { auto first = spawn child(&mut a, 10); auto second = spawn child(&mut b, 20); } return a + b; }",
            30,
        ),
    ];
    for (source, expected) in cases {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, optimization) else {
                return;
            };
            for _ in 0..200 {
                execute(&executable, expected);
            }
        }
    }
}
