//! Faults are injected into a test artifact before the normal LLVM/managed
//! pipeline. Production code has no failure switches or replacement runtime.
use super::*;
#[cfg(all(unix, target_arch = "aarch64"))]
#[path = "task_tests/aarch64.rs"]
mod aarch64;
#[path = "task_tests/channel.rs"]
mod channel;
#[path = "task_tests/collections.rs"]
mod collections;
#[path = "task_tests/db.rs"]
mod db;
#[path = "task_tests/executor.rs"]
mod executor;
#[path = "task_tests/hardening.rs"]
mod hardening;
#[path = "task_tests/locks.rs"]
mod locks;
#[cfg(any(unix, windows))]
#[path = "task_tests/preemption.rs"]
mod preemption;
#[cfg(any(unix, windows))]
#[path = "task_tests/qualification.rs"]
mod qualification;
#[cfg(unix)]
#[path = "task_tests/sdk_boundaries.rs"]
mod sdk_boundaries;
#[path = "task_tests/shared.rs"]
mod shared;
#[cfg(unix)]
#[path = "task_tests/shutdown.rs"]
mod shutdown;
#[path = "task_tests/string.rs"]
mod string;
#[path = "task_tests/task_local.rs"]
mod task_local;
#[path = "task_tests/vector.rs"]
mod vector;
use std::{
    fmt::Write,
    process::{Command, ExitStatus},
    time::{Duration, Instant},
};

struct Image {
    compiler: Compiler,
    sdk: sdk::Sdk,
    scratch: scratch::Scratch,
}

impl Image {
    fn new(optimization: Optimization) -> Option<Self> {
        let options = Options {
            llvm_bin: std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from),
            llam_sdk: std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from),
            optimization,
            ..Options::default()
        };
        let result = Compiler::new(&options).and_then(|compiler| {
            let sdk = sdk::Sdk::load(&options)?;
            let root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target");
            let scratch = scratch::Scratch::new(&root)?;
            Ok(Self {
                compiler,
                sdk,
                scratch,
            })
        });
        match result {
            Ok(image) => Some(image),
            Err(error) => {
                assert!(
                    std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                        && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
                    "{error}"
                );
                None
            }
        }
    }

    fn run(&self, source: &str, mutate: impl FnOnce(String) -> String, expected: i32) {
        let mut artifact = self.artifact(source);
        artifact.llvm_ir = track_resources(mutate(artifact.llvm_ir));
        self.execute(artifact, expected);
    }

    fn artifact(&self, source: &str) -> codegen::Artifact {
        let (compilation, mut program) = self.checked(source);
        codegen::emit(&mut program, &compilation.symbols, self.compiler.target()).unwrap()
    }

    fn checked(&self, source: &str) -> (crate::Compilation, mono::Program) {
        let mut compilation = crate::Compilation::with_std();
        let file = compilation
            .sources
            .add(self.scratch.file("task.cavo"), source.into())
            .unwrap();
        compilation.parse(file);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        managed_frames(&mut program, &compilation.symbols).unwrap();
        (compilation, program)
    }

    fn execute(&self, artifact: codegen::Artifact, expected: i32) {
        let (status, pid) = self.run_artifact(artifact);
        assert_eq!(
            status.code(),
            Some(expected),
            "{:?} native task {pid} exited with {status}",
            self.compiler.options.optimization,
        );
    }

    fn status(&self, artifact: codegen::Artifact) -> ExitStatus {
        self.run_artifact(artifact).0
    }

    fn run_artifact(&self, artifact: codegen::Artifact) -> (ExitStatus, u32) {
        let output = self
            .scratch
            .file(if cfg!(windows) { "task.exe" } else { "task" });
        pipeline::build(
            &self.compiler.tools,
            Some(&self.sdk),
            artifact,
            OutputKind::Executable,
            &output,
            &self.compiler.options,
        )
        .unwrap();
        let mut child = Command::new(output).spawn().unwrap();
        let pid = child.id();
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return (status, pid);
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!(
                    "{:?} native task {pid} did not terminate within 15 seconds",
                    self.compiler.options.optimization,
                );
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

const OWNER: &str = "struct Note<'a> { &'a mut i32 count; } impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.count += 1; } }";

#[test]
fn failed_scoped_spawn_recovers_the_function_value_and_its_capture() {
    let source = include_str!("../../tests/fixtures/scoped-callable.cavo");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_allocate"), 81);
    }
}

#[test]
fn scoped_worker_can_return_the_same_lease_after_join_or_failed_admission() {
    let source = include_str!("../../tests/fixtures/scoped-worker-lease.cavo");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| ir, 0);
        image.run(
            source,
            |ir| admission_fault(ir, AdmissionFault::Permanent),
            81,
        );
    }
}

#[test]
fn owned_allocation_failure_returns_the_original_value_without_leaking() {
    let source = r#"
        struct Note<'a> { i32 id; &'a mut i32 count; }
        impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.count += 1; } }
        i32 main() {
            i32 count = 0;
            i32 code = 80;
            {
                auto allocation = Box::new(Note { id: 43, count: &mut count });
                match (move allocation) {
                    Result::Ok(_) => {},
                    Result::Err(failure) => { code = failure.value.id; }
                };
            }
            return code + count;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_allocate"), 44);
        image.run(source, |ir| ir, 81);
    }
}

#[test]
fn owned_arrays_drop_each_element_once_and_extraction_does_not_drop_early() {
    let source = format!(
        r#"{OWNER}
        i32 main() {{
            i32 a = 0; i32 b = 0; i32 c = 0;
            {{
                auto allocation = Box::new([Note {{ count: &mut a }}, Note {{ count: &mut b }}]);
                match (move allocation) {{ Result::Ok(_) => {{}}, Result::Err(_) => {{ return 91; }} }};
            }}
            {{
                auto allocation = Box::new(Note {{ count: &mut c }});
                match (move allocation) {{
                    Result::Ok(box) => {{ auto value = box.into_inner(); }},
                    Result::Err(_) => {{ return 92; }}
                }};
            }}
            return a + b * 2 + c * 4 + 30;
        }}"#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| ir, 37);
    }
}

#[test]
fn cancelling_a_child_releases_its_owned_payload_before_scope_exit() {
    let source = format!(
        r#"{OWNER}
        void spin<'a>(Box<Note<'a>> owner) {{ while (true) {{}} }}
        i32 main() {{
            i32 count = 0; i32 code = 80;
            match (Box::new(Note {{ count: &mut count }})) {{
                Result::Ok(owner) => {{ scope {{
                    auto admission = spawn spin(move owner);
                    match (move admission) {{
                        Result::Ok(task) => {{
                            task.cancel();
                            match (task.join()) {{ Result::Err(task::TaskError::Cancelled) => {{ code = 50; }}, _ => {{}} }};
                        }}, Result::Err(_) => {{}}
                    }};
                }} }}, Result::Err(_) => {{}}
            }};
            return code + count;
        }}"#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| ir, 51);
    }
}

#[test]
fn task_admission_failures_return_captures_and_balance_every_acquired_resource() {
    let source = format!(
        "{OWNER} i32 child<'a>(Note<'a> n) {{ return 55; }} i32 main() {{ i32 n = 0; i32 code = 80; scope {{ auto r = spawn child(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ auto value = t.join(); }}, Result::Err(error) => {{ i32 value = (move error.capture)(); if (value == 55) {{ code = 50; }} }} }}; }} return n + code; }}"
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for symbol in [
            "cavo_rt_allocate",
            "llam_cancel_token_create",
            "llam_channel_create",
        ] {
            image.run(&source, |ir| fail_call(ir, symbol), 51);
        }
        image.run(
            &source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Permanent), 1),
            51,
        );
        image.run(
            &source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Exhausted), 128),
            51,
        );
    }
}

#[test]
fn task_transient_admission_reuses_captures_and_evaluates_arguments_once() {
    let source = format!(
        "{OWNER} i32 bump(&mut i32 n) {{ *n += 1; return 17; }} i32 child<'a>(Note<'a> n, i32 value) {{ return value; }} i32 main() {{ i32 n = 0; i32 evaluated = 0; i32 code = 80; scope {{ auto r = spawn child(Note {{ count: &mut n }}, bump(&mut evaluated)); match (move r) {{ Result::Ok(t) => {{ match (t.join()) {{ Result::Ok(17) => {{ code = 40; }}, _ => {{}} }}; }}, Result::Err(_) => {{}} }}; }} return code + n + evaluated * 10; }}"
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            &source,
            |ir| admission_fault(ir, AdmissionFault::Transient),
            51,
        );
    }
}

#[test]
fn question_marks_distinguish_argument_admission_and_join_failures() {
    let source = r#"
        import std::task;

        enum Failure { Argument, Admission, Join }
        impl<F> From<task::SpawnError<F>> for Failure {
            @effects(write_memory, free_memory, ffi)
            Failure from(task::SpawnError<F> error) { return Failure::Admission; }
        }
        impl From<task::TaskError> for Failure {
            @effects() @bounded
            Failure from(task::TaskError error) { return Failure::Join; }
        }
        Result<i32, Failure> argument(i32 mode) {
            if (mode == 0) { return Result::Err(Failure::Argument); }
            return Result::Ok(mode);
        }
        i32 work(i32 mode) {
            if (mode == 2) { panic("intentional child panic"); }
            return 42;
        }
        Result<i32, Failure> run(i32 mode) {
            scope { return Result::Ok(spawn work(argument(mode)?)?.join()?); }
        }
        i32 main() {
            match (run(0)) { Result::Err(Failure::Argument) => {}, _ => { return 91; } };
            match (run(1)) {
                Result::Ok(42) => {},
                Result::Err(Failure::Admission) => { return 43; },
                _ => { return 92; }
            };
            return match (run(2)) { Result::Err(Failure::Join) => 42, _ => 93 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| ir, 42);
        image.run(
            source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Exhausted), 128),
            43,
        );
    }
}

#[test]
fn task_failed_capture_is_released_on_every_exhausted_loop_admission() {
    let source = r#"
        void bump(&mut i32[8] slots, usize i) { slots[i] = 1; }
        i32 main() {
            i32[8] slots = [0; 8];
            i32 failed = 0;
            scope {
                for (usize i = 0; i < 8; i += 1) {
                    auto r = spawn bump(&mut slots, i);
                    match (move r) {
                        Result::Ok(t) => { auto joined = t.join(); },
                        Result::Err(error) => { failed += 1; }
                    };
                }
            }
            if (failed != 8) { return 93; }
            for (usize i = 0; i < 8; i += 1) { if (slots[i] != 0) { return 94; } }
            return 75;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Exhausted), 128 * 8),
            75,
        );
    }
}

#[test]
fn task_wildcard_failed_admission_fallback_reborrows_and_balances_resources() {
    let source = r#"
        void fill(&mut i32[8] slots, usize i) { slots[i] = 1; }
        i32 main() {
            i32[8] slots = [0; 8];
            i32 failed = 0;
            scope {
                for (usize i = 0; i < 8; i += 1) {
                    auto r = spawn fill(&mut slots, i);
                    match (move r) {
                        Result::Ok(t) => { auto joined = t.join(); },
                        Result::Err(_) => { fill(&mut slots, i); failed += 1; }
                    };
                }
            }
            if (failed != 8) { return 93; }
            for (usize i = 0; i < 8; i += 1) { if (slots[i] != 1) { return 94; } }
            return 77;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Exhausted), 128 * 8),
            77,
        );
    }
}

#[test]
fn task_failed_capture_destructor_runs_once_on_each_loop_iteration() {
    let source = format!(
        r#"
        {OWNER}
        void child<'a>(Note<'a> value) {{}}
        i32 main() {{
            i32 dropped = 0;
            i32 failed = 0;
            scope {{
                for (usize i = 0; i < 8; i += 1) {{
                    auto r = spawn child(Note {{ count: &mut dropped }});
                    match (move r) {{
                        Result::Ok(t) => {{ auto joined = t.join(); }},
                        Result::Err(error) => {{ failed += 1; }}
                    }};
                }}
            }}
            if (failed != 8 || dropped != 8) {{ return 94; }}
            return 76;
        }}
    "#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            &source,
            |ir| check_admission_count(admission_fault(ir, AdmissionFault::Exhausted), 128 * 8),
            76,
        );
    }
}

#[test]
fn task_admission_cancellation_cleans_unpublished_and_published_captures_once() {
    let source = format!(
        "{OWNER} void child<'a>(Note<'a> n) {{}} void outer<'a>(Note<'a> n) {{ scope {{ auto r = spawn child(move n); }} }} i32 main() {{ i32 n = 0; i32 code = 80; scope {{ auto r = spawn outer(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ match (t.join()) {{ Result::Err(task::TaskError::Cancelled) => {{ code = 60; }}, _ => {{}} }}; }}, Result::Err(_) => {{}} }}; }} return n + code; }}"
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for fault in [
            AdmissionFault::CancelFailed,
            AdmissionFault::CancelPublished,
        ] {
            image.run(&source, |ir| admission_fault(ir, fault), 61);
        }
    }
}

#[derive(Clone, Copy)]
enum AdmissionFault {
    Transient,
    Exhausted,
    Permanent,
    CancelFailed,
    CancelPublished,
}

fn admission_fault(ir: String, fault: AdmissionFault) -> String {
    let pattern = "call i32 @llam_task_group_spawn_result_ex(";
    assert!(ir.contains(pattern));
    let mut output = ir.replace(pattern, "call i32 @__cavo_test_admission(ptr %context, ");
    output.push_str(&admission_wrapper(fault));
    output
}

fn admission_policy(fault: AdmissionFault) -> (&'static str, &'static str, &'static str) {
    let eligible = match fault {
        AdmissionFault::Transient | AdmissionFault::Exhausted | AdmissionFault::Permanent => {
            "icmp eq i32 0, 0"
        }
        _ => "icmp ne ptr %context, null",
    };
    let reject = match fault {
        AdmissionFault::Transient => "icmp ult i32 %before, 5",
        AdmissionFault::Exhausted | AdmissionFault::Permanent | AdmissionFault::CancelFailed => {
            "icmp eq i32 0, 0"
        }
        AdmissionFault::CancelPublished => "icmp eq i32 0, 1",
    };
    let failure = if matches!(fault, AdmissionFault::CancelFailed) {
        "store atomic i32 1, ptr %context release, align 4"
    } else {
        "; captures remain owned by admission"
    };
    (eligible, reject, failure)
}

fn admission_wrapper(fault: AdmissionFault) -> String {
    let (eligible, reject, failure) = admission_policy(fault);
    let after = cancel_published(fault);
    let error = match fault {
        AdmissionFault::Permanent => "ret i32 12", // ENOMEM on the supported native targets.
        _ => "%retry = call i32 @cavo_rt_spawn_retry_errno()\n  ret i32 %retry",
    };
    format!(
        r#"
@__cavo_test_attempts = internal global i32 0, align 4
define internal i32 @__cavo_test_admission(ptr %context, ptr %group, ptr %child_entry, ptr %record, ptr %options, i64 %size, ptr %out) #0 {{
entry:
  %eligible = {eligible}
  br i1 %eligible, label %count, label %invoke
count:
  %before = load i32, ptr @__cavo_test_attempts, align 4
  %after = add i32 %before, 1
  store i32 %after, ptr @__cavo_test_attempts, align 4
  %reject = {reject}
  br i1 %reject, label %failed, label %invoke
failed:
  {failure}
  store ptr null, ptr %out, align 8
  {error}
invoke:
  %status = call i32 @llam_task_group_spawn_result_ex(ptr %group, ptr %child_entry, ptr %record, ptr %options, i64 %size, ptr %out)
{after}
  ret i32 %status
}}
"#
    )
}

fn cancel_published(fault: AdmissionFault) -> &'static str {
    if !matches!(fault, AdmissionFault::CancelPublished) {
        return "";
    }
    r#"  %published = icmp eq i32 %status, 0
  %cancel = and i1 %eligible, %published
  br i1 %cancel, label %mark, label %done
mark:
  store atomic i32 1, ptr %context release, align 4
  br label %done
done:
"#
}

fn check_admission_count(ir: String, expected: u32) -> String {
    let mut output = ir.replace(
        "store i32 %status, ptr %cell",
        "call void @__cavo_test_count(ptr %out)\n  store i32 %status, ptr %cell",
    );
    write!(
        output,
        r#"
define internal void @__cavo_test_count(ptr %out) #0 {{
entry:
  %count = load i32, ptr @__cavo_test_attempts, align 4
  %ok = icmp eq i32 %count, {expected}
  br i1 %ok, label %done, label %bad
bad:
  store i32 94, ptr %out, align 4
  br label %done
done:
  ret void
}}
"#
    )
    .unwrap();
    output
}

#[test]
fn task_cancelled_before_spawn_cleans_original_captures_without_admitting_a_child() {
    let source = format!(
        "{OWNER} void child<'a>(Note<'a> n) {{}} void outer<'a>(Note<'a> n) {{ scope {{ auto r = spawn child(move n); }} }} i32 main() {{ i32 n = 0; i32 code = 80; scope {{ auto r = spawn outer(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ match (t.join()) {{ Result::Err(task::TaskError::Cancelled) => {{ code = 60; }}, _ => {{}} }}; }}, Result::Err(_) => {{}} }}; }} return n + code; }}"
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, cancel_before_spawn, 61);
        let bounded = source.replace(
            "void outer<'a>",
            "@effects(write_memory, free_memory, ffi, alloc, async_preempt, cancel, park, panic, poll) void outer<'a>",
        );
        image.run(&bounded, cancel_before_spawn, 61);
    }
}

#[test]
fn task_backedge_cancellation_runs_cleanup_after_the_child_has_started_its_loop() {
    let source = format!(
        "{OWNER} void child<'a>(Note<'a> n) {{ while (true) {{}} }} i32 main() {{ i32 n = 0; i32 code = 80; scope {{ auto r = spawn child(Note {{ count: &mut n }}); match (move r) {{ Result::Ok(t) => {{ t.cancel(); match (t.join()) {{ Result::Err(task::TaskError::Cancelled) => {{ code = 70; }}, _ => {{}} }}; }}, Result::Err(_) => {{}} }}; }} return n + code; }}"
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, require_started_loop, 71);
    }
}

#[test]
fn task_failed_drain_aborts_before_reclaiming_any_child_resource() {
    let source = "void child(&mut i32 n) { *n = 42; while (true) {} } i32 main() { i32 n = 0; scope { auto r = spawn child(&mut n); } return n; }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let mut artifact = image.artifact(source);
        artifact.llvm_ir = track_resources(fail_drain(artifact.llvm_ir))
            .replace(
                "@__cavo_test_resources = internal global",
                "@__cavo_test_resources = global",
            )
            .replace("@cavo_rt_abort", "@cavo_rt_test_abort");
        // This test-only foreign-fast probe exits with 86 only while every
        // acquired resource is still owned. It cannot return into cleanup.
        artifact.c_bridge.push_str(r#"
            #include <stdint.h>
            #include <stdatomic.h>
            #include <stdlib.h>
            extern _Atomic(int32_t) __cavo_test_resources[4];
            _Noreturn void cavo_rt_test_abort(void) {
                for (int i = 0; i < 4; ++i) {
                    if (atomic_load_explicit(&__cavo_test_resources[i], memory_order_relaxed) != 1) _Exit(94);
                }
                _Exit(86);
            }
        "#);
        image.execute(artifact, 86);
    }
}

fn fail_drain(ir: String) -> String {
    let mut output = String::new();
    let mut count = 0;
    for line in ir.lines() {
        if let Some((target, _)) = line.split_once(" = call i32 @llam_task_group_drain(") {
            writeln!(output, "{target} = add i32 0, 1").unwrap();
            count += 1;
        } else {
            writeln!(output, "{line}").unwrap();
        }
    }
    assert!(count > 0, "must stimulate a real drain-failure branch");
    output
}

fn fail_call(ir: String, symbol: &str) -> String {
    let pattern = format!(" = call ptr @{symbol}(");
    let mut count = 0;
    let mut output = String::new();
    for line in ir.lines() {
        if let Some((target, _)) = line.split_once(&pattern) {
            count += 1;
            writeln!(output, "{target} = inttoptr i64 0 to ptr").unwrap();
        } else {
            writeln!(output, "{line}").unwrap();
        }
    }
    assert_eq!(
        count, 1,
        "fault must target exactly one acquisition: {symbol}"
    );
    output
}

fn cancel_before_spawn(ir: String) -> String {
    let mut output = String::new();
    let mut before_spawn = false;
    let mut count = 0;
    for line in ir.lines() {
        if line.starts_with("poll_spawn") {
            before_spawn = true;
        }
        if line.contains("load atomic volatile i32, ptr %context acquire") && before_spawn {
            writeln!(
                output,
                "  store atomic i32 1, ptr %context release, align 4"
            )
            .unwrap();
            before_spawn = false;
            count += 1;
        }
        writeln!(output, "{line}").unwrap();
    }
    assert!(count >= 2, "must cover outer and root spawn points");
    output
}

fn require_started_loop(ir: String) -> String {
    let mut output = String::new();
    let mut loop_poll = false;
    let mut count = 0;
    for line in ir.lines() {
        if line.starts_with("poll_loop") {
            loop_poll = true;
        }
        if line.contains("load atomic volatile i32, ptr %context acquire") && loop_poll {
            writeln!(
                output,
                "  store atomic i32 1, ptr @__cavo_test_started release, align 4"
            )
            .unwrap();
            loop_poll = false;
            count += 1;
        }
        if line.trim_start().starts_with("store atomic i32 1,") {
            writeln!(output, "  call void @__cavo_test_wait_started()").unwrap();
        }
        writeln!(output, "{line}").unwrap();
    }
    assert_eq!(count, 1, "one real loop checkpoint is required");
    output.push_str("@__cavo_test_started = internal global i32 0, align 4\n\ndefine internal void @__cavo_test_wait_started() #0 {\nentry:\n  br label %wait\nwait:\n  %started = load atomic i32, ptr @__cavo_test_started acquire, align 4\n  %ready = icmp ne i32 %started, 0\n  br i1 %ready, label %done, label %wait\ndone:\n  ret void\n}\n");
    output
}

/// Count only compiler-owned records/tokens/channels/groups. LLAM's internal
/// allocations remain real. The normal exit is changed to 94 if any ownership
/// count is nonzero, including double destruction (negative count). Counts go
/// through the runtime's atomic helper, so tasks that acquire and release
/// concurrently never lose an update. The guard also works on baseline ARM64
/// CPUs where LLAM cannot admit an inline LL/SC sequence.
fn track_resources(ir: String) -> String {
    let mut output = String::new();
    for (line_id, line) in ir.lines().enumerate() {
        if line.contains("store i32 %status, ptr %cell") {
            writeln!(output, "  call void @__cavo_test_balanced(ptr %out)").unwrap();
        }
        writeln!(output, "{line}").unwrap();
        let Some((index, acquisition)) = resource_call(line) else {
            continue;
        };
        let amount = if acquisition {
            let target = line.split_once(" = ").unwrap().0.trim();
            writeln!(output, "  %test_nonnull_{line_id} = icmp ne ptr {target}, null\n  %test_count_{line_id} = zext i1 %test_nonnull_{line_id} to i32").unwrap();
            format!("%test_count_{line_id}")
        } else {
            "1".into()
        };
        let slot =
            format!("getelementptr ([4 x i32], ptr @__cavo_test_resources, i64 0, i64 {index})");
        // The runtime's operation codes: 1 adds, 2 subtracts.
        let operation = if acquisition { 1 } else { 2 };
        writeln!(output, "  %test_wide_{line_id} = zext i32 {amount} to i64").unwrap();
        writeln!(
            output,
            "  %test_old_{line_id} = call i64 @cavo_rt_atomic_rmw32(ptr {slot}, i64 %test_wide_{line_id}, i64 0, i32 {operation}, i32 0, i32 0, ptr @__cavo_test_matched)"
        )
        .unwrap();
    }
    if !output.contains("declare i64 @cavo_rt_atomic_rmw32(") {
        output.push_str("\ndeclare i64 @cavo_rt_atomic_rmw32(ptr, i64, i64, i32, i32, i32, ptr)\n");
        foreign_fast(&mut output, &["cavo_rt_atomic_rmw32"]);
    }
    output.push_str("@__cavo_test_matched = internal global i8 0, align 1\n");
    output.push_str("@__cavo_test_resources = internal global [4 x i32] zeroinitializer, align 4\n\ndefine internal void @__cavo_test_balanced(ptr %out) #0 {\nentry:\n");
    for index in 0..4 {
        writeln!(output, "  %c{index} = load atomic i32, ptr getelementptr ([4 x i32], ptr @__cavo_test_resources, i64 0, i64 {index}) monotonic, align 4").unwrap();
    }
    output.push_str("  %a = or i32 %c0, %c1\n  %b = or i32 %c2, %c3\n  %c = or i32 %a, %b\n  %ok = icmp eq i32 %c, 0\n  br i1 %ok, label %done, label %leak\nleak:\n  store i32 94, ptr %out, align 4\n  br label %done\ndone:\n  ret void\n}\n");
    output
}

/// Adds `names` to the module's `llam-foreign-fast` annotations, extending
/// the one `@llvm.global.annotations` array codegen emits.
fn foreign_fast(ir: &mut String, names: &[&str]) {
    let entries: Vec<String> = names
        .iter()
        .map(|name| {
            format!(
                "{{ ptr, ptr, ptr, i32, ptr }} {{ ptr @{name}, ptr @__cavo_test_foreign_fast, ptr null, i32 0, ptr null }}"
            )
        })
        .collect();
    let marker = "@llvm.global.annotations = appending global [";
    match ir.find(marker) {
        Some(start) => {
            let end = ir[start..].find('\n').map_or(ir.len(), |offset| start + offset);
            let line = &ir[start..end];
            let digits = line[marker.len()..].find(' ').unwrap() + marker.len();
            let count: usize = line[marker.len()..digits].parse().unwrap();
            let close = line.rfind("], section").unwrap();
            let extended = format!(
                "{marker}{}{}, {}{}",
                count + entries.len(),
                &line[digits..close],
                entries.join(", "),
                &line[close..]
            );
            ir.replace_range(start..end, &extended);
        }
        None => ir.push_str(&format!(
            "\n@llvm.global.annotations = appending global [{} x {{ ptr, ptr, ptr, i32, ptr }}] [{}], section \"llvm.metadata\"\n",
            entries.len(),
            entries.join(", ")
        )),
    }
    if !ir.contains("@__cavo_test_foreign_fast = ") {
        ir.push_str(
            "\n@__cavo_test_foreign_fast = private unnamed_addr constant [18 x i8] c\"llam-foreign-fast\\00\"\n",
        );
    }
}

/// Exposes a fixture's single sequentially consistent fetch-add as a guarded
/// call, so its observation hook also works with inline atomic codegen.
fn guarded_add_marker(ir: &str, bits: u32) -> String {
    let helper = format!("cavo_rt_atomic_rmw{bits}");
    let guarded = format!(" = call i64 @{helper}(");
    let operand = format!(", i{bits} ");
    let mut output = String::with_capacity(ir.len());
    let mut markers = 0;
    for line in ir.lines() {
        let marker = line
            .split_once(" = atomicrmw add ptr ")
            .and_then(|(lhs, args)| args.split_once(&operand).map(|(ptr, rhs)| (lhs, ptr, rhs)))
            .and_then(|(lhs, ptr, rhs)| {
                rhs.split_once(" seq_cst, align ")
                    .map(|(value, _)| (lhs, ptr, value))
            });
        let Some((lhs, ptr, value)) = marker else {
            writeln!(output, "{line}").unwrap();
            continue;
        };
        let (target, value) = if bits == 64 {
            (lhs.trim(), value)
        } else {
            writeln!(output, "  %marker_value = zext i{bits} {value} to i64").unwrap();
            ("%marker_old", "%marker_value")
        };
        writeln!(
            output,
            "  {target}{guarded}ptr {ptr}, i64 {value}, i64 0, i32 1, i32 4, i32 0, ptr null)"
        )
        .unwrap();
        if bits != 64 {
            writeln!(output, "{lhs} = trunc i64 {target} to i{bits}").unwrap();
        }
        markers += 1;
    }
    assert_eq!(markers + ir.matches(&guarded).count(), 1);
    if markers == 1 && !ir.contains(&format!("declare i64 @{helper}(")) {
        writeln!(
            output,
            "\ndeclare i64 @{helper}(ptr, i64, i64, i32, i32, i32, ptr)"
        )
        .unwrap();
        foreign_fast(&mut output, &[&helper]);
    }
    output
}

fn resource_call(line: &str) -> Option<(usize, bool)> {
    // The control allocator is a native leaf, while its final free is emitted
    // in managed glue. Count its returned allocation at that same boundary.
    if line.contains("call ptr @cavo_rt_channel_control(")
        || line.contains("call ptr @cavo_rt_local_make(")
        || line.contains("call ptr @cavo_rt_supervised_create(")
    {
        return Some((0, true));
    }
    for (index, (create, destroy)) in [
        ("cavo_rt_allocate", "cavo_rt_free"),
        ("llam_cancel_token_create", "llam_cancel_token_destroy"),
        ("llam_channel_create", "llam_channel_destroy"),
        ("llam_task_group_create_ex", "llam_task_group_destroy"),
    ]
    .into_iter()
    .enumerate()
    {
        if line.contains(&format!("call ptr @{create}(")) {
            return Some((index, true));
        }
        if line.contains(&format!("call i32 @{destroy}("))
            || line.contains(&format!("call void @{destroy}("))
        {
            return Some((index, false));
        }
    }
    None
}
