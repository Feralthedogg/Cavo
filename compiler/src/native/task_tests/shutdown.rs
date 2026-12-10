use super::{qualification::*, *};

const SHUTDOWN: &str = include_str!("../../../tests/fixtures/managed-shutdown.cavo");
const EXECUTOR: &str = include_str!("../../../tests/fixtures/managed-executor-stop.cavo");
const HOST_FIXTURE: &str = include_str!("../../../tests/fixtures/managed-shutdown.c");

#[derive(Clone, Copy)]
enum Case {
    Nested,
    Executor,
}

#[test]
fn runtime_stop_finishes_parked_recv_select_condvar_and_nested_drains() {
    check_shutdown(Case::Nested);
}

#[test]
fn runtime_stop_retires_the_executor_after_its_local_scope_cleanup() {
    check_shutdown(Case::Executor);
}

fn check_shutdown(case: Case) {
    let (source, expected_exit, parked) = match case {
        Case::Nested => (SHUTDOWN, 42, "parked=5"),
        Case::Executor => (EXECUTOR, 125, "parked=3"),
    };
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let mut artifact = image.artifact(source);
        artifact.llvm_ir = note_current_task(&artifact.llvm_ir);
        let host = shutdown_host(case);
        let executable = image.qualify(&artifact, &host);
        for trial in 1..=3 {
            let result = image.run_qualified(&executable, &[]);
            let evidence = String::from_utf8_lossy(&result.stderr);
            assert_eq!(
                result.status.code(),
                Some(expected_exit),
                "{optimization:?} trial {trial}: {}\n{evidence}",
                result.status
            );
            assert!(
                evidence.contains(parked) && evidence.contains("quiescent, exact cleanup"),
                "{optimization:?}: {evidence}"
            );
            eprint!("{optimization:?} trial {trial}: {evidence}");
        }
    }
}

fn note_current_task(ir: &str) -> String {
    let ir = guarded_add_marker(ir, 64);
    let mut output = String::with_capacity(ir.len());
    let mut sites = 0;
    for line in ir.lines() {
        if let Some((lhs, arguments)) = line.split_once("call i64 @cavo_rt_atomic_rmw64(ptr ") {
            let (_, remaining) = arguments.split_once(',').expect("atomic RMW arguments");
            writeln!(
                output,
                "  %stop_task_{sites} = call ptr @llam_current_task()"
            )
            .unwrap();
            writeln!(
                output,
                "{lhs}call i64 @cavo_rt_atomic_rmw64(ptr %stop_task_{sites},{remaining}"
            )
            .unwrap();
            sites += 1;
        } else {
            writeln!(output, "{line}").unwrap();
        }
    }
    assert_eq!(sites, 1, "the fixture has one marker helper");
    output.push_str("declare ptr @llam_current_task()\n");
    output.replace("cavo_rt_atomic_rmw64", "cavo_test_stop_marker")
}

fn shutdown_host(case: Case) -> String {
    let executor = u8::from(matches!(case, Case::Executor));
    let before_run = "    pthread_t stopper;
    if (pthread_create(&stopper, NULL, stop_when_parked, runtime) != 0)
        stop_fixture_failed(\"could not start host stop thread\");";
    let host = fixture_host(
        before_run,
        "    stop_fixture_finish(stopper, runtime, result);",
        &format!("#define CAVO_TEST_EXECUTOR {executor}\n{HOST_FIXTURE}"),
    );
    format!("#define _POSIX_C_SOURCE 200809L\n{host}")
}
