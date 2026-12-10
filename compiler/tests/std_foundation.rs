use cavo_compiler::native::Optimization;

#[path = "support/package_native.rs"]
mod package_native;
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use std::{
    fs,
    path::Path,
    process::{Child, Command},
    time::{Duration, Instant},
};
#[cfg(unix)]
use std::{io::Write, process::Stdio};
use support::Image;

fn assert_exit(child: &mut Child) {
    let deadline = Instant::now() + Duration::from_secs(25);
    while Instant::now() < deadline {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(0));
            return;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    child.kill().unwrap();
    child.wait().unwrap();
    panic!("standard-library fixture timed out");
}

fn executable(image: &Image) -> Command {
    let mut command = Command::new(image.0.join("program"));
    command.current_dir(&image.0);
    command
}

fn execute(source: &str, optimizations: &[Optimization]) {
    let image = Image::new();
    for &optimization in optimizations {
        if image.build(source, optimization) {
            assert_exit(&mut executable(&image).spawn().unwrap());
        } else {
            support::accepts(source);
        }
    }
}

#[test]
fn core_numeric() {
    execute(
        include_str!("fixtures/std_foundation/core.cavo"),
        &[Optimization::O0, Optimization::O2],
    );
}

#[test]
fn integer_float_conversion_matches_constants_at_both_optimization_levels() {
    execute(
        include_str!("fixtures/std_foundation/float_conversion.cavo"),
        &[Optimization::O0, Optimization::O2],
    );
}

#[cfg(unix)]
#[test]
fn integer_float_conversion_rounds_runtime_inputs_at_both_optimization_levels() {
    let source = include_str!("fixtures/std_foundation/float_conversion_runtime.cavo");
    let values = [
        0,
        1,
        u64::MAX,
        1 << 63,
        9_007_199_254_740_993,
        9_007_199_254_740_995,
        9_007_199_791_611_905,
        (-9_007_199_791_611_905_i64) as u64,
    ];
    let image = Image::new();
    for optimization in [Optimization::O0, Optimization::O2] {
        if !image.build(source, optimization) {
            support::accepts(source);
            return;
        }
        let mut child = executable(&image).stdin(Stdio::piped()).spawn().unwrap();
        let mut input = child.stdin.take().unwrap();
        for value in values {
            input.write_all(&value.to_le_bytes()).unwrap();
        }
        drop(input);
        assert_exit(&mut child);
    }
}

#[test]
fn pure_float_rounding_preserves_ieee_boundary_values() {
    let source = include_str!("fixtures/std_foundation/rounding.cavo");
    let image = Image::new();
    for runtime in [
        cavo_compiler::native::Runtime::Llam,
        cavo_compiler::native::Runtime::None,
    ] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if image.build_runtime(source, runtime, optimization) {
                assert_exit(&mut executable(&image).spawn().unwrap());
            } else {
                support::accepts(source);
                break;
            }
        }
    }
}

#[test]
fn collections_and_algorithms() {
    execute(
        include_str!("fixtures/std_foundation/containers.cavo"),
        &[Optimization::O2],
    );
}

#[cfg(unix)]
#[test]
fn text_path_and_io() {
    let image = Image::new();
    let source = include_str!("fixtures/std_foundation/text.cavo");
    if !image.build(source, Optimization::O2) {
        support::accepts(source);
        return;
    }
    fs::create_dir(image.0.join("work")).unwrap();
    fs::create_dir(image.0.join("outside")).unwrap();
    fs::write(image.0.join("outside/keep.txt"), b"preserve").unwrap();
    std::os::unix::fs::symlink("../outside", image.0.join("work/shortcut")).unwrap();
    let mut child = executable(&image).stdin(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(b"ok").unwrap();
    assert_exit(&mut child);
    assert_eq!(
        fs::read(image.0.join("outside/keep.txt")).unwrap(),
        b"preserve"
    );
}

#[cfg(unix)]
#[test]
fn recursive_deletion_validates_opened_directory_identity() {
    let image = Image::new();
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/std_foundation/remove_tree.c");
    let output = Command::new("cc")
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(source)
        .arg("-o")
        .arg(image.0.join("program"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_exit(&mut executable(&image).spawn().unwrap());
}

#[cfg(unix)]
#[test]
fn system_services() {
    let image = Image::new();
    let source = include_str!("fixtures/std_foundation/system.cavo");
    if !image.build(source, Optimization::O2) {
        support::accepts(source);
        return;
    }
    fs::create_dir(image.0.join("work")).unwrap();
    fs::write(image.0.join("work/input.txt"), b"hello").unwrap();
    let mut process = executable(&image)
        .env("CAVO_STD_GONE", "inherited")
        .env("CAVO_STD_GONE_EXTRA", "kept")
        .env("CAVO_STD_REPLACED", "inherited")
        .spawn()
        .unwrap();
    wait_for_signal_receiver(&image.0.join("signal-ready"), &mut process);
    let delivered = Command::new("/bin/kill")
        .args(["-TERM", &process.id().to_string()])
        .status()
        .unwrap();
    assert!(delivered.success());
    assert_exit(&mut process);
}

#[cfg(unix)]
fn wait_for_signal_receiver(path: &Path, process: &mut Child) {
    let deadline = Instant::now() + Duration::from_secs(15);
    while !path.is_file() {
        if let Some(status) = process.try_wait().unwrap() {
            panic!("child exited before subscribing: {status}");
        }
        if Instant::now() >= deadline {
            process.kill().unwrap();
            process.wait().unwrap();
            panic!("child did not subscribe to signals");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[test]
fn synchronization_and_storage() {
    execute(
        include_str!("fixtures/std_foundation/coord.cavo"),
        &[Optimization::O2],
    );
}

#[test]
fn windows_system_services() {
    let mut compilation = support::source(
        "import std::signal; i32 main() { match(signal::SignalSet::subscribe()) { \
         Result::Ok(set) => { auto signals = move set; signals.wait(none); }, _ => {} }; return 0; }",
    );
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&compilation)));
    let artifact =
        cavo_compiler::codegen::emit(&mut program, &compilation.symbols, "x86_64-w64-windows-gnu")
            .unwrap();
    assert!(
        artifact
            .llvm_ir
            .contains("declare i64 @llam_read(i64, ptr, i64)")
    );
    assert!(
        artifact
            .llvm_ir
            .contains("declare i64 @llam_read_until(i64, ptr, i64, i64)")
    );

    let Some(cc) = std::env::var_os("CAVO_WINDOWS_TEST_CC") else {
        eprintln!("Windows fixture execution requires CAVO_WINDOWS_TEST_CC");
        return;
    };
    let image = Image::new();
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR"));
    let binary = image.0.join("windows-system.exe");
    let build = Command::new(cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-static"])
        .arg(compiler.join("tests/fixtures/std_foundation/windows_system.c"))
        .arg(compiler.join("runtime/sys_io.c"))
        .args(["-lntdll", "-lws2_32", "-lbcrypt", "-o"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let mut run = match std::env::var_os("CAVO_WINDOWS_TEST_RUNNER") {
        Some(runner) => {
            let mut command = Command::new(runner);
            command.arg(&binary);
            command
        }
        None => Command::new(&binary),
    };
    let mut child = run.current_dir(&image.0).spawn().unwrap();
    assert_exit(&mut child);
}

#[test]
fn official_regex() {
    let image = Image::new();
    let source = image.0.join("fixture.cavo");
    fs::write(&source, include_str!("fixtures/std_foundation/regex.cavo")).unwrap();
    let manifest = image.0.join("Cavo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"regex_fixture\"\nversion = \"0.1.0\"\nedition = \"0.1\"\n\
         sources = [\"fixture.cavo\"]\n",
    )
    .unwrap();
    if package_native::build_package(&manifest, &image.0.join("program")) {
        assert_exit(&mut executable(&image).spawn().unwrap());
    }
}
