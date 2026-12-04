//! Faults affect test LLVM artifacts, never production runtime switches.
use super::*;
use std::{
    io::Read,
    process::{Command, Stdio},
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
            Ok(Self {
                compiler,
                sdk,
                scratch: scratch::Scratch::new(&root)?,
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

    fn run(&self, source: &str, fault: Fault, stdout: &[u8], stderr: &[u8]) {
        let mut compilation = crate::Compilation::with_std();
        let file = compilation
            .sources
            .add(self.scratch.file("io.cavo"), source.into())
            .unwrap();
        compilation.parse(file);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let mut artifact =
            codegen::emit(&mut program, &compilation.symbols, self.compiler.target()).unwrap();
        artifact.llvm_ir = inject(artifact.llvm_ir, fault, self.compiler.target());
        let output = self
            .scratch
            .file(if cfg!(windows) { "io.exe" } else { "io" });
        pipeline::build(
            &self.compiler.tools,
            Some(&self.sdk),
            artifact,
            OutputKind::Executable,
            &output,
            &self.compiler.options,
        )
        .unwrap();
        execute(&output, stdout, stderr);
    }
}

fn execute(path: &Path, expected_out: &[u8], expected_error: &[u8]) {
    let mut child = Command::new(path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let out = reader(child.stdout.take().unwrap());
    let error = reader(child.stderr.take().unwrap());
    let deadline = Instant::now() + Duration::from_secs(20);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("I/O fault path retained a lock or failed to finish");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let out = out.join().unwrap();
    let error = error.join().unwrap();
    assert_eq!(
        status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&error)
    );
    assert_eq!(out, expected_out);
    assert_eq!(error, expected_error);
}

fn reader(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        pipe.read_to_end(&mut bytes).unwrap();
        bytes
    })
}

#[derive(Clone, Copy)]
enum Fault {
    Retry,
    Error,
    Cancel,
    Zero,
    FormatOverflow,
    FormatTag,
}

fn inject(ir: String, fault: Fault, target: &str) -> String {
    if matches!(fault, Fault::FormatOverflow) {
        assert!(ir.matches("store i64 7, ptr ").count() >= 2);
        return ir.replace("store i64 7, ptr ", "store i64 18446744073709551615, ptr ");
    }
    if matches!(fault, Fault::FormatTag) {
        assert!(ir.contains(", label %format_invalid"));
        return ir
            .lines()
            .map(|line| {
                if line.trim_start().starts_with("switch i")
                    && line.contains(", label %format_invalid")
                {
                    let (_, tail) = line.split_once(',').unwrap();
                    let ty = line.split_whitespace().nth(1).unwrap();
                    format!("  switch {ty} -1,{tail}\n")
                } else {
                    format!("{line}\n")
                }
            })
            .collect();
    }
    let (name, fd) = if target.contains("windows") {
        ("llam_write_handle", "ptr")
    } else {
        ("llam_write", "i32")
    };
    let pattern = format!("call i64 @{name}(");
    assert!(ir.contains(&pattern));
    let mut ir = ir.replace(&pattern, "call i64 @__cavo_test_write(");
    ir = ir.replace(
        "call i32 @cavo_rt_io_error_kind(",
        "call i32 @__cavo_test_error_kind(",
    );
    ir.push_str(&writer(fault, name, fd));
    ir.push_str(&classifier(fault));
    ir
}

fn writer(fault: Fault, name: &str, fd: &str) -> String {
    let branches = if matches!(fault, Fault::Zero) {
        "switch i32 %before, label %invoke [ i32 0, label %zero ]"
    } else {
        "switch i32 %before, label %invoke [ i32 0, label %partial i32 1, label %failed ]"
    };
    format!(
        r#"
@__cavo_test_io_calls = internal global i32 0, align 4
define internal i64 @__cavo_test_write({fd} %fd, ptr %data, i64 %length) #0 {{
entry:
  %before = load i32, ptr @__cavo_test_io_calls, align 4
  %next = add i32 %before, 1
  store i32 %next, ptr @__cavo_test_io_calls, align 4
  {branches}
partial:
  %large = icmp ugt i64 %length, 2
  %chunk = select i1 %large, i64 2, i64 %length
  %written = call i64 @{name}({fd} %fd, ptr %data, i64 %chunk)
  ret i64 %written
failed:
  ret i64 -1
zero:
  ret i64 0
invoke:
  %result = call i64 @{name}({fd} %fd, ptr %data, i64 %length)
  ret i64 %result
}}
"#
    )
}

fn classifier(fault: Fault) -> String {
    let kind = match fault {
        Fault::Retry => 1,
        Fault::Cancel => 2,
        _ => 0,
    };
    // The C helper test below verifies real EINTR/cancel errno classification.
    // Here the injected classification isolates control flow from ambient TLS.
    format!(
        r#"
define internal i32 @__cavo_test_error_kind(i32 %error) #0 {{
entry:
  %calls = load i32, ptr @__cavo_test_io_calls, align 4
  %injected = icmp eq i32 %calls, 2
  br i1 %injected, label %fault, label %ordinary
fault:
  ret i32 {kind}
ordinary:
  %result = call i32 @cavo_rt_io_error_kind(i32 %error)
  ret i32 %result
}}
"#
    )
}

#[test]
fn retry_after_a_short_write_does_not_repeat_the_confirmed_prefix() {
    let source =
        "i32 main() { return match (io::println(\"hello\")) { Result::Ok(6) => 42, _ => 81 }; }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, Fault::Retry, b"hello\n", b"");
    }
}

#[test]
fn partial_and_zero_write_errors_report_progress_and_unlock() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for (fault, progress, expected) in [
            (Fault::Error, 2, b"he".as_slice()),
            (Fault::Zero, 0, b"".as_slice()),
        ] {
            let source = format!(
                "i32 main() {{ auto result = io::println(\"hello\"); match (move result) {{ Result::Err(error) => {{ if (error.code <= 0 || error.written != {progress}) {{ return 81; }} }}, Result::Ok(_) => {{ return 82; }} }}; return match (io::eprintln(\"unlocked\")) {{ Result::Ok(9) => 42, _ => 83 }}; }}"
            );
            image.run(&source, fault, expected, b"unlocked\n");
        }
    }
}

#[test]
fn cancellation_releases_the_output_lock_before_child_cleanup_and_drain() {
    let source = r#"
        struct Note<'a> { &'a mut i32 dropped; }
        impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.dropped += 1; } }
        i32 child<'a>(Note<'a> note) { auto output = io::println("hello"); return 81; }
        i32 main() {
            i32 dropped = 0;
            i32 code = 82;
            scope {
                auto r = spawn child(Note { dropped: &mut dropped });
                match (move r) {
                    Result::Ok(t) => {
                        match (t.join()) { Result::Err(task::TaskError::Cancelled) => { code = 0; }, _ => {} };
                    },
                    Result::Err(_) => {}
                };
            }
            if (code != 0 || dropped != 1) { return 83; }
            return match (io::eprintln("unlocked")) { Result::Ok(9) => 42, _ => 84 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, Fault::Cancel, b"he", b"unlocked\n");
    }
}

#[test]
fn formatted_segments_retry_and_report_partial_or_zero_progress_before_unlocking() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for (fault, prefix, progress, length, out) in [
            (Fault::Retry, "hello", 0, 11, b"hello42end\n".as_slice()),
            (Fault::Error, "hello", 2, 11, b"he".as_slice()),
            (Fault::Zero, "hello", 0, 11, b"".as_slice()),
            (Fault::Error, "ab", 2, 8, b"ab".as_slice()),
        ] {
            let success = matches!(fault, Fault::Retry);
            let source = format!(
                r#"i32 main() {{
                auto result = io::println(f"{prefix}{{42}}end");
                match (result) {{
                    Result::Ok(n) => {{ if (!{success} || n != {length}) {{ return 81; }} }},
                    Result::Err(error) => {{ if ({success} || error.code <= 0 || error.written != {progress}) {{ return 82; }} }}
                }};
                return match (io::eprintln("unlocked")) {{ Result::Ok(9) => 42, _ => 83 }};
            }}"#
            );
            image.run(&source, fault, out, b"unlocked\n");
        }
    }
}

#[test]
fn formatted_preflight_rejects_corrupt_lengths_and_tags_without_output() {
    let source = r#"i32 main() {
        auto result = io::println(f"1234567{1}7654321");
        match (result) { Result::Err(error) => { if (error.code <= 0 || error.written != 0) { return 81; } }, _ => { return 82; } };
        return match (io::eprintln("unlocked")) { Result::Ok(9) => 42, _ => 83 };
    }"#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for fault in [Fault::FormatOverflow, Fault::FormatTag] {
            image.run(source, fault, b"", b"unlocked\n");
        }
    }
}

#[test]
fn styled_padding_retries_or_errors_with_the_whole_call_byte_count() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for (fault, success, progress, expected) in [
            (Fault::Retry, true, 0, b"+000002a\n".as_slice()),
            (Fault::Error, false, 1, b"+".as_slice()),
            (Fault::Zero, false, 0, b"".as_slice()),
        ] {
            let source = format!(
                r#"i32 main() {{
                auto result = io::println(f"{{42:+08x}}");
                match (result) {{
                    Result::Ok(n) => {{ if (!{success} || n != 9) {{ return 81; }} }},
                    Result::Err(error) => {{ if ({success} || error.code <= 0 || error.written != {progress}) {{ return 82; }} }}
                }};
                return match (io::eprintln("unlocked")) {{ Result::Ok(9) => 42, _ => 83 }};
            }}"#
            );
            image.run(&source, fault, expected, b"unlocked\n");
        }
    }
}

#[test]
fn cancelling_a_formatted_write_unlocks_before_dropping_the_child_capture() {
    let source = r#"
        struct Note<'a> { &'a mut i32 dropped; }
        impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.dropped += 1; } }
        i32 child<'a>(Note<'a> note) { io::println(f"he{42}end"); return 81; }
        i32 main() {
            i32 dropped = 0;
            i32 code = 82;
            scope {
                auto r = spawn child(Note { dropped: &mut dropped });
                match (move r) { Result::Ok(t) => {
                    match (t.join()) { Result::Err(task::TaskError::Cancelled) => { code = 0; }, _ => {} };
                }, _ => {} };
            }
            if (code != 0 || dropped != 1) { return 83; }
            return match (io::eprintln("unlocked")) { Result::Ok(9) => 42, _ => 84 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, Fault::Cancel, b"he", b"unlocked\n");
    }
}

const HELPERS: &str = r#"
#define _POSIX_C_SOURCE 200809L
#include "cavo.h"
#include <errno.h>
#include <limits.h>
#include <string.h>
#if !defined(_WIN32)
#include <unistd.h>
#endif
static int format(void) {
    unsigned char buffer[40];
    memset(buffer, 0x7f, sizeof buffer);
    uint64_t length = cavo_rt_format_i64(INT64_MIN, buffer + 4);
    if (length != 20 || memcmp(buffer + 4, "-9223372036854775808", 20) != 0) return 1;
    for (int i = 0; i < 4; ++i) if (buffer[i] != 0x7f) return 2;
    for (int i = 24; i < 40; ++i) if (buffer[i] != 0x7f) return 3;
    if (cavo_rt_format_i64(0, buffer) != 1 || buffer[0] != '0') return 4;
    if (cavo_rt_format_i64(INT64_MAX, buffer) != 19 || memcmp(buffer, "9223372036854775807", 19) != 0) return 5;
    return 0;
}
static int format128(void) {
    const struct { uint64_t low; uint64_t high; int sign; const char *text; } cases[] = {
        {0, 0, 0, "0"}, {UINT64_MAX, UINT64_MAX, 1, "-1"},
        {UINT64_MAX, UINT64_C(0x7fffffffffffffff), 1, "170141183460469231731687303715884105727"},
        {0, UINT64_C(0x8000000000000000), 1, "-170141183460469231731687303715884105728"},
        {UINT64_MAX, UINT64_MAX, 0, "340282366920938463463374607431768211455"}
    };
    for (size_t c = 0; c < sizeof cases / sizeof cases[0]; ++c) {
        unsigned char buffer[48];
        size_t length = strlen(cases[c].text);
        memset(buffer, 0x7f, sizeof buffer);
        if (cavo_rt_format_128(buffer + 4, length - 1, cases[c].low, cases[c].high, cases[c].sign) != 0) return 20;
        for (size_t i = 0; i < sizeof buffer; ++i) if (buffer[i] != 0x7f) return 21;
        if (cavo_rt_format_128(buffer + 4, length, cases[c].low, cases[c].high, cases[c].sign) != length) return 22;
        if (memcmp(buffer + 4, cases[c].text, length) != 0) return 23;
        for (size_t i = 0; i < 4; ++i) if (buffer[i] != 0x7f) return 24;
        for (size_t i = length + 4; i < sizeof buffer; ++i) if (buffer[i] != 0x7f) return 25;
    }
    if (cavo_rt_format_128(NULL, 40, 0, 0, 0) != 0) return 26;
    return 0;
}
static int pipe_error(void) {
#if !defined(_WIN32)
    int pair[2];
    if (pipe(pair) != 0) return 6;
    int saved = dup(1);
    if (saved < 0 || dup2(pair[1], 1) < 0) return 7;
    close(pair[0]); close(pair[1]);
    uint64_t written = 99;
    int error = cavo_rt_io_write_sync(1, "x", 1, 0, &written);
    if (dup2(saved, 1) < 0) return 8;
    close(saved);
    if (error != EPIPE || written != 0) return 9;
#endif
    return 0;
}
int main(void) {
    if (format() != 0) return 10;
    int wide = format128();
    if (wide != 0) return wide;
    if (cavo_rt_io_error_kind(EINTR) != 1 || cavo_rt_io_error_kind(EAGAIN) != 1) return 11;
    if (cavo_rt_io_error_kind(ECANCELED) != 2 || cavo_rt_io_error_kind(ETIMEDOUT) != 2) return 12;
    errno = EINTR;
    if (cavo_rt_io_error(-1) != EINTR || cavo_rt_io_error(0) != EIO) return 13;
    if (cavo_rt_io_validate(3, 0, 0) != EINVAL || cavo_rt_io_validate(1, INT64_MAX, 1) != EOVERFLOW) return 14;
    if (cavo_rt_io_initialize(NULL) != 0) return 15;
    int failure = pipe_error();
    if (cavo_rt_io_finalize() != 0) return 16;
    return failure;
}
"#;

#[test]
fn bounded_c_formatting_error_and_pipe_helpers_obey_their_contracts() {
    let options = Options {
        llvm_bin: std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from),
        runtime: Runtime::None,
        ..Options::default()
    };
    let compiler = match Compiler::new(&options) {
        Ok(compiler) => compiler,
        Err(error) => {
            assert!(
                std::env::var_os("CAVO_NATIVE_REQUIRED").is_none(),
                "{error}"
            );
            return;
        }
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("target");
    let scratch = scratch::Scratch::new(&root).unwrap();
    let output = compile_helpers(&compiler, &scratch);
    assert!(Command::new(output).status().unwrap().success());
}

fn compile_helpers(compiler: &Compiler, scratch: &scratch::Scratch) -> PathBuf {
    scratch
        .write("cavo.h", include_str!("../../runtime/cavo.h"))
        .unwrap();
    let runtime = scratch
        .write("io.c", include_str!("../../runtime/io.c"))
        .unwrap();
    let support = scratch
        .write("support.c", include_str!("../../runtime/support.c"))
        .unwrap();
    let source = scratch.write("helpers.c", HELPERS).unwrap();
    let output = scratch.file(if cfg!(windows) {
        "helpers.exe"
    } else {
        "helpers"
    });
    let mut args: Vec<std::ffi::OsString> = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
        .into_iter()
        .map(Into::into)
        .collect();
    args.extend(compiler.tools.system_flags.iter().cloned());
    if !cfg!(windows) {
        args.push("-pthread".into());
        args.push("-fsanitize=address,undefined".into());
    }
    args.extend([
        runtime.into_os_string(),
        support.into_os_string(),
        source.into_os_string(),
        "-o".into(),
        output.clone().into_os_string(),
    ]);
    compiler.tools.invoke("clang", args, false).unwrap();
    output
}
