use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
#[path = "native_io/abstractions.rs"]
mod abstractions;
#[path = "native_io/buffers.rs"]
mod buffers;
#[cfg(unix)]
#[path = "support/c_fixture.rs"]
mod c_fixture;
#[path = "native_io/callables.rs"]
mod callables;
#[path = "native_io/debug.rs"]
mod debug;
#[path = "native_io/expressions.rs"]
mod expressions;
#[path = "native_io/foundations.rs"]
mod foundations;
#[path = "native_io/fstrings.rs"]
mod fstrings;
#[path = "native_io/regressions.rs"]
mod regressions;
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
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
            "native-io-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn build(&self, source: &str, runtime: Runtime, optimization: Optimization) -> Option<PathBuf> {
        let options = options(runtime, optimization)?;
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add(self.0.join("io.cavo"), source.into())
            .unwrap();
        compilation.parse(file);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let output = self.0.join(if cfg!(windows) {
            "program.exe"
        } else {
            "program"
        });
        native::build(
            &mut program,
            &compilation.symbols,
            &options,
            OutputKind::Executable,
            &output,
        )
        .unwrap_or_else(|error| {
            let source = error.span.map(|span| {
                let file = compilation.sources.file(span.file);
                (
                    file.path.display().to_string(),
                    file.location(span.start),
                    file.slice(span),
                )
            });
            panic!("{error:#?}\nsource: {source:?}");
        });
        Some(output)
    }
}
impl Drop for Fixture {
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
                .find(|path| path.join("llc").is_file())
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
    if llvm.is_none() || runtime == Runtime::Llam && !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "native I/O tests need the qualified compiler/runtime"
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

fn capture(executable: &Path, stdout: Stdio) -> Output {
    let mut child = Command::new(executable)
        .stdout(stdout)
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let out = child.stdout.take().map(read_pipe);
    let error = read_pipe(child.stderr.take().unwrap());
    let status = wait(&mut child);
    Output {
        status,
        stdout: out.map_or_else(Vec::new, |reader| reader.join().unwrap()),
        stderr: error.join().unwrap(),
    }
}

fn read_pipe(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        pipe.read_to_end(&mut bytes).unwrap();
        bytes
    })
}

fn wait(child: &mut Child) -> std::process::ExitStatus {
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("native I/O did not complete");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[cfg(unix)]
#[test]
fn posix_owned_descriptors_and_disconnected_writes_under_sanitizers() {
    let fixture = Fixture::new();
    let executable = fixture.0.join("descriptor-check");
    if c_fixture::build(
        &executable,
        &["runtime/sys_io.c", "tests/fixtures/runtime-descriptors.c"],
    ) {
        let mut child = Command::new(executable)
            .current_dir(&fixture.0)
            .stdin(Stdio::null())
            .spawn()
            .unwrap();
        assert!(wait(&mut child).success());
    }
}

#[test]
fn stdout_stderr_and_integer_boundaries_work_with_and_without_llam() {
    let source = r#"
        bool bytes(Result<usize, io::Error> result, usize expected) {
            return match (move result) { Result::Ok(n) => n == expected, Result::Err(_) => false };
        }
        i32 main() {
            if (!bytes(io::print("hello"), 5)) { return 81; }
            if (!bytes(io::println(""), 1)) { return 82; }
            if (!bytes(io::print(""), 0)) { return 83; }
            if (!bytes(io::println("héllo\0"), 8)) { return 84; }
            if (!bytes(io::println_i32(-2147483648), 12)) { return 85; }
            if (!bytes(io::println_i64(-9223372036854775808), 21)) { return 86; }
            if (!bytes(io::println_i64(9223372036854775807), 20)) { return 87; }
            if (!bytes(io::print_i32(0), 1)) { return 88; }
            if (!bytes(io::println_i64(550), 4)) { return 89; }
            if (!bytes(io::eprint("err"), 3)) { return 90; }
            if (!bytes(io::eprintln("or"), 3)) { return 91; }
            if (!bytes(io::eprintln_i32(-7), 3)) { return 92; }
            if (!bytes(io::eprint_i64(99), 2)) { return 93; }
            if (!bytes(io::eprintln_i64(-1), 3)) { return 94; }
            return 42;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{runtime:?} {optimization:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(
                output.stdout,
                "hello\nhéllo\0\n-2147483648\n-9223372036854775808\n9223372036854775807\n0550\n"
                    .as_bytes()
            );
            assert_eq!(output.stderr, b"error\n-7\n99-1\n");
        }
    }
}

#[test]
fn concurrent_calls_remain_whole_even_when_the_pipe_needs_multiple_writes() {
    let a = "A".repeat(8192);
    let b = "B".repeat(8192);
    let source = format!(
        r#"
        i32 child(i32 which) {{
            for (usize i = 0; i < 8; i += 1) {{
                Result<usize, io::Error> result;
                if (which == 0) {{ result = io::println("{a}"); }} else {{ result = io::println("{b}"); }}
                match (move result) {{ Result::Ok(n) => {{ if (n != 8193) {{ return 81; }} }}, Result::Err(_) => {{ return 82; }} }};
            }}
            return 0;
        }}
        i32 finish<'s>(task::Task<'s, i32> t) {{ return match (t.join()) {{ Result::Ok(n) => n, Result::Err(_) => 83 }}; }}
        i32 main() {{
            scope {{
                auto first = spawn child(0);
                auto second = spawn child(1);
                i32 x = match (move first) {{ Result::Ok(t) => finish(move t), Result::Err(_) => 84 }};
                i32 y = match (move second) {{ Result::Ok(t) => finish(move t), Result::Err(_) => 85 }};
                return x + y;
            }}
        }}
    "#
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(&source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<_> = output.stdout.split(|&byte| byte == b'\n').collect();
        assert_eq!(lines.len(), 17);
        assert!(lines.last().unwrap().is_empty());
        assert_eq!(
            lines.iter().filter(|line| **line == a.as_bytes()).count(),
            8
        );
        assert_eq!(
            lines.iter().filter(|line| **line == b.as_bytes()).count(),
            8
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn write_errors_keep_progress_and_release_serialization_for_the_other_stream() {
    let source = "i32 main() { auto result = io::println(\"cannot write\"); match (move result) { Result::Err(error) => { if (error.code <= 0 || error.written != 0) { return 81; } }, Result::Ok(_) => { return 82; } }; auto next = io::eprintln(\"handled\"); return match (move next) { Result::Ok(8) => 51, _ => 83 }; }";
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let file = fs::File::open(if cfg!(windows) { "NUL" } else { "/dev/null" }).unwrap();
            let output = capture(&executable, Stdio::from(file));
            assert_eq!(
                output.status.code(),
                Some(51),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stderr, b"handled\n");
        }
    }
}

#[test]
fn a_selected_count_reference_is_updated_without_stale_scalar_facts() {
    let source = r#"
        @intrinsic(io_write) @effects(park, cancel, write_memory)
        i32 direct(&str text, i32 stream, bool newline, &mut usize written);
        &'a mut usize select<'a>(bool first, &'a mut usize a, &'a mut usize b) {
            if (first) { return move a; }
            return move b;
        }
        i32 main() {
            usize a = 0;
            usize b = 0;
            auto target = select(true, &mut a, &mut b);
            i32 code = direct("hello", 1, false, move target);
            if (code != 0 || a != 5 || b != 0) { return 81; }
            return 42;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, runtime, Optimization::O2) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"hello");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn env_args_vars_and_stdin_work_in_both_runtimes() {
    let source = r#"
        import std::env;
        i32 main() {
            if (env::args_len() != 3) { return 81; }
            auto a1 = match (env::arg(1)) {
                Result::Ok(Option::Some(s)) => move s,
                _ => { return 82; },
            };
            if (!std::slice::eq_bytes(a1.as_bytes(), std::str::as_bytes("alpha"))) { return 83; }
            auto a2 = match (env::arg(2)) {
                Result::Ok(Option::Some(s)) => move s,
                _ => { return 84; },
            };
            if (!std::slice::eq_bytes(a2.as_bytes(), std::str::as_bytes("가🦊"))) { return 85; }
            if (match (env::arg(3)) { Result::Ok(Option::None) => false, _ => true }) { return 86; }

            auto v = match (env::var("CAVO_SYS_IO_VAR")) {
                Result::Ok(Option::Some(s)) => move s,
                _ => { return 87; },
            };
            if (!std::slice::eq_bytes(v.as_bytes(), std::str::as_bytes("ok=42"))) { return 88; }
            if (match (env::var("CAVO_SYS_IO_MISSING_XYZ")) { Result::Ok(Option::None) => false, _ => true }) { return 89; }
            if (match (env::var("BAD\0NAME")) { Result::Ok(Option::None) => false, _ => true }) { return 90; }

            u8[32] buf = [0; 32];
            usize total = 0;
            while (total < 11) {
                usize got = match (io::read_stdin(&mut buf)) {
                    Result::Ok(n) => n,
                    Result::Err(_) => { return 91; },
                };
                if (got == 0) { break; }
                total += got;
                if (total == 11 && !std::slice::eq_bytes(&buf, &buf)) { return 92; }
            }
            if (total != 11) { return 93; }
            auto eof = match (io::read_stdin(&mut buf)) {
                Result::Ok(n) => n,
                Result::Err(_) => { return 94; },
            };
            if (eof != 0) { return 95; }
            return 42;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let mut child = Command::new(&executable)
                .args(["alpha", "가🦊"])
                .env("CAVO_SYS_IO_VAR", "ok=42")
                .env_remove("CAVO_SYS_IO_MISSING_XYZ")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            {
                use std::io::Write;
                let mut stdin = child.stdin.take().unwrap();
                stdin.write_all(b"hello stdin").unwrap();
            }
            let stderr = read_pipe(child.stderr.take().unwrap());
            let status = wait(&mut child);
            let err_bytes = stderr.join().unwrap();
            assert_eq!(
                status.code(),
                Some(42),
                "{runtime:?}/{optimization:?}: {}",
                String::from_utf8_lossy(&err_bytes)
            );
            assert!(err_bytes.is_empty());
        }
    }
}

#[test]
fn fs_create_write_read_metadata_drop_and_remove_work_in_both_runtimes() {
    let source = r#"
        import std::env;
        import std::fs;
        i32 main() {
            auto path_owned = match (env::arg(1)) {
                Result::Ok(Option::Some(s)) => move s,
                _ => { return 81; },
            };
            &str path = path_owned.as_str();
            {
                auto file = match (fs::File::create(path)) {
                    Result::Ok(f) => move f,
                    Result::Err(_) => { return 82; },
                };
                auto wrote = match (file.write_all(std::str::as_bytes("hello cavo"))) {
                    Result::Ok(n) => n,
                    Result::Err(_) => { return 83; },
                };
                if (wrote != 10) { return 84; }
                if (match (file.sync_all()) { Result::Ok(_) => false, Result::Err(_) => true }) { return 85; }
                // Let RAII Drop close `file` at end of scope.
            }
            {
                auto app = match (fs::File::append(path)) {
                    Result::Ok(f) => move f,
                    Result::Err(_) => { return 86; },
                };
                if (match (app.write_all(std::str::as_bytes("!"))) { Result::Ok(1) => false, _ => true }) { return 87; }
                if (match (app.close()) { Result::Ok(_) => false, Result::Err(_) => true }) { return 88; }
            }
            auto meta = match (fs::metadata(path)) {
                Result::Ok(m) => m,
                Result::Err(_) => { return 89; },
            };
            if (!meta.is_file || meta.is_dir || meta.size != 11) { return 90; }

            auto reader = match (fs::File::open(path)) {
                Result::Ok(f) => move f,
                Result::Err(_) => { return 91; },
            };
            u8[32] buf = [0; 32];
            usize n = match (reader.read(&mut buf)) {
                Result::Ok(k) => k,
                Result::Err(_) => { return 92; },
            };
            if (n != 11) { return 93; }
            if (buf[0] != 104 || buf[10] != 33) { return 94; }
            if (match (reader.close()) { Result::Ok(_) => false, Result::Err(_) => true }) { return 95; }

            // Embedded NUL in path must be rejected cleanly with error.
            if (match (fs::File::open("bad\0path")) { Result::Err(_) => false, Result::Ok(_) => true }) { return 96; }
            if (match (fs::remove_file(path)) { Result::Ok(_) => false, Result::Err(_) => true }) { return 97; }
            if (match (fs::metadata(path)) { Result::Err(_) => false, Result::Ok(_) => true }) { return 98; }
            return 42;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let target_file = fixture.0.join("sample.txt");
            let mut child = Command::new(&executable)
                .arg(&target_file)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let stderr = read_pipe(child.stderr.take().unwrap());
            let status = wait(&mut child);
            let err_bytes = stderr.join().unwrap();
            assert_eq!(
                status.code(),
                Some(42),
                "{runtime:?}/{optimization:?}: {}",
                String::from_utf8_lossy(&err_bytes)
            );
            assert!(!target_file.exists(), "remove_file must unlink target");
        }
    }
}

#[test]
fn fs_positioned_io_directory_sync_and_locks_work_in_both_runtimes() {
    let source = r#"
        import std::env;
        import std::fs;

        Result<i32, io::Error> file_ops(&str path) {
            auto file = fs::File::open_rw_or_create(path)?;
            if (file.write_all(std::str::as_bytes("abcdef"))? != 6) { return Result::Ok(81); }
            if (file.seek(1)? != 1) { return Result::Ok(82); }
            u8[2] buffer = [0; 2];
            if (file.read_at(&mut buffer, 4)? != 2 || buffer[0] != 101) { return Result::Ok(83); }
            if (file.write_at(std::str::as_bytes("YZ"), 2)? != 2) { return Result::Ok(84); }
            if (file.read(&mut buffer)? != 2 || buffer[0] != 98 || buffer[1] != 89) { return Result::Ok(85); }
            if (file.read_at(&mut buffer, u64::MAX).is_ok()) { return Result::Ok(86); }
            if (file.truncate(u64::MAX).is_ok() || file.len()? != 6) { return Result::Ok(94); }
            file.truncate(4)?;
            if (file.len()? != 4 || !file.try_lock_exclusive()?) { return Result::Ok(87); }

            auto other = fs::File::open_rw(path)?;
            if (other.try_lock_exclusive()?) { return Result::Ok(88); }
            file.sync_all()?;
            file.close()?;
            if (!other.try_lock_exclusive()?) { return Result::Ok(89); }
            return Result::Ok(42);
        }

        Result<i32, io::Error> run(&str path, &str destination, &str directory) {
            i32 result = file_ops(path)?;
            if (result != 42) { return Result::Ok(result); }
            {
                auto append = fs::File::append(path)?;
                if (append.write_at(std::str::as_bytes("!"), 0).is_ok()) { return Result::Ok(90); }
            }
            if (fs::rename(path, "bad\0path").is_ok()) { return Result::Ok(91); }
            fs::rename(path, destination)?;
            fs::sync_dir(directory)?;
            if (fs::sync_dir(destination).is_ok()) { return Result::Ok(92); }
            return Result::Ok(42);
        }

        i32 main() {
            auto file = match (env::arg(1)) { Result::Ok(Option::Some(s)) => move s, _ => { return 70; } };
            auto target = match (env::arg(2)) { Result::Ok(Option::Some(s)) => move s, _ => { return 71; } };
            auto dir = match (env::arg(3)) { Result::Ok(Option::Some(s)) => move s, _ => { return 72; } };
            return match (run(file.as_str(), target.as_str(), dir.as_str())) {
                Result::Ok(code) => code,
                Result::Err(error) => { io::println(f"fs error {error.code}"); 93 }
            };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let file = fixture.0.join("data");
            let destination = fixture.0.join("replacement");
            fs::write(&destination, b"old").unwrap();
            let output = Command::new(executable)
                .args([&file, &destination, &fixture.0])
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(42),
                "{runtime:?}/{optimization:?}: {output:?}"
            );
            assert!(!file.exists());
            assert_eq!(fs::read(destination).unwrap(), b"abYZ");
        }
    }
}

#[test]
fn net_loopback_tcp_echo_and_read_deadline_work_under_llam() {
    let source = r#"
        import std::net;
        import std::time;

        i32 server(net::TcpListener listener) {
            auto conn = match (listener.accept()) {
                Result::Ok(s) => move s,
                Result::Err(_) => { return 71; },
            };
            u8[16] buf = [0; 16];
            usize n = match (conn.read(&mut buf)) {
                Result::Ok(k) => k,
                Result::Err(_) => { return 72; },
            };
            if (n != 4) { return 73; }
            u8[4] reply = [buf[0], buf[1], buf[2], buf[3]];
            if (match (conn.write_all(&reply)) { Result::Ok(4) => false, _ => true }) { return 74; }
            // Keep connection open briefly so client's read_until expires cleanly.
            match (time::Deadline::after(time::Duration::from_nanos(80000000))) {
                Option::Some(wait_dl) => { time::sleep_until(wait_dl); },
                Option::None => {},
            };
            return 0;
        }

        i32 main() {
            auto listener = match (net::TcpListener::bind_loopback(0)) {
                Result::Ok(l) => move l,
                Result::Err(_) => { return 81; },
            };
            u16 port = match (listener.local_port()) {
                Result::Ok(p) => p,
                Result::Err(_) => { return 82; },
            };
            if (port == 0) { return 83; }

            i32 client_status = 0;
            i32 server_status = 0;
            scope {
                auto srv = spawn server(move listener);
                auto stream = match (net::TcpStream::connect_loopback(port)) {
                    Result::Ok(s) => move s,
                    Result::Err(_) => { return 84; },
                };
                if (match (stream.write_all(std::str::as_bytes("ping"))) { Result::Ok(4) => false, _ => true }) {
                    return 85;
                }
                u8[16] echo = [0; 16];
                usize got = match (stream.read(&mut echo)) {
                    Result::Ok(k) => k,
                    Result::Err(_) => { return 86; },
                };
                if (got != 4 || echo[0] != 112 || echo[1] != 105 || echo[2] != 110 || echo[3] != 103) {
                    return 87;
                }
                auto dl = match (time::Deadline::after(time::Duration::from_nanos(20000000))) {
                    Option::Some(d) => d,
                    Option::None => { return 88; },
                };
                client_status = match (stream.read_until(&mut echo, dl)) {
                    Result::Err(err) => if (net::is_timeout(err)) { 0 } else { 88 },
                    Result::Ok(_) => 89,
                };
                server_status = match (move srv) {
                    Result::Ok(task) => match (task.join()) { Result::Ok(c) => c, Result::Err(_) => 90 },
                    Result::Err(_) => 91,
                };
            }
            if (client_status != 0) { return client_status; }
            if (server_status != 0) { return server_status; }
            return 42;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "Llam/{optimization:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
#[cfg(unix)]
fn net_explicit_ipv4_and_ipv6_endpoints_work_in_both_runtime_modes() {
    let source = r#"
        import std::net;

        Result<bool, io::Error> exchange(&net::TcpListener listener, net::SocketAddr peer) {
            auto client = net::TcpStream::connect(peer)?;
            auto server = listener.accept()?;
            client.write_all(&[255u8])?;
            u8[1] reply = [0];
            usize n = server.read(&mut reply)?;
            return Result::Ok(n == 1 && reply[0] == 255);
        }

        Result<bool, io::Error> exercise() {
            auto v4 = net::TcpListener::bind(net::SocketAddr::V4([0; 4], 0))?;
            auto v6 = net::TcpListener::bind(net::SocketAddr::V6([0; 16], 0, 0))?;
            u16 port4 = v4.local_port()?;
            u16 port6 = v6.local_port()?;
            u8[16] loopback6 = [0; 16];
            loopback6[15] = 1;
            return Result::Ok(port4 != 0 && port6 != 0
                && exchange(&v4, net::SocketAddr::V4([127, 0, 0, 1], port4))?
                && exchange(&v6, net::SocketAddr::V6(loopback6, port6, 0))?);
        }

        i32 main() {
            return match (exercise()) { Result::Ok(true) => 42, _ => 71 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                continue;
            };
            let output = capture(&executable, Stdio::null());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{runtime:?}/{optimization:?}: {output:?}"
            );
        }
    }
}

#[test]
#[cfg(unix)]
fn net_stack_deadlines_addresses_and_unix() {
    let source = include_str!("fixtures/net_stack.cavo");
    for runtime in [Runtime::None, Runtime::Llam] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, runtime, Optimization::O2) else {
            continue;
        };
        let mut process = Command::new(executable)
            .current_dir(&fixture.0)
            .spawn()
            .unwrap();
        assert_eq!(wait(&mut process).code(), Some(0), "{runtime:?}");
    }
}

#[test]
#[cfg(unix)]
fn sync_tcp_without_deadline_waits_for_delayed_reads_and_writes() {
    let listener = std::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0)).unwrap();
    let source = r#"
        import std::net;
        i32 main() {
            auto stream = match (net::TcpStream::connect_loopback(PORT)) {
                Result::Ok(stream) => move stream,
                Result::Err(_) => { return 89; }
            };
            u8[1] start = [0u8];
            match (stream.read(&mut start)) {
                Result::Ok(1) => {},
                _ => { return 90; }
            };
            if (start[0] != 42) { return 91; }
            u8[1048576] data = [7u8; 1048576];
            for (usize block = 0; block < 16; block += 1) {
                match (stream.write_all(&data)) {
                    Result::Ok(1048576) => {},
                    _ => { return 92; }
                };
            }
            return match (stream.close()) {
                Result::Ok(_) => 42,
                Result::Err(_) => 93
            };
        }
    "#
    .replace("PORT", &listener.local_addr().unwrap().port().to_string());
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(&source, Runtime::None, Optimization::O2) else {
        return;
    };
    let peer = std::thread::spawn(move || {
        use std::io::Write;
        let (mut stream, _) = listener.accept().unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        std::thread::sleep(Duration::from_millis(50));
        stream.write_all(&[42]).unwrap();
        std::thread::sleep(Duration::from_millis(50));
        std::io::copy(&mut stream, &mut std::io::sink()).unwrap()
    });
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
    assert_eq!(peer.join().unwrap(), 16 * 1_048_576);
}

#[test]
#[cfg(unix)]
fn sync_tcp_write_until_times_out_under_backpressure() {
    // Keep the listener alive without accepting or reading. The kernel will
    // eventually stop accepting bytes from the connected socket.
    let listener = std::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0)).unwrap();
    let source = r#"
        import std::net;
        import std::time;
        i32 main() {
            auto stream = match (net::TcpStream::connect_loopback(PORT)) {
                Result::Ok(stream) => move stream,
                Result::Err(_) => { return 91; }
            };
            u8[1048576] data = [1u8; 1048576];
            auto deadline = match (time::Deadline::after(time::Duration::from_nanos(100000000))) {
                Option::Some(deadline) => deadline,
                Option::None => { return 92; }
            };
            usize sent = 0;
            for (usize attempt = 0; attempt < 128; attempt += 1) {
                match (stream.write_until(&data, deadline)) {
                    Result::Ok(count) => { sent += count; },
                    Result::Err(err) => {
                        return if (net::is_timeout(err) && sent > 0 && err.written == 0) { 42 } else { 93 };
                    }
                };
            }
            return 94;
        }
    "#
    .replace("PORT", &listener.local_addr().unwrap().port().to_string());
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(&source, Runtime::None, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::null());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{optimization:?}: {output:?}"
        );
    }
}

#[test]
#[cfg(unix)]
fn managed_tcp_write_until_times_out_under_backpressure() {
    // Neither end reads, so each send must park for writability and then see
    // its deadline. Darwin ignores MSG_DONTWAIT on a blocking stream whose
    // send buffer is full: LLAM's direct send would wait in the kernel while
    // holding its worker, and the deadline could never fire.
    let source = r#"
        import std::net;
        import std::time;

        Result<Vec<u8>, AllocError> payload(usize size) {
            u8[4096] block = [1u8; 4096];
            auto output = Vec::<u8>::with_capacity(size)?;
            while (output.len() < size) {
                std::vec::extend_bytes(&mut output, &block, 0, 4096)?;
            }
            return Result::Ok(move output);
        }

        // 0 when some bytes were accepted before a timeout that wrote none.
        i32 fill(&mut net::TcpStream stream, &[u8] data) {
            auto deadline = match (time::Deadline::after(time::Duration::from_nanos(100000000))) {
                Option::Some(deadline) => deadline,
                Option::None => { return 2; }
            };
            usize sent = 0;
            for (usize attempt = 0; attempt < 128; attempt += 1) {
                match (stream.write_until(data, deadline)) {
                    Result::Ok(count) => { sent += count; },
                    Result::Err(err) => {
                        return if (net::is_timeout(err) && sent > 0 && err.written == 0) { 0 } else { 3 };
                    }
                };
            }
            return 4;
        }

        i32 main() {
            auto data = match (payload(1048576)) { Result::Ok(bytes) => move bytes, Result::Err(_) => { return 81; } };
            auto listener = match (net::TcpListener::bind_loopback(0)) { Result::Ok(l) => move l, Result::Err(_) => { return 82; } };
            u16 port = match (listener.local_port()) { Result::Ok(p) => p, Result::Err(_) => { return 83; } };
            auto client = match (net::TcpStream::connect_loopback(port)) { Result::Ok(s) => move s, Result::Err(_) => { return 84; } };
            auto server = match (listener.accept()) { Result::Ok(s) => move s, Result::Err(_) => { return 85; } };
            i32 connected = fill(&mut client, data.as_slice());
            if (connected != 0) { return 50 + connected; }
            i32 accepted = fill(&mut server, data.as_slice());
            if (accepted != 0) { return 60 + accepted; }
            return 42;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::null());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{optimization:?}: {output:?}"
        );
    }
}

#[test]
fn native_execution_validates_all_five_type_and_borrow_improvements() {
    let source = r#"
        @effects() @bounded i32 leaf() { return 10; }
        @effects(panic) @bounded i32 noisy() { return 12; }
        @effects(E, poll, cancel) i32 both<effect E>(fn() -> i32 @effects(E) a, fn() -> i32 @effects(E) b) {
            return a() + b();
        }

        struct Twelve {
            u8 f0; u8 f1; u8 f2; u8 f3; u8 f4; u8 f5;
            u8 f6; u8 f7; u8 f8; u8 f9; u8 f10; u8 f11;
        }
        i32 classify_byte(u8 v) {
            return match (v) { 0..=99 => 1, 100..=255 => 2 };
        }
        i32 classify_twelve(Twelve s) {
            return match (s) {
                Twelve {
                    f0: 0 | 1, f1: 0 | 1, f2: 0 | 1, f3: 0 | 1, f4: 0 | 1, f5: 0 | 1,
                    f6: 0 | 1, f7: 0 | 1, f8: 0 | 1, f9: 0 | 1, f10: 0 | 1, f11: 0 | 1
                } => 5,
                _ => 0,
            };
        }

        void swap_i32(&mut i32 a, &mut i32 b) {
            i32 tmp = *a;
            *a = *b;
            *b = tmp;
        }

        usize tail_len<const usize N>(i32[N + 1] values) { return N; }

        struct ErrA { i32 code; }
        struct ErrB { i32 code; }
        struct AppErr { i32 code; }
        impl From<ErrA> for AppErr {
            @effects() @bounded AppErr from(ErrA v) { return AppErr { code: v.code }; }
        }
        impl From<ErrB> for AppErr {
            @effects() @bounded AppErr from(ErrB v) { return AppErr { code: v.code }; }
        }
        Result<i32, ErrA> ok_a(i32 n) { return Result::Ok(n); }
        Result<i32, ErrB> ok_b(i32 n) { return Result::Ok(n); }
        Result<i32, ErrB> err_b(i32 code) { return Result::Err(ErrB { code: code }); }

        i32 main() {
            i32 eff = both(leaf, noisy); // 22
            i32 byte_cls = classify_byte(200); // 2
            auto twelve = Twelve {
                f0: 1, f1: 0, f2: 1, f3: 0, f4: 1, f5: 0,
                f6: 1, f7: 0, f8: 1, f9: 0, f10: 1, f11: 0,
            };
            i32 or_cls = classify_twelve(move twelve); // 5

            i32[3] xs = [3, 9, 4];
            swap_i32(&mut xs[0], &mut xs[1]); // xs = [9, 3, 4]
            usize n = tail_len(xs); // 2

            auto good = try {
                i32 a = ok_a(xs[0])?;
                i32 b = ok_b(xs[1])?;
                a - b
            }; // Ok(6)
            auto bad = try {
                i32 a = ok_a(1)?;
                i32 b = err_b(5)?;
                a + b
            }; // Err(AppErr { code: 5 })
            i32 good_val = match (move good) { Result::Ok(v) => v, Result::Err(_) => 0 }; // 6
            i32 bad_val = match (move bad) { Result::Ok(_) => 0, Result::Err(e) => e.code }; // 5
            // 22 + 2 + 5 + 2 + 6 + 5 = 42
            return eff + byte_cls + or_cls + (n as i32) + good_val + bad_val;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "Llam/{optimization:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
    }
}
