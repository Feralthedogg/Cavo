#![cfg(unix)]

#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

use cavo_compiler::native::{Optimization, Runtime};
use std::{
    ffi::OsStr,
    fs,
    os::unix::ffi::OsStrExt,
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use support::Image;

const DIRECTORY: &str = r#"
import std::fs;

bool has_expected_name(&Vec<Vec<u8>> entries) {
    auto names = entries.as_slice();
    for (usize index = 0; index < entries.len(); index += 1) {
        auto bytes = names[index].as_slice();
        if (slice::len(bytes) == 2 && bytes[0] == NAME_FIRST_BYTE && bytes[1] == 65) { return true; }
    }
    return false;
}

i32 main() {
    if (fs::create_dir("created").is_err()) { return 1; }
    if (fs::create_dir("created").is_ok()) { return 2; }
    if (fs::read_dir("missing").is_ok()) { return 3; }
    auto empty = match (fs::read_dir("created")) { Result::Ok(entries) => move entries, _ => { return 4; } };
    if (!empty.is_empty()) { return 5; }
    auto entries = match (fs::read_dir("existing")) { Result::Ok(list) => move list, _ => { return 6; } };
    if (entries.len() != 81 || !has_expected_name(&entries)) { return 7; }
    return 0;
}
"#;

const RESOLVE: &str = r#"
import std::net;

i32 main() {
    auto ipv4 = match (net::resolve("127.0.0.1", 8123)) { Result::Ok(list) => move list, _ => { return 1; } };
    if (ipv4.len() != 1) { return 2; }
    match (ipv4.as_slice()[0]) {
        net::SocketAddr::V4(ip, port) => {
            if (ip[0] != 127 || ip[1] != 0 || ip[2] != 0 || ip[3] != 1 || port != 8123) { return 3; }
        },
        _ => { return 4; }
    };
    auto ipv6 = match (net::resolve("::1", 9123)) { Result::Ok(list) => move list, _ => { return 5; } };
    if (ipv6.len() != 1) { return 6; }
    match (ipv6.as_slice()[0]) {
        net::SocketAddr::V6(ip, port, scope_id) => {
            if (ip[0] != 0 || ip[15] != 1 || port != 9123 || scope_id != 0) { return 7; }
        },
        _ => { return 8; }
    };
    auto hosts = match (net::resolve("localhost", 80)) { Result::Ok(list) => move list, _ => { return 9; } };
    return if (hosts.is_empty() || net::resolve("", 80).is_ok()) { 10 } else { 0 };
}
"#;

const CAPTURE: &str = r#"
import std::process;

bool verify_capture(&process::Output result) {
    if (result.stdout.len() != 65537 || result.stderr.len() != 65537) { return false; }
    auto output = result.stdout.as_slice();
    auto errors = result.stderr.as_slice();
    if (output[65535] != 0 || output[65536] != 79 || errors[65535] != 0 || errors[65536] != 69) { return false; }
    return match (result.status) { process::ExitStatus::Exited(7) => true, _ => false };
}

i32 main() {
    auto captured = match (process::output_with_limit("/bin/sh",
        &["-c", "(head -c 65536 /dev/zero; printf O) & head -c 65536 /dev/zero >&2; printf E >&2; wait; exit 7"], 65537)) {
        Result::Ok(result) => move result,
        _ => { return 1; }
    };
    if (!verify_capture(&captured)) { return 2; }
    match (process::output_with_limit("/bin/sh", &["-c", "printf too-much >&2"], 4)) {
        Result::Err(process::Error::OutputLimit) => {},
        _ => { return 3; }
    };
    (&str)[0] no_arguments = [];
    if (process::output_with_limit("/cavo-no-such-executable", &no_arguments, 0).is_ok()) { return 4; }
    (&str)[0] repeated = ["unused"; 0];
    if (process::output_with_limit("/cavo-no-such-executable", &repeated, 0).is_ok()) { return 7; }
    auto empty = match (process::output("/bin/sh", &["-c", ":"])) {
        Result::Ok(result) => move result,
        _ => { return 5; }
    };
    return if (empty.stdout.is_empty() && empty.stderr.is_empty()) { 0 } else { 6 };
}
"#;

#[test]
fn directory_snapshots_keep_name_bytes_and_grow() {
    for (runtime, optimization) in test_profiles() {
        let image = Image::new();
        let names = image.0.join("existing");
        fs::create_dir(&names).unwrap();
        let byte = make_test_name(&names);
        let program = DIRECTORY.replace("NAME_FIRST_BYTE", &byte.to_string());
        if !image.build_runtime(&program, runtime, optimization) {
            continue;
        }
        for index in 0..80 {
            fs::write(names.join(format!("{index:0>64}")), b"").unwrap();
        }
        execute_in_image(&image);
        assert!(image.0.join("created").is_dir());
    }
}

fn make_test_name(directory: &std::path::Path) -> u8 {
    match fs::write(directory.join(OsStr::from_bytes(&[255, b'A'])), b"") {
        Ok(()) => 255,
        Err(error) if cfg!(target_os = "macos") && error.raw_os_error() == Some(92) => {
            // APFS rejects invalid UTF-8. Exercise it on filesystems that admit it.
            fs::write(directory.join("ZA"), b"").unwrap();
            b'Z'
        }
        Err(error) => panic!("create non-UTF-8 directory entry: {error}"),
    }
}

#[test]
fn resolver_returns_ipv4_ipv6_and_tcp_ports() {
    for (runtime, optimization) in test_profiles() {
        let image = Image::new();
        if image.build_runtime(RESOLVE, runtime, optimization) {
            execute_in_image(&image);
        }
    }
}

#[test]
fn process_capture_drains_both_pipes_and_checks_the_limit() {
    for (runtime, optimization) in test_profiles() {
        let image = Image::new();
        if image.build_runtime(CAPTURE, runtime, optimization) {
            execute_in_image(&image);
        }
    }
}

fn test_profiles() -> impl Iterator<Item = (Runtime, Optimization)> {
    [Runtime::None, Runtime::Llam]
        .into_iter()
        .flat_map(|runtime| {
            [Optimization::O0, Optimization::O2]
                .into_iter()
                .map(move |optimization| (runtime, optimization))
        })
}

fn execute_in_image(image: &Image) {
    let mut child = Command::new(image.0.join("program"))
        .current_dir(&image.0)
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(20);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() > deadline {
            child.kill().unwrap();
            let _ = child.wait();
            panic!("system I/O fixture timed out");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}
