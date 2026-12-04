use super::*;

const MIXED: &str = r#"
    i32 main() {
        auto line = fmt::buffer::<128>();
        line.push("chunk "); line.push_i32(25000); line.push(" primes ");
        line.push_usize(550); line.push(" "); line.push_i32(-2147483648);
        line.push(" "); line.push_i64(-9223372036854775808);
        line.push(" "); line.push_usize(18446744073709551615); line.push(" hé\0");
        usize expected = line.len() + 1;
        match (line.println()) { Result::Ok(n) => { if (n != expected) { return 81; } }, Result::Err(_) => { return 82; } };
        line.clear();
        line.push_i32(2147483647); line.push(" "); line.push_i64(9223372036854775807);
        line.push(" "); line.push_i32(0); line.push(" "); line.push_i64(0);
        line.push(" "); line.push_usize(0);
        match (line.eprintln()) { Result::Ok(_) => {}, Result::Err(_) => { return 83; } };
        return 42;
    }
"#;

#[test]
fn mixed_numeric_lines_preserve_bytes_and_integer_extremes() {
    let out = "chunk 25000 primes 550 -2147483648 -9223372036854775808 18446744073709551615 hé\0\n";
    let error = b"2147483647 9223372036854775807 0 0 0\n";
    modes(MIXED, out.as_bytes(), error);
}

fn modes(source: &str, stdout: &[u8], stderr: &[u8]) {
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
            assert_eq!(output.stdout, stdout);
            assert_eq!(output.stderr, stderr);
        }
    }
}

const CAPACITY: &str = r#"
    i32 main() {
        auto small = fmt::buffer::<3>();
        if (!small.push("hé") || small.len() != 3 || small.capacity() != 3) { return 81; }
        if (small.push("!") || small.push("") || !small.failed() || small.len() != 3) { return 82; }
        match (small.println()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 83; } };
        match (small.eprintln()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 84; } };
        small.clear();
        if (small.failed() || small.len() != 0 || !small.push("ok")) { return 85; }
        match (small.println()) { Result::Ok(3) => {}, _ => { return 86; } };
        auto empty = fmt::buffer::<0>();
        match (empty.println()) { Result::Ok(1) => {}, _ => { return 87; } };
        if (empty.push_i32(-1) || empty.len() != 0 || !empty.failed()) { return 88; }
        match (empty.eprintln()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 89; } };
        empty.clear();
        match (empty.eprintln()) { Result::Ok(1) => {}, _ => { return 90; } };
        auto exact = fmt::buffer::<20>();
        if (!exact.push_i64(-9223372036854775808) || exact.len() != 20) { return 91; }
        match (exact.println()) { Result::Ok(21) => {}, _ => { return 92; } };
        auto short = fmt::buffer::<19>();
        if (short.push_usize(18446744073709551615) || short.len() != 0) { return 93; }
        match (short.println()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 94; } };
        return 42;
    }
"#;

#[test]
fn capacity_errors_are_sticky_atomic_and_recoverable_by_clear() {
    modes(CAPACITY, b"ok\n\n-9223372036854775808\n", b"\n");
}

const PREFIX: &str = r#"
    i32 main() {
        u8[4] bytes = [97, 0, 98, 99];
        match (io::println_bytes(&bytes, 5)) {
            Result::Err(error) => { if (error.code <= 0 || error.written != 0) { return 81; } },
            _ => { return 82; }
        };
        match (io::print_bytes(&bytes, 18446744073709551615)) { Result::Err(_) => {}, _ => { return 83; } };
        match (io::print_bytes(&bytes, 0)) { Result::Ok(0) => {}, _ => { return 84; } };
        match (io::println_bytes(&bytes, 3)) { Result::Ok(4) => {}, _ => { return 85; } };
        match (io::eprint_bytes(&bytes, 2)) { Result::Ok(2) => {}, _ => { return 86; } };
        match (io::eprintln_bytes(&bytes, 0)) { Result::Ok(1) => {}, _ => { return 87; } };
        return 42;
    }
"#;

#[test]
fn byte_prefixes_reject_out_of_range_lengths_before_writing_anything() {
    modes(PREFIX, b"a\0b\n", b"a\0\n");
}

const CONCURRENT: &str = r#"
    i32 child(i32 chunk) {
        for (usize n = 0; n < 16; n += 1) {
            auto line = fmt::buffer::<64>();
            line.push("chunk "); line.push_i32(chunk); line.push(" ");
            line.push_usize(n); line.push(" primes "); line.push_usize(n + 10);
            match (line.println()) { Result::Ok(_) => {}, Result::Err(_) => { return 81; } };
        }
        return 0;
    }
    i32 finish<'s>(task::Task<'s, i32> t) { return match (t.join()) { Result::Ok(n) => n, Result::Err(_) => 82 }; }
    i32 main() {
        scope {
            auto a = spawn child(1); auto b = spawn child(2);
            i32 x = match (move a) { Result::Ok(t) => finish(move t), Result::Err(_) => 83 };
            i32 y = match (move b) { Result::Ok(t) => finish(move t), Result::Err(_) => 84 };
            return x + y;
        }
    }
"#;

#[test]
fn tasks_build_complete_numeric_lines_before_acquiring_output_serialization() {
    let mut expected = Vec::new();
    for chunk in 1..=2 {
        for n in 0..16 {
            expected.push(format!("chunk {chunk} {n} primes {}", n + 10));
        }
    }
    expected.sort();
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(CONCURRENT, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let out = String::from_utf8(output.stdout).unwrap();
        assert!(out.ends_with('\n'));
        let mut lines: Vec<_> = out.lines().collect();
        lines.sort();
        assert_eq!(lines, expected);
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn buffered_output_preserves_io_errors_and_releases_the_lease() {
    let source = r#"
        i32 main() {
            auto line = fmt::buffer::<16>(); line.push("cannot write");
            match (line.println()) {
                Result::Err(fmt::Error::Io(error)) => { if (error.code <= 0 || error.written != 0) { return 81; } },
                _ => { return 82; }
            };
            line.clear(); line.push("handled");
            return match (line.eprintln()) { Result::Ok(8) => 42, _ => 83 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, runtime, Optimization::O2) else {
            return;
        };
        let file = fs::File::open(if cfg!(windows) { "NUL" } else { "/dev/null" }).unwrap();
        let output = capture(&executable, Stdio::from(file));
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stderr, b"handled\n");
    }
}
