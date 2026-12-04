use super::*;
use crate::syntax::format::Spec;
use std::{
    io::Write,
    process::{Command, Stdio},
};

struct Fixture {
    scratch: scratch::Scratch,
    executable: PathBuf,
}
impl Fixture {
    fn new() -> Option<Self> {
        let options = Options {
            runtime: Runtime::None,
            llvm_bin: std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from),
            ..Options::default()
        };
        let compiler = match Compiler::new(&options) {
            Ok(compiler) => compiler,
            Err(error) => {
                assert!(
                    std::env::var_os("CAVO_NATIVE_REQUIRED").is_none(),
                    "{error}"
                );
                return None;
            }
        };
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let scratch = scratch::Scratch::new(&root).unwrap();
        let executable = compile(&compiler, &scratch);
        Some(Self {
            scratch,
            executable,
        })
    }

    fn run(&self, cases: &[Case]) -> Vec<String> {
        let mut input = String::new();
        for case in cases {
            use std::fmt::Write;
            writeln!(
                input,
                "{} {} {} {} {} {} {} {}",
                case.kind,
                case.low,
                case.high,
                case.options,
                case.fill,
                case.width,
                case.precision,
                case.capacity
            )
            .unwrap();
        }
        let mut child = Command::new(&self.executable)
            .current_dir(&self.scratch.path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let writer = std::thread::spawn(move || {
            stdin.write_all(input.as_bytes()).unwrap();
        });
        let output = child.wait_with_output().unwrap();
        writer.join().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            output.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let lines: Vec<_> = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect();
        assert_eq!(lines.len(), cases.len());
        lines
    }
}

fn compile(compiler: &Compiler, scratch: &scratch::Scratch) -> PathBuf {
    scratch
        .write("cavo.h", include_str!("../../runtime/cavo.h"))
        .unwrap();
    let format = scratch
        .write("format.c", include_str!("../../runtime/format.c"))
        .unwrap();
    let float = scratch
        .write(
            "format_float.c",
            include_str!("../../runtime/format_float.c"),
        )
        .unwrap();
    let driver = scratch.write("driver.c", DRIVER).unwrap();
    let output = scratch.file(if cfg!(windows) {
        "format.exe"
    } else {
        "format"
    });
    let mut args: Vec<std::ffi::OsString> = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
        .into_iter()
        .map(Into::into)
        .collect();
    args.extend(compiler.tools.system_flags.iter().cloned());
    if !cfg!(windows) {
        args.push("-fsanitize=address,undefined".into());
    }
    args.extend([
        format.into_os_string(),
        float.into_os_string(),
        driver.into_os_string(),
        "-o".into(),
        output.clone().into_os_string(),
    ]);
    compiler.tools.invoke("clang", args, false).unwrap();
    output
}

#[derive(Clone)]
struct Case {
    kind: u32,
    low: u64,
    high: u64,
    options: u64,
    fill: u32,
    width: u64,
    precision: u64,
    capacity: u64,
}
impl Case {
    fn new(kind: u32, low: u64, high: u64, spec: &str) -> Self {
        let spec = Spec::parse(spec).unwrap();
        Self {
            kind,
            low,
            high,
            options: spec.options(),
            fill: u32::from(spec.fill),
            width: u64::from(spec.width),
            precision: spec.precision.map_or(0, |n| u64::from(n) + 1),
            capacity: 1536,
        }
    }
    fn float(value: f64, spec: &str) -> Self {
        Self::new(5, value.to_bits(), 0, spec)
    }
}

#[test]
fn scalar_and_float_boundaries_obey_specs_and_preserve_canaries() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let rows = [
        (Case::new(1, 42, 0, "04"), "0042"),
        (Case::new(1, (-7i128) as u64, u64::MAX, "04"), "-007"),
        (Case::new(2, 255, 0, "#06X"), "0X00FF"),
        (Case::new(2, 9, 0, "#b"), "0b1001"),
        (Case::new(3, 1, 0, "^8.2"), "   tr   "),
        (Case::float(1.0, ""), "1.0"),
        (Case::float(1.25, ""), "1.25"),
        (Case::float(-0.0, ""), "-0.0"),
        (Case::float(2.5, ".0f"), "2"),
        (Case::float(3.5, ".0f"), "4"),
        (Case::float(1.25, "+08.2f"), "+0001.25"),
        (Case::float(std::f64::consts::PI, ".2e"), "3.14e+00"),
        (Case::float(123000.0, ".3g"), "1.23e+05"),
        (Case::float(1000.0, ".6g"), "1000"),
        (Case::float(1.25, "#.6g"), "1.25000"),
        (Case::float(f64::from_bits(1), ""), "5.0e-324"),
        (Case::float(f64::MAX, ""), "1.7976931348623157e+308"),
        (Case::float(f64::INFINITY, ""), "inf"),
        (Case::float(f64::NEG_INFINITY, "+F"), "-INF"),
        (Case::float(f64::NAN, ""), "nan"),
        (Case::new(4, u64::from(1.2f32.to_bits()), 0, ""), "1.2"),
    ];
    let cases: Vec<_> = rows.iter().map(|(case, _)| case.clone()).collect();
    let actual = fixture.run(&cases);
    let expected: Vec<_> = rows.iter().map(|(_, expected)| *expected).collect();
    assert_eq!(actual, expected);
}

#[test]
fn unicode_character_plans_quote_escape_pad_and_reject_invalid_scalars() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let rows = [
        (Case::new(6, u64::from('가'), 0, ""), "가"),
        (Case::new(6, u64::from('😀'), 0, ""), "😀"),
        (Case::new(6, u64::from('가'), 0, "🦊^5"), "🦊🦊가🦊🦊"),
        (Case::new(6, u64::from('가'), 0, ".0"), ""),
        (Case::new(6, u64::from('가'), 0, "?"), "'가'"),
        (Case::new(6, 10, 0, "?"), "'\\n'"),
        (Case::new(6, 39, 0, "?"), "'\\''"),
        (Case::new(6, 92, 0, "?"), "'\\\\'"),
        (Case::new(6, 1, 0, "?"), "'\\x01'"),
        (Case::new(6, 0xd800, 0, ""), "ERR"),
        (Case::new(6, 0x110000, 0, ""), "ERR"),
        (Case::new(6, 97, 1, ""), "ERR"),
        (Case::new(6, 97, 0, "x"), "ERR"),
    ];
    let input: Vec<_> = rows.iter().map(|(case, _)| case.clone()).collect();
    let expected: Vec<_> = rows.iter().map(|(_, text)| *text).collect();
    assert_eq!(fixture.run(&input), expected);
}

#[test]
fn shortest_float_text_round_trips_boundary_and_random_bit_patterns() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let mut cases = Vec::new();
    let mut random = 0x21b4_835d_6f70_937au64;
    for kind in [4, 5] {
        for _ in 0..768 {
            random = random
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bits = if kind == 4 {
                u64::from(random as u32)
            } else {
                random
            };
            cases.push(Case::new(kind, bits, 0, ""));
        }
        for exponent in (1..if kind == 4 { 255 } else { 2047 }).step_by(17) {
            let center = (exponent as u64) << if kind == 4 { 23 } else { 52 };
            for bits in [center - 1, center, center + 1] {
                cases.push(Case::new(kind, bits, 0, ""));
            }
        }
        for bits in [0, 1, 2, 3, (1 << if kind == 4 { 23 } else { 52 }) - 1] {
            cases.push(Case::new(kind, bits, 0, ""));
        }
    }
    for (case, text) in cases.iter().zip(fixture.run(&cases)) {
        if case.kind == 4 {
            let expected = f32::from_bits(case.low as u32);
            let value: f32 = text.parse().unwrap();
            assert!(
                expected.is_nan() && value.is_nan() || value.to_bits() == expected.to_bits(),
                "{expected:?} -> {text}"
            );
        } else {
            let expected = f64::from_bits(case.low);
            let value: f64 = text.parse().unwrap();
            assert!(
                expected.is_nan() && value.is_nan() || value.to_bits() == expected.to_bits(),
                "{expected:?} -> {text}"
            );
        }
    }
}

#[test]
fn fixed_and_scientific_rounding_match_the_host_reference() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for value in [
        0.0,
        -0.0,
        0.1,
        0.15,
        0.25,
        2.5,
        3.5,
        9.9999,
        1.9999999999999998,
        f64::MAX,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
    ] {
        for precision in [0, 1, 2, 6, 17, 100, 1024] {
            cases.push(Case::float(value, &format!(".{precision}f")));
            expected.push(format!("{value:.precision$}"));
            cases.push(Case::float(value, &format!(".{precision}e")));
            let host = format!("{value:.precision$e}");
            let (digits, exponent) = host.split_once('e').unwrap();
            let exponent: i32 = exponent.parse().unwrap();
            expected.push(format!("{digits}e{exponent:+03}"));
        }
    }
    assert_eq!(fixture.run(&cases), expected);
}

#[test]
fn single_precision_rounding_uses_the_original_binary32_value() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for value in [
        0.15f32,
        0.25,
        2.5,
        3.5,
        f32::MAX,
        f32::MIN_POSITIVE,
        f32::from_bits(1),
    ] {
        for precision in [0, 1, 2, 9, 100, 1024] {
            cases.push(Case::new(
                4,
                u64::from(value.to_bits()),
                0,
                &format!(".{precision}f"),
            ));
            expected.push(format!("{value:.precision$}"));
            cases.push(Case::new(
                4,
                u64::from(value.to_bits()),
                0,
                &format!(".{precision}e"),
            ));
            let raw = format!("{value:.precision$e}");
            let (digits, exponent) = raw.split_once('e').unwrap();
            let exponent: i32 = exponent.parse().unwrap();
            expected.push(format!("{digits}e{exponent:+03}"));
        }
    }
    assert_eq!(fixture.run(&cases), expected);
}

#[test]
fn invalid_options_and_short_scratch_fail_without_overrunning() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    let base = Case::float(1.0, "");
    let mut cases = Vec::new();
    for capacity in [0, 1, 1535] {
        let mut case = base.clone();
        case.capacity = capacity;
        cases.push(case);
    }
    for fill in [0, 0xd800, 0x110000, u32::from('"')] {
        let mut case = base.clone();
        case.fill = fill;
        cases.push(case);
    }
    for options in [1 << 63, 3 << 2, 31 << 8] {
        let mut case = base.clone();
        case.options = options;
        cases.push(case);
    }
    let mut wide = base.clone();
    wide.width = 4097;
    cases.push(wide);
    let mut precise = base;
    precise.precision = 1026;
    cases.push(precise);
    assert!(fixture.run(&cases).iter().all(|line| line == "ERR"));
}

const DRIVER: &str = r#"
#include "cavo.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
static void repeat(const unsigned char *data, uint64_t size, uint64_t count) {
    for (uint64_t i = 0; i < count; ++i) fwrite(data, 1, (size_t)size, stdout);
}
static void emit(const cavo_format_plan *p, const unsigned char *scratch) {
    const unsigned char *core = scratch + CAVO_FORMAT_PAD;
    repeat(scratch, p->fill_length, p->before);
    fwrite(core, 1, (size_t)p->prefix, stdout);
    repeat((const unsigned char *)"0", 1, p->zeroes);
    fwrite(core + p->prefix, 1, (size_t)(p->length - p->prefix), stdout);
    repeat(scratch, p->fill_length, p->after);
    putchar('\n');
}
int main(void) {
    cavo_format_value value = {0};
    cavo_format_spec spec = {0};
    uint64_t capacity;
    while (scanf("%" SCNu32 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu32 " %" SCNu64 " %" SCNu64 " %" SCNu64,
        &value.kind, &value.low, &value.high, &spec.options, &spec.fill, &spec.width, &spec.precision, &capacity) == 8) {
        unsigned char guarded[CAVO_FORMAT_SCRATCH + 16];
        memset(guarded, 0xa5, sizeof guarded);
        struct { uint64_t before; cavo_format_plan plan; uint64_t after; } output = {123, {0}, 456};
        int status = cavo_rt_format_prepare(&value, &spec, guarded + 8, capacity, &output.plan);
        for (size_t i = 0; i < 8; ++i)
            if (guarded[i] != 0xa5 || guarded[sizeof guarded - i - 1] != 0xa5) return 81;
        if (output.before != 123 || output.after != 456) return 82;
        if (capacity < CAVO_FORMAT_SCRATCH)
            for (size_t i = 8; i < sizeof guarded - 8; ++i) if (guarded[i] != 0xa5) return 83;
        if (status != 0) puts("ERR");
        else emit(&output.plan, guarded + 8);
    }
    return ferror(stdin) || ferror(stdout) ? 84 : 0;
}
"#;
