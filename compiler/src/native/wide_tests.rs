use super::*;
use std::io::{BufWriter, Write};
use std::process::{Command, Stdio};

struct Case {
    operation: u32,
    signed: bool,
    a: u128,
    b: u128,
}

impl Case {
    fn expected(&self) -> (u128, bool) {
        if self.signed {
            let (a, b) = (self.a as i128, self.b as i128);
            let (value, bad) = match self.operation {
                0 => a.overflowing_add(b),
                1 => a.overflowing_sub(b),
                2 => a.overflowing_mul(b),
                3 => a.checked_div(b).map_or((0, true), |x| (x, false)),
                4 => a.checked_rem(b).map_or((0, true), |x| (x, false)),
                _ => unreachable!(),
            };
            return (value as u128, bad);
        }
        match self.operation {
            0 => self.a.overflowing_add(self.b),
            1 => self.a.overflowing_sub(self.b),
            2 => self.a.overflowing_mul(self.b),
            3 => self.a.checked_div(self.b).map_or((0, true), |x| (x, false)),
            4 => self.a.checked_rem(self.b).map_or((0, true), |x| (x, false)),
            _ => unreachable!(),
        }
    }

    fn write(&self, output: &mut impl Write) -> std::io::Result<()> {
        let (value, bad) = self.expected();
        let order = if self.signed {
            (self.a as i128).cmp(&(self.b as i128))
        } else {
            self.a.cmp(&self.b)
        } as i32;
        writeln!(
            output,
            "{} {} {} {} {} {} {} {} {} {order}",
            self.operation,
            u8::from(self.signed),
            self.a as u64,
            (self.a >> 64) as u64,
            self.b as u64,
            (self.b >> 64) as u64,
            value as u64,
            (value >> 64) as u64,
            u8::from(bad)
        )
    }
}

fn write_cases(output: impl Write) -> std::io::Result<()> {
    let mut output = BufWriter::new(output);
    let edges = [0, 1, 1 << 32, 1 << 64, 1 << 127, u128::MAX];
    for a in edges {
        for b in edges {
            write_pair(&mut output, a, b)?;
        }
    }
    let mut random = 0x37de_a294_0861_c5b9u64;
    for _ in 0..8192 {
        let mut next = || {
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            u128::from(random)
        };
        let a = (next() << 64) | next();
        let b = (next() << 64) | next();
        write_pair(&mut output, a, b)?;
    }
    output.flush()
}

fn write_pair(output: &mut impl Write, a: u128, b: u128) -> std::io::Result<()> {
    for signed in [false, true] {
        for operation in 0..5 {
            Case {
                operation,
                signed,
                a,
                b,
            }
            .write(output)?;
        }
    }
    Ok(())
}

fn fixture() -> Option<(scratch::Scratch, PathBuf)> {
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
    scratch
        .write("cavo.h", include_str!("../../runtime/cavo.h"))
        .unwrap();
    let source = scratch
        .write("wide.c", include_str!("../../runtime/wide.c"))
        .unwrap();
    let driver = scratch.write("driver.c", DRIVER).unwrap();
    let executable = scratch.file(if cfg!(windows) { "wide.exe" } else { "wide" });
    let mut args: Vec<std::ffi::OsString> = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
        .into_iter()
        .map(Into::into)
        .collect();
    args.extend(compiler.tools.system_flags.iter().cloned());
    if !cfg!(windows) {
        args.push("-fsanitize=address,undefined".into());
    }
    args.extend([
        source.into_os_string(),
        driver.into_os_string(),
        "-o".into(),
        executable.clone().into_os_string(),
    ]);
    compiler.tools.invoke("clang", args, false).unwrap();
    Some((scratch, executable))
}

#[test]
fn bounded_wide_arithmetic_matches_rust_oracle_with_sanitizers() {
    let Some((_scratch, executable)) = fixture() else {
        return;
    };
    let mut child = Command::new(executable)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let input = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || write_cases(input));
    let output = child.wait_with_output().unwrap();
    let written = writer.join().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    written.unwrap();
    assert!(output.stderr.is_empty() && output.stdout.is_empty());
}

const DRIVER: &str = r#"
#include "cavo.h"
#include <inttypes.h>
#include <stdio.h>
int main(void) {
    uint32_t operation, signed_value, expected_bad;
    uint64_t al, ah, bl, bh, expected_low, expected_high;
    int expected_order;
    size_t index = 0;
    while (scanf("%" SCNu32 " %" SCNu32 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu32 " %d",
                 &operation, &signed_value, &al, &ah, &bl, &bh,
                 &expected_low, &expected_high, &expected_bad, &expected_order) == 10) {
        uint64_t low = 0, high = 0;
        int32_t bad = cavo_rt_wide_binary(operation, signed_value, al, ah, bl, bh, &low, &high);
        int32_t order = cavo_rt_wide_compare(signed_value, al, ah, bl, bh);
        if (bad != (int32_t)expected_bad || low != expected_low || high != expected_high || order != expected_order) {
            fprintf(stderr, "wide case %zu op %u signed %u: got %d/%" PRIu64 "/%" PRIu64 "/%d expected %u/%" PRIu64 "/%" PRIu64 "/%d\n",
                    index, operation, signed_value, bad, low, high, order, expected_bad, expected_low, expected_high, expected_order);
            return 1;
        }
        ++index;
    }
    return index == 82280 ? 0 : 2;
}
"#;
