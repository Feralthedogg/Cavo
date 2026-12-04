//! Byte swaps and volatile scalar memory patterns retained for LLAM admission.
//! Unknown intrinsics remain subject to the pinned runtime's qualification gate.
use super::*;
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Intrinsic {
    ByteSwap(u16),
    MemsetPattern { bits: u16, count_bits: u16 },
}

impl Intrinsic {
    fn parse(name: &str) -> Option<Self> {
        if let Some(bits) = name.strip_prefix("llvm.bswap.i").and_then(bit_width) {
            return Some(Self::ByteSwap(bits));
        }
        if let Some(suffix) = name.strip_prefix("llvm.experimental.memset.pattern.p0.i") {
            let (pattern, count) = suffix.split_once(".i")?;
            let bits = scalar_width(pattern)?;
            let count_bits = match count {
                "32" => 32,
                "64" => 64,
                _ => return None,
            };
            return Some(Self::MemsetPattern { bits, count_bits });
        }
        None
    }

    fn name(self) -> String {
        match self {
            Self::ByteSwap(bits) => format!("__cavo_legal_bswap_i{bits}"),
            Self::MemsetPattern { bits, count_bits } => {
                format!("__cavo_legal_memset_pattern_i{bits}_i{count_bits}")
            }
        }
    }

    fn definition(self) -> String {
        let name = self.name();
        match self {
            Self::ByteSwap(bits) => byte_swap(&name, bits),
            Self::MemsetPattern { bits, count_bits } => memset_pattern(&name, bits, count_bits),
        }
    }
}

fn memset_pattern(name: &str, bits: u16, count_bits: u16) -> String {
    let count = if count_bits == 32 {
        "  %fixed_length = freeze i32 %length\n  %count = zext i32 %fixed_length to i64\n"
    } else {
        "  %count = freeze i64 %length\n"
    };
    // Count measures pattern repetitions, not bytes. Unaligned typed stores
    // preserve target byte order; zero count never touches the destination.
    format!(
        r#"define internal void @{name}(ptr %destination, i{bits} %pattern, i{count_bits} %length, i1 %volatile) noinline optnone {{
entry:
{count}  %value = freeze i{bits} %pattern
  br label %test
test:
  %index = phi i64 [ 0, %entry ], [ %next, %advance ]
  %done = icmp eq i64 %index, %count
  br i1 %done, label %exit, label %write
write:
  %slot = getelementptr i{bits}, ptr %destination, i64 %index
  br i1 %volatile, label %ordered, label %ordinary
ordered:
  store volatile i{bits} %value, ptr %slot, align 1
  br label %advance
ordinary:
  store i{bits} %value, ptr %slot, align 1
  br label %advance
advance:
  %next = add i64 %index, 1
  br label %test
exit:
  ret void
}}
"#
    )
}

fn scalar_width(text: &str) -> Option<u16> {
    match text {
        "8" => Some(8),
        "16" => Some(16),
        "32" => Some(32),
        "64" => Some(64),
        _ => None,
    }
}

fn bit_width(text: &str) -> Option<u16> {
    if text == "128" {
        Some(128)
    } else {
        scalar_width(text)
    }
}

fn byte_swap(name: &str, bits: u16) -> String {
    use std::fmt::Write as _;
    let mut ir =
        format!("define internal i{bits} @{name}(i{bits} %value) alwaysinline {{\nentry:\n");
    let bytes = bits / 8;
    writeln!(ir, "  %input = freeze i{bits} %value").unwrap();
    let mut previous = "0".into();
    for byte in 0..bytes {
        let from = byte * 8;
        let to = (bytes - 1 - byte) * 8;
        writeln!(ir, "  %source{byte} = lshr i{bits} %input, {from}").unwrap();
        writeln!(ir, "  %octet{byte} = and i{bits} %source{byte}, 255").unwrap();
        writeln!(ir, "  %shift{byte} = shl i{bits} %octet{byte}, {to}").unwrap();
        writeln!(ir, "  %result{byte} = or i{bits} {previous}, %shift{byte}").unwrap();
        previous = format!("%result{byte}");
    }
    writeln!(ir, "  ret i{bits} {previous}\n}}").unwrap();
    ir
}

pub(super) fn legalize(path: &Path) -> Result<(), Error> {
    let text =
        std::fs::read_to_string(path).map_err(|e| failure("E-LLVM-INTRINSIC", e.to_string()))?;
    let needs_fallback =
        text.contains("llvm.bswap.") || text.contains("llvm.experimental.memset.pattern.");
    if !needs_fallback {
        return Ok(());
    }
    if let Some(output) = normalize(&text) {
        std::fs::write(path, output).map_err(|e| failure("E-LLVM-INTRINSIC", e.to_string()))?;
    }
    Ok(())
}

fn normalize(text: &str) -> Option<String> {
    let mut used = BTreeSet::new();
    let mut changed = false;
    let mut output = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        if let Some(declaration) = line.trim_start().strip_prefix("declare ") {
            if let Some((_, rest)) = declaration.split_once('@')
                && let Some((name, _)) = rest.split_once('(')
                && matches!(Intrinsic::parse(name.trim()), Some(Intrinsic::ByteSwap(_)))
            {
                changed = true;
                continue;
            }
            // LLAM lowers nonvolatile patterns and still needs their declarations.
            output.push_str(line);
        } else if let Some(rewritten) = rewrite_line(line, &mut used) {
            output.push_str(&rewritten);
            changed = true;
        } else {
            output.push_str(line);
        }
    }
    for intrinsic in used {
        output.push_str(&intrinsic.definition());
    }
    changed.then_some(output)
}

fn rewrite_line(line: &str, used: &mut BTreeSet<Intrinsic>) -> Option<String> {
    let bytes = line.as_bytes();
    let mut cursor = 0;
    let mut copied = 0;
    let mut output = String::new();
    while cursor < bytes.len() {
        match bytes[cursor] {
            b';' => break,
            b'"' => cursor = quoted_end(bytes, cursor),
            b'@' => {
                let start = cursor;
                cursor += 1;
                while cursor < bytes.len()
                    && (bytes[cursor].is_ascii_alphanumeric() || b"._$-".contains(&bytes[cursor]))
                {
                    cursor += 1;
                }
                if let Some(intrinsic) = Intrinsic::parse(&line[start + 1..cursor])
                    && !(matches!(intrinsic, Intrinsic::MemsetPattern { .. })
                        && nonvolatile_pattern_call(&line[cursor..]))
                {
                    output.push_str(&line[copied..start]);
                    output.push('@');
                    output.push_str(&intrinsic.name());
                    copied = cursor;
                    used.insert(intrinsic);
                }
            }
            _ => cursor += 1,
        }
    }
    (copied != 0).then(|| {
        output.push_str(&line[copied..]);
        output
    })
}

fn nonvolatile_pattern_call(arguments: &str) -> bool {
    if !arguments.starts_with('(') {
        return false;
    }
    let bytes = arguments.as_bytes();
    let mut cursor = 1;
    let mut depth = 1;
    while cursor < bytes.len() {
        match bytes[cursor] {
            b'"' => {
                cursor = quoted_end(bytes, cursor);
                continue;
            }
            b'(' => depth += 1,
            b')' if depth == 1 => {
                return arguments[..cursor]
                    .rsplit_once(',')
                    .is_some_and(|(_, flag)| flag.split_whitespace().next_back() == Some("false"));
            }
            b')' => depth -= 1,
            _ => {}
        }
        cursor += 1;
    }
    false
}

fn quoted_end(bytes: &[u8], start: usize) -> usize {
    let mut cursor = start + 1;
    while cursor < bytes.len() {
        match bytes[cursor] {
            b'\\' => cursor = (cursor + 2).min(bytes.len()),
            b'"' => return cursor + 1,
            _ => cursor += 1,
        }
    }
    cursor
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scalar_pattern_expansions_preserve_counts_values_and_empty_ranges() {
        let Some(bin) = std::env::var_os("CAVO_LLVM_BIN") else {
            assert!(std::env::var("CAVO_NATIVE_REQUIRED").ok().as_deref() != Some("1"));
            return;
        };
        let scratch = scratch::Scratch::new(
            &Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target"),
        )
        .unwrap();
        let mut input = String::from("define i32 @main() {\nentry:\n");
        let mut declarations = String::new();
        let mut count = 0;
        for bits in [8, 16, 32, 64] {
            for count_bits in [32, 64] {
                let symbol = format!("llvm.experimental.memset.pattern.p0.i{bits}.i{count_bits}");
                for volatile in [false, true] {
                    pattern_checks(&mut input, &mut count, &symbol, bits, count_bits, volatile);
                }
                declarations.push_str(&format!(
                    "declare void @{symbol}(ptr, i{bits}, i{count_bits}, i1 immarg)\n"
                ));
            }
        }
        input.push_str(&format!(
            "  %status = select i1 %all{}, i32 0, i32 1\n  ret i32 %status\n}}\n{declarations}",
            count - 1
        ));
        let output = normalize(&input).unwrap();
        let ordinary = output
            .lines()
            .filter(|line| line.contains("call void @llvm.experimental.memset.pattern"));
        assert_eq!(ordinary.clone().count(), 16);
        assert!(ordinary.clone().all(|line| line.ends_with("i1 false)")));
        assert!(output.contains("store volatile"));
        assert!(
            normalize(
                "declare void @llvm.experimental.memset.pattern.p0.i128.i64(ptr,i128,i64,i1)\n"
            )
            .is_none()
        );
        let path = scratch.write("pattern.ll", &output).unwrap();
        let result = std::process::Command::new(Path::new(&bin).join("lli"))
            .arg(path)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }

    fn pattern_checks(
        input: &mut String,
        count: &mut usize,
        symbol: &str,
        bits: u16,
        count_bits: u16,
        volatile: bool,
    ) {
        let n = *count;
        let value = 0x1234_5678_9abc_def0u128 & ((1u128 << bits) - 1);
        input.push_str(&format!(
            "  %buffer{n} = alloca [3 x i{bits}], align 1\n  call void @{symbol}(ptr %buffer{n}, i{bits} {value}, i{count_bits} 3, i1 {volatile})\n  call void @{symbol}(ptr null, i{bits} {value}, i{count_bits} 0, i1 {volatile})\n"
        ));
        for index in 0..3 {
            let n = *count;
            let previous = if n == 0 {
                "true".to_owned()
            } else {
                format!("%all{}", n - 1)
            };
            input.push_str(&format!("  %p{n} = getelementptr i{bits}, ptr %buffer{}, i64 {index}\n  %v{n} = load i{bits}, ptr %p{n}, align 1\n  %ok{n} = icmp eq i{bits} %v{n}, {value}\n  %all{n} = and i1 {previous}, %ok{n}\n", n - index));
            *count += 1;
        }
    }

    #[test]
    fn pattern_uses_the_outer_call_volatility() {
        let address = "ptr getelementptr (i8, ptr @buffer, i1 false)";
        assert!(nonvolatile_pattern_call(&format!(
            "({address}, i32 5, i64 2, i1 noundef false) #0, !dbg !9"
        )));
        assert!(!nonvolatile_pattern_call(&format!(
            "({address}, i32 5, i64 2, i1 true) #0, !dbg !9"
        )));
    }

    #[test]
    fn rewrites_only_complete_known_scalar_symbols_outside_strings_and_comments() {
        let text = "@message = private constant [1 x i8] c\"@llvm.bswap.i32\"\n; @llvm.bswap.i32\ndeclare i32 @llvm.bswap.i32(i32)\n%a = call i32 @llvm.bswap.i32(i32 %x)\n%b = call i32 @llvm.bswap.i32.extra(i32 %x)\n";
        let output = normalize(text).unwrap();
        assert!(output.contains("c\"@llvm.bswap.i32\"") && output.contains("; @llvm.bswap.i32"));
        assert!(output.contains("call i32 @__cavo_legal_bswap_i32(i32 %x)"));
        assert!(output.contains("@llvm.bswap.i32.extra"));
        assert_eq!(
            output
                .matches("define internal i32 @__cavo_legal_bswap_i32")
                .count(),
            1
        );
        assert!(normalize(&output).is_none());
        for symbol in [
            "declare double @llvm.fabs.f64(double)\n",
            "declare {i64,i1} @llvm.umul.with.overflow.i64(i64,i64)\n",
            "declare i64 @llvm.fshl.i64(i64,i64,i64)\n",
            "declare i32 @llvm.bswap.i032(i32)\n",
        ] {
            assert!(normalize(symbol).is_none(), "{symbol}");
        }
    }
}
