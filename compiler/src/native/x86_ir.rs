mod bit_tests;
mod comparisons;
mod count_zeros;
mod floating;
mod lane_flags;
mod shuffles;

use std::{collections::BTreeSet, fmt::Write as _};

pub(super) fn legalize(ir: &str) -> Option<String> {
    if !needs_legalization(ir) {
        return None;
    }
    let mut prefix = "cavo.x86".to_owned();
    while ir.contains(&format!("%{prefix}.")) {
        prefix.push('_');
    }
    let mut output = String::with_capacity(ir.len());
    let mut changed = false;
    let mut fp_intrinsics = BTreeSet::new();
    let mut popcounts = BTreeSet::new();
    let mut bit_definitions = bit_tests::Definitions::default();
    let mut lines = ir.split_inclusive('\n').enumerate();
    while let Some((index, line)) = lines.next() {
        if line.starts_with("define ") {
            bit_definitions =
                bit_tests::Definitions::in_function(lines.clone().map(|(_, line)| line));
        }
        if let Some(mask) = Mask::parse(line) {
            mask.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(reduction) = Reduction::parse(line) {
            reduction.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(flag) = lane_flags::Extract::parse(line) {
            flag.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(operation) = LaneOperation::parse(line) {
            operation.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(shuffle) = shuffles::ByteShuffle::parse(line) {
            shuffle.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(test) = bit_definitions.test(line) {
            test.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(count) = count_zeros::Count::parse(line) {
            count.write(&mut output, &format!("%{prefix}.{index}"), &mut popcounts);
            changed = true;
        } else if let Some(comparison) = comparisons::IntegerPair::parse(line) {
            comparison.write(&mut output, &format!("%{prefix}.{index}"));
            changed = true;
        } else if let Some(comparison) = floating::Comparison::parse(line) {
            comparison.write(
                &mut output,
                &format!("%{prefix}.{index}"),
                &mut fp_intrinsics,
            );
            changed = true;
        } else {
            output.push_str(line);
        }
    }
    for intrinsic in fp_intrinsics {
        intrinsic.declare(&mut output, ir);
    }
    for bits in popcounts {
        count_zeros::declare(&mut output, ir, bits);
    }
    changed.then_some(output)
}

fn needs_legalization(ir: &str) -> bool {
    ir.contains(" = shl ")
        || ir.contains(" = ashr ")
        || ir.contains(" = lshr ")
        || ir.contains(" = fcmp ")
        || ir.contains("<2 x i32> ")
        || ir.contains(shuffles::BYTE_SHUFFLE)
        || ir.contains("@llvm.ctlz.")
        || ir.contains("@llvm.cttz.")
        || ir.contains("@llvm.vector.reduce.")
        || ir.contains(" x i1> ")
            && (ir.contains(" = extractelement <") || ir.contains(" = bitcast <"))
}

struct Mask<'a> {
    result: &'a str,
    lanes: usize,
    flags: &'a str,
    metadata: &'a str,
}

impl<'a> Mask<'a> {
    fn parse(line: &'a str) -> Option<Self> {
        let (result, operands) = line.trim().split_once(" = bitcast <")?;
        if !result.starts_with('%') {
            return None;
        }
        let (width, operands) = operands.split_once(" x i1> ")?;
        let (flags, result_type) = operands.rsplit_once(" to i")?;
        let (bits, metadata) = result_type.split_once(',').unwrap_or((result_type, ""));
        let lanes = width.parse().ok()?;
        if lanes == 0 || bits.parse::<usize>().ok()? != lanes {
            return None;
        }
        Some(Self {
            result,
            lanes,
            flags,
            metadata,
        })
    }

    fn write(&self, output: &mut String, base: &str) {
        let mut accumulated = "0".to_owned();
        for start in (0..self.lanes).step_by(8) {
            let count = (self.lanes - start).min(8);
            let name = format!("{base}.{start}");
            if count == self.lanes {
                self.write_chunk(output, &name, self.flags, count);
                write_result(
                    output,
                    self.result,
                    &format!("trunc i{} {name}.high to i{count}", count * 8),
                    self.metadata,
                );
                return;
            }
            let lanes = self.lanes;
            let indices = (start..start + count)
                .map(|index| format!("i32 {index}"))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(output, "  {name}.flags = shufflevector <{lanes} x i1> {}, <{lanes} x i1> poison, <{count} x i32> <{indices}>", self.flags).unwrap();
            self.write_chunk(output, &name, &format!("{name}.flags"), count);
            writeln!(
                output,
                "  {name}.bits = trunc i{} {name}.high to i{count}",
                count * 8
            )
            .unwrap();
            writeln!(
                output,
                "  {name}.wide = zext i{count} {name}.bits to i{lanes}"
            )
            .unwrap();
            writeln!(
                output,
                "  {name}.placed = shl i{lanes} {name}.wide, {start}"
            )
            .unwrap();
            let merge = format!("or i{lanes} {accumulated}, {name}.placed");
            if start + count == lanes {
                write_result(output, self.result, &merge, self.metadata);
            } else {
                accumulated = format!("{name}.combined");
                writeln!(output, "  {accumulated} = {merge}").unwrap();
            }
        }
    }

    fn write_chunk(&self, output: &mut String, name: &str, flags: &str, count: usize) {
        let width = count * 8;
        let multiplier = packing_multiplier(count);
        // Widen each flag to a byte before gathering its low bit into the
        // high end of the little-endian word. This keeps SSE2 comparisons and
        // avoids x86 movmsk opcodes outside LLAM's managed profile.
        writeln!(
            output,
            "  {name}.bytes = zext <{count} x i1> {flags} to <{count} x i8>"
        )
        .unwrap();
        writeln!(
            output,
            "  {name}.word = bitcast <{count} x i8> {name}.bytes to i{width}"
        )
        .unwrap();
        writeln!(
            output,
            "  {name}.product = mul i{width} {name}.word, {multiplier}"
        )
        .unwrap();
        writeln!(
            output,
            "  {name}.high = lshr i{width} {name}.product, {}",
            count * 7
        )
        .unwrap();
    }
}

fn packing_multiplier(lanes: usize) -> u64 {
    (1..=lanes).map(|position| 1_u64 << (position * 7)).sum()
}

struct Reduction<'a> {
    result: &'a str,
    lanes: usize,
    flags: &'a str,
    all: bool,
    metadata: &'a str,
}

impl<'a> Reduction<'a> {
    fn parse(line: &'a str) -> Option<Self> {
        let (result, call) = line.trim().split_once(" = ")?;
        let call = call
            .strip_prefix("notail ")
            .or_else(|| call.strip_prefix("tail "))
            .unwrap_or(call);
        let (operation, operands) = call
            .strip_prefix("call i1 @llvm.vector.reduce.")?
            .split_once(".v")?;
        let all = match operation {
            "and" => true,
            "or" => false,
            _ => return None,
        };
        let (width, operands) = operands.split_once("i1(<")?;
        let (shape, operands) = operands.split_once(" x i1> ")?;
        let lanes = width.parse().ok()?;
        if lanes == 0 || width != shape {
            return None;
        }
        let (flags, suffix) = operands.rsplit_once(')')?;
        let (_, metadata) = suffix.split_once(',').unwrap_or((suffix, ""));
        Some(Self {
            result,
            lanes,
            flags,
            all,
            metadata,
        })
    }

    fn write(&self, output: &mut String, base: &str) {
        let result = format!("{base}.packed");
        Mask {
            result: &result,
            lanes: self.lanes,
            flags: self.flags,
            metadata: "",
        }
        .write(output, base);
        let (predicate, expected) = if self.all { ("eq", -1) } else { ("ne", 0) };
        write_result(
            output,
            self.result,
            &format!("icmp {predicate} i{} {result}, {expected}", self.lanes),
            self.metadata,
        );
    }
}

struct LaneOperation<'a> {
    result: &'a str,
    operation: &'a str,
    vector: &'a str,
    lanes: usize,
    scalar: &'a str,
    left: &'a str,
    right: &'a str,
    metadata: &'a str,
}

impl<'a> LaneOperation<'a> {
    fn parse(line: &'a str) -> Option<Self> {
        let (result, operation) = line.trim().split_once(" = ")?;
        let (opcode, _) = operation.split_once(' ')?;
        if !matches!(opcode, "shl" | "ashr" | "lshr") || !result.starts_with('%') {
            return None;
        }
        let (operation, operands) = operation.split_once('<')?;
        if !operation
            .chars()
            .all(|c| c.is_ascii_lowercase() || c == ' ')
        {
            return None;
        }
        let (vector, operands) = operands.split_once("> ")?;
        let (lanes, scalar) = vector.split_once(" x ")?;
        let (left, operands) = split_operand(operands)?;
        let (right, metadata) = split_operand(operands).unwrap_or((operands, ""));
        // The baseline can handle constant counts with integer instructions.
        if !right.starts_with('%') {
            return None;
        }
        Some(Self {
            result,
            operation,
            vector,
            lanes: lanes.parse().ok()?,
            scalar,
            left,
            right,
            metadata,
        })
    }

    fn write(&self, output: &mut String, base: &str) {
        let vector = self.vector;
        let scalar = self.scalar;
        let mut assembled = "poison".to_owned();
        // The default pipeline can combine scalar lane operations. Expand
        // here, where SSE2's packed shifts need instructions outside the
        // managed profile.
        for lane in 0..self.lanes {
            let name = format!("{base}.{lane}");
            writeln!(
                output,
                "  {name}.left = extractelement <{vector}> {}, i32 {lane}",
                self.left
            )
            .unwrap();
            writeln!(
                output,
                "  {name}.right = extractelement <{vector}> {}, i32 {lane}",
                self.right
            )
            .unwrap();
            writeln!(
                output,
                "  {name}.lane = {}{scalar} {name}.left, {name}.right",
                self.operation
            )
            .unwrap();
            let merge =
                format!("insertelement <{vector}> {assembled}, {scalar} {name}.lane, i32 {lane}");
            if lane + 1 == self.lanes {
                write_result(output, self.result, &merge, self.metadata);
            } else {
                assembled = format!("{name}.vector");
                writeln!(output, "  {assembled} = {merge}").unwrap();
            }
        }
    }
}

fn split_operand(operands: &str) -> Option<(&str, &str)> {
    let mut quoted = false;
    let mut depth = 0;
    for (i, byte) in operands.bytes().enumerate() {
        match byte {
            b'"' => quoted = !quoted,
            _ if quoted => {}
            b'<' | b'(' | b'[' | b'{' => depth += 1,
            b'>' | b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => return Some((&operands[..i], operands[i + 1..].trim())),
            _ => {}
        }
    }
    None
}

fn write_result(output: &mut String, result: &str, instruction: &str, metadata: &str) {
    write!(output, "  {result} = {instruction}").unwrap();
    if !metadata.is_empty() {
        write!(output, ",{metadata}").unwrap();
    }
    output.push('\n');
}

#[cfg(test)]
mod tests {
    use super::{legalize, packing_multiplier};

    #[test]
    fn bit_test_follows_shift_through_truncation() {
        let ir = "\
define i8 @contains(i64 %word, i64 %index) {
  %shifted = lshr i64 %word, %index
  %byte = trunc i64 %shifted to i8
  br label %test

test:
  %bit = and i8 %byte, 1
  ret i8 %bit
}
define i8 @mask(i8 %byte) {
  %bit = and i8 %byte, 1
  ret i8 %bit
}
";
        let legalized = legalize(ir).unwrap();
        let (contains, mask) = legalized.split_once("define i8 @mask").unwrap();
        assert!(contains.contains(" = sub i64 63, %index"));
        assert!(contains.contains(" = shl i64 %word, %cavo.x86."));
        assert!(contains.contains("%bit = zext i1 %cavo.x86."));
        assert!(contains.contains(".set to i8"));
        assert!(mask.contains("%bit = and i8 %byte, 1"));
    }

    #[test]
    fn packed_flags_preserve_each_lane_bit() {
        for lanes in 1..=8 {
            for expected in 0..(1_u64 << lanes) {
                let bytes = (0..lanes)
                    .map(|lane| ((expected >> lane) & 1) << (lane * 8))
                    .sum::<u64>();
                let packed = (bytes.wrapping_mul(packing_multiplier(lanes)) >> (lanes * 7))
                    & ((1 << lanes) - 1);
                assert_eq!(packed, expected);
            }
        }
    }
}
