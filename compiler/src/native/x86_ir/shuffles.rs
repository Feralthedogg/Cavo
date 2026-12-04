use super::{split_operand, write_result};
use std::fmt::Write as _;

pub(super) const BYTE_SHUFFLE: &str = " = shufflevector <16 x i8> ";

pub(super) struct BytePrefix<'a> {
    result: &'a str,
    left: &'a str,
    right: &'a str,
    left_bytes: usize,
    metadata: &'a str,
}

impl<'a> BytePrefix<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, operands) = line.trim().split_once(BYTE_SHUFFLE)?;
        if !result.starts_with('%') {
            return None;
        }
        let (left, operands) = split_operand(operands)?;
        let (right, mask) = split_operand(operands.strip_prefix("<16 x i8> ")?)?;
        let (mask, suffix) = mask.strip_prefix("<16 x i32> <")?.split_once('>')?;
        // Match a prefix from each input followed by eight unused lanes.
        let mut lanes = mask.split(", ").peekable();
        let left_bytes = (0..8)
            .take_while(|index| {
                lanes
                    .next_if(|lane| lane_index(lane) == Some(*index))
                    .is_some()
            })
            .count();
        if !(1..8).contains(&left_bytes)
            || !(16..24 - left_bytes).all(|index| lanes.next().and_then(lane_index) == Some(index))
            || !lanes.eq(std::iter::repeat_n("i32 poison", 8))
        {
            return None;
        }
        Some(Self {
            result,
            left,
            right,
            left_bytes,
            metadata: suffix.strip_prefix(',').unwrap_or_default(),
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str) {
        let shift = self.left_bytes * 8;
        let mask = (1_u64 << shift) - 1;
        // The SSE2 selector can expand this partial shuffle to PSHUFLW and
        // PSHUFHW, outside the pinned managed profile. Pack the low qword
        // using shifts and masks. Freeze each source byte before regrouping
        // so an undefined byte cannot poison its defined neighbors.
        let _ = writeln!(
            output,
            "  {base}.left = freeze <16 x i8> {left}
  {base}.right = freeze <16 x i8> {right}
  {base}.low = bitcast <16 x i8> {base}.left to <2 x i64>
  {base}.high = bitcast <16 x i8> {base}.right to <2 x i64>
  {base}.masked = and <2 x i64> {base}.low, splat (i64 {mask})
  {base}.shifted = shl <2 x i64> {base}.high, splat (i64 {shift})
  {base}.packed = or <2 x i64> {base}.masked, {base}.shifted
  {base}.bytes = bitcast <2 x i64> {base}.packed to <16 x i8>",
            left = self.left,
            right = self.right,
        );
        write_result(
            output,
            self.result,
            &format!(
                "shufflevector <16 x i8> {base}.bytes, <16 x i8> poison, <16 x i32> \
                 <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, \
                 i32 poison, i32 poison, i32 poison, i32 poison, i32 poison, i32 poison, i32 poison, i32 poison>"
            ),
            self.metadata,
        );
    }
}

fn lane_index(lane: &str) -> Option<usize> {
    lane.strip_prefix("i32 ")?.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::BytePrefix;

    #[test]
    fn packs_byte_prefixes_without_changing_defined_lanes() {
        for left in 1..8 {
            let mask = (0..left)
                .chain(16..24 - left)
                .map(|index| format!("i32 {index}"))
                .chain(std::iter::repeat_n("i32 poison".into(), 8))
                .collect::<Vec<_>>()
                .join(", ");
            let line = format!(
                "%a = shufflevector <16 x i8> %l, <16 x i8> %r, <16 x i32> <{mask}>, !dbg !1"
            );
            let shuffle = BytePrefix::parse(&line).unwrap();
            assert_eq!(shuffle.left_bytes, left);
            let mut ir = String::new();
            shuffle.write(&mut ir, "%lowered");
            assert!(ir.contains("freeze <16 x i8> %l") && ir.contains("freeze <16 x i8> %r"));
            assert!(ir.contains(&format!("splat (i64 {})", left * 8)));
            assert!(ir.contains(&format!("splat (i64 {})", (1_u64 << (left * 8)) - 1)));
            assert!(ir.ends_with(", !dbg !1\n"));
            assert!(BytePrefix::parse(&line.replacen("i32 16", "i32 17", 1)).is_none());
            assert!(BytePrefix::parse(&line.replacen("i32 poison", "i32 0", 1)).is_none());
        }
    }
}
