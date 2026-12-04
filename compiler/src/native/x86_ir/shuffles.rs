use super::{split_operand, write_result};
use std::fmt::Write as _;

pub(super) const BYTE_SHUFFLE: &str = " = shufflevector <16 x i8> ";

pub(super) struct ByteShuffle<'a> {
    result: &'a str,
    left: &'a str,
    right: &'a str,
    order: Order,
    metadata: &'a str,
}

#[derive(Clone, Copy)]
enum Order {
    Prefix(usize),
    Reverse,
}

impl<'a> ByteShuffle<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, operands) = line.trim().split_once(BYTE_SHUFFLE)?;
        if !result.starts_with('%') {
            return None;
        }
        let (left, operands) = split_operand(operands)?;
        let (right, mask) = split_operand(operands.strip_prefix("<16 x i8> ")?)?;
        let (mask, suffix) = mask.strip_prefix("<16 x i32> <")?.split_once('>')?;
        let order = if mask.split(", ").map(lane_index).eq((0..16).rev().map(Some)) {
            Order::Reverse
        } else {
            Order::Prefix(prefix_bytes(mask)?)
        };
        Some(Self {
            result,
            left,
            right,
            order,
            metadata: suffix.strip_prefix(',').unwrap_or_default(),
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str) {
        match self.order {
            Order::Prefix(left_bytes) => self.write_prefix(output, base, left_bytes),
            Order::Reverse => self.write_reverse(output, base),
        }
    }

    fn write_prefix(&self, output: &mut String, base: &str, left_bytes: usize) {
        let shift = left_bytes * 8;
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

    fn write_reverse(&self, output: &mut String, base: &str) {
        // Reverse bytes within each dword before reversing the dword order.
        // The shifts and PSHUFD keep the reverse-copy loop in baseline SSE2.
        let _ = writeln!(
            output,
            "  {base}.fixed = freeze <16 x i8> {left}
  {base}.dword = bitcast <16 x i8> {base}.fixed to <4 x i32>
  {base}.even = and <4 x i32> {base}.dword, splat (i32 16711935)
  {base}.odd = lshr <4 x i32> {base}.dword, splat (i32 8)
  {base}.odd.masked = and <4 x i32> {base}.odd, splat (i32 16711935)
  {base}.even.shifted = shl <4 x i32> {base}.even, splat (i32 8)
  {base}.pairs = or <4 x i32> {base}.odd.masked, {base}.even.shifted
  {base}.left = shl <4 x i32> {base}.pairs, splat (i32 16)
  {base}.right = lshr <4 x i32> {base}.pairs, splat (i32 16)
  {base}.swapped = or <4 x i32> {base}.left, {base}.right
  {base}.ordered = shufflevector <4 x i32> {base}.swapped, <4 x i32> poison, <4 x i32> <i32 3, i32 2, i32 1, i32 0>",
            left = self.left,
        );
        write_result(
            output,
            self.result,
            &format!("bitcast <4 x i32> {base}.ordered to <16 x i8>"),
            self.metadata,
        );
    }
}

fn prefix_bytes(mask: &str) -> Option<usize> {
    // Match a prefix from each input followed by eight unused lanes.
    let mut lanes = mask.split(", ").peekable();
    let left = (0..8)
        .take_while(|index| {
            lanes
                .next_if(|lane| lane_index(lane) == Some(*index))
                .is_some()
        })
        .count();
    ((1..8).contains(&left)
        && (16..24 - left).all(|index| lanes.next().and_then(lane_index) == Some(index))
        && lanes.eq(std::iter::repeat_n("i32 poison", 8)))
    .then_some(left)
}

fn lane_index(lane: &str) -> Option<usize> {
    lane.strip_prefix("i32 ")?.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::{ByteShuffle, Order};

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
            let shuffle = ByteShuffle::parse(&line).unwrap();
            assert!(matches!(shuffle.order, Order::Prefix(bytes) if bytes == left));
            let mut ir = String::new();
            shuffle.write(&mut ir, "%lowered");
            assert!(ir.contains("freeze <16 x i8> %l") && ir.contains("freeze <16 x i8> %r"));
            assert!(ir.contains(&format!("splat (i64 {})", left * 8)));
            assert!(ir.contains(&format!("splat (i64 {})", (1_u64 << (left * 8)) - 1)));
            assert!(ir.ends_with(", !dbg !1\n"));
            assert!(ByteShuffle::parse(&line.replacen("i32 16", "i32 17", 1)).is_none());
            assert!(ByteShuffle::parse(&line.replacen("i32 poison", "i32 0", 1)).is_none());
        }
    }
}
