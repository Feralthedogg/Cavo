use super::{Mask, split_operand, write_result};
use std::fmt::Write as _;

pub(super) struct Extract<'a> {
    result: &'a str,
    flags: &'a str,
    lanes: usize,
    index: &'a str,
    index_bits: usize,
    metadata: &'a str,
}

impl<'a> Extract<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, vector) = line.trim().split_once(" = extractelement <")?;
        let (lanes, operands) = vector.split_once(" x i1> ")?;
        let lanes = lanes.parse().ok()?;
        let (flags, index) = split_operand(operands)?;
        let (ty, index) = index.split_once(' ')?;
        let index_bits = ty.strip_prefix('i')?.parse().ok()?;
        let (index, metadata) = split_operand(index).unwrap_or((index, ""));
        if !(1..=64).contains(&lanes) || !(1..=64).contains(&index_bits) || !index.starts_with('%')
        {
            return None;
        }
        Some(Self {
            result,
            flags,
            lanes,
            index,
            index_bits,
            metadata,
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str) {
        let lanes = self.lanes;
        let index_bits = self.index_bits;
        let word_bits = lanes
            .next_power_of_two()
            .max(index_bits.next_power_of_two())
            .max(8);
        let flags = format!("{base}.frozen");
        let packed = format!("{base}.packed");
        // Freeze each lane before packing so poison in an unselected lane
        // cannot affect extraction of a defined lane.
        let _ = writeln!(output, "  {flags} = freeze <{lanes} x i1> {}", self.flags);
        Mask {
            result: &packed,
            lanes,
            flags: &flags,
            metadata: "",
        }
        .write(output, base);
        self.write_bit_test(output, base, &packed, word_bits);
    }

    fn write_bit_test(&self, output: &mut String, base: &str, packed: &str, bits: usize) {
        let lanes = self.lanes;
        let index = widen(
            output,
            format!("{base}.index"),
            self.index,
            self.index_bits,
            bits,
        );
        let mask = widen(output, format!("{base}.mask"), packed, lanes, bits);
        let last = bits - 1;
        let _ = writeln!(output, "  {base}.count = sub i{bits} {last}, {index}");
        let _ = writeln!(output, "  {base}.sign = shl i{bits} {mask}, {base}.count");
        let _ = writeln!(output, "  {base}.lane = icmp slt i{bits} {base}.sign, 0");
        let _ = writeln!(
            output,
            "  {base}.in_range = icmp ult i{bits} {index}, {lanes}"
        );
        write_result(
            output,
            self.result,
            &format!("select i1 {base}.in_range, i1 {base}.lane, i1 poison"),
            self.metadata,
        );
    }
}

fn widen(output: &mut String, register: String, value: &str, from: usize, to: usize) -> String {
    if from == to {
        return value.to_owned();
    }
    let _ = writeln!(output, "  {register} = zext i{from} {value} to i{to}");
    register
}
