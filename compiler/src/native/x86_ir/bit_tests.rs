use super::{split_operand, write_result};
use std::fmt::Write as _;

struct Shift<'a> {
    result: &'a str,
    value: &'a str,
    index: &'a str,
    bits: u8,
}

impl<'a> Shift<'a> {
    fn parse(line: &'a str, opcode: &str) -> Option<Self> {
        let (result, instruction) = line.trim().split_once(" = ")?;
        let operands = instruction.strip_prefix(opcode)?.strip_prefix(' ')?;
        let (bits, operands) = operands.split_whitespace().find_map(|word| {
            let bits = word.strip_prefix('i')?.parse::<u8>().ok()?;
            if !matches!(bits, 8 | 16 | 32 | 64) {
                return None;
            }
            Some((bits, operands.split_once(word)?.1.trim_start()))
        })?;
        let (value, index) = split_operand(operands)?;
        let (index, _) = split_operand(index).unwrap_or((index, ""));
        index.starts_with('%').then_some(Self {
            result,
            value,
            index,
            bits,
        })
    }
}

pub(super) struct Test<'a> {
    shift: Shift<'a>,
    result: &'a str,
    data: &'a str,
    form: Form,
    metadata: &'a str,
}

enum Form {
    Integer,
    EqualsZero,
    DiffersFromZero,
}

impl<'a> Test<'a> {
    pub(super) fn parse(previous: [&'a str; 2], line: &'a str) -> Option<Self> {
        let (result, instruction) = line.trim().split_once(" = ")?;
        if let Some(ands) = instruction.strip_prefix("and ") {
            let shift = Shift::parse(previous[1], "lshr")?;
            let (value, rest) = split_operand(ands.strip_prefix(&format!("i{} ", shift.bits))?)?;
            let (one, metadata) = split_operand(rest).unwrap_or((rest, ""));
            return (value == shift.result && one == "1").then_some(Self {
                data: shift.value,
                shift,
                result,
                metadata,
                form: Form::Integer,
            });
        }
        let (predicate, operands) = instruction.strip_prefix("icmp ")?.split_once(' ')?;
        let form = match predicate {
            "eq" => Form::EqualsZero,
            "ne" => Form::DiffersFromZero,
            _ => return None,
        };
        let shift = Shift::parse(previous[0], "shl")?;
        if shift.value != "1" {
            return None;
        }
        let integer = format!("i{} ", shift.bits);
        let (masked, and) = previous[1].trim().split_once(" = and ")?;
        let (left, rest) = split_operand(and.strip_prefix(&integer)?)?;
        let (right, _) = split_operand(rest).unwrap_or((rest, ""));
        let data = if left == shift.result {
            right
        } else if right == shift.result {
            left
        } else {
            return None;
        };
        let (value, rest) = split_operand(operands.strip_prefix(&integer)?)?;
        let (zero, metadata) = split_operand(rest).unwrap_or((rest, ""));
        (value == masked && zero == "0").then_some(Self {
            shift,
            result,
            data,
            form,
            metadata,
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str) {
        let bits = self.shift.bits;
        let end = bits - 1;
        let index = self.shift.index;
        let data = self.data;
        // Move the selected bit to the sign position to avoid an unqualified BT.
        // An out-of-range original index still produces an out-of-range shift.
        let _ = writeln!(output, "  {base}.count = sub i{bits} {end}, {index}");
        let _ = writeln!(output, "  {base}.sign = shl i{bits} {data}, {base}.count");
        let predicate = match self.form {
            Form::EqualsZero => "sge",
            Form::Integer | Form::DiffersFromZero => "slt",
        };
        let comparison = format!("icmp {predicate} i{bits} {base}.sign, 0");
        let instruction = if matches!(self.form, Form::Integer) {
            let _ = writeln!(output, "  {base}.set = {comparison}");
            format!("zext i1 {base}.set to i{bits}")
        } else {
            comparison
        };
        write_result(output, self.result, &instruction, self.metadata);
    }
}
