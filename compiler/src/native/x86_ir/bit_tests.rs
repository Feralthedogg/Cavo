use super::{split_operand, write_result};
use std::{collections::HashMap, fmt::Write as _};

#[derive(Default)]
pub(super) struct Definitions<'a> {
    instructions: HashMap<&'a str, &'a str>,
}

impl<'a> Definitions<'a> {
    pub(super) fn in_function(lines: impl Iterator<Item = &'a str>) -> Self {
        let instructions = lines
            .map(str::trim)
            .take_while(|line| *line != "}")
            .filter_map(|line| line.split_once(" = "))
            .filter(|(_, rhs)| {
                matches!(
                    rhs.split_once(' ').map(|(opcode, _)| opcode),
                    Some("and" | "shl" | "lshr" | "trunc")
                )
            })
            .collect();
        Self { instructions }
    }

    pub(super) fn test(&self, line: &'a str) -> Option<Test<'a>> {
        let (result, instruction) = line.trim().split_once(" = ")?;
        if let Some(and) = instruction.strip_prefix("and ") {
            self.shifted_low_bit(result, Operands::parse(and)?)
        } else {
            let (predicate, comparison) = instruction.strip_prefix("icmp ")?.split_once(' ')?;
            let form = match predicate {
                "eq" => Form::EqualsZero,
                "ne" => Form::DiffersFromZero,
                _ => return None,
            };
            self.masked_bit(result, Operands::parse(comparison)?, form)
        }
    }

    fn instruction(&self, value: &str, opcode: &str) -> Option<&'a str> {
        self.instructions.get(value)?.strip_prefix(opcode)
    }

    fn shifted_low_bit(&self, result: &'a str, and: Operands<'a>) -> Option<Test<'a>> {
        let value = and.other("1")?;
        let (bits, value) = if let Some(truncation) = self.instruction(value, "trunc ") {
            let (source, target) = truncation.split_once(" to ")?;
            let target = split_operand(target).map_or(target, |(ty, _)| ty);
            let (bits, source) = integer(source)?;
            if bits <= and.bits || target.strip_prefix('i')?.parse::<u8>().ok()? != and.bits {
                return None;
            }
            (bits, source)
        } else {
            (and.bits, value)
        };
        let shift = Shift::parse(self.instruction(value, "lshr ")?)?;
        (bits == shift.bits).then_some(Test {
            bits,
            index: shift.index,
            data: shift.value,
            result,
            metadata: and.metadata,
            form: Form::Integer(and.bits),
        })
    }

    fn masked_bit(&self, result: &'a str, cmp: Operands<'a>, form: Form) -> Option<Test<'a>> {
        let and = Operands::parse(self.instruction(cmp.other("0")?, "and ")?)?;
        if and.bits != cmp.bits {
            return None;
        }
        [(and.left, and.right), (and.right, and.left)]
            .into_iter()
            .find_map(|(mask, data)| {
                let shift = Shift::parse(self.instruction(mask, "shl ")?)?;
                (shift.bits == and.bits && shift.value == "1").then_some(Test {
                    bits: shift.bits,
                    index: shift.index,
                    data,
                    result,
                    metadata: cmp.metadata,
                    form,
                })
            })
    }
}

fn integer(operand: &str) -> Option<(u8, &str)> {
    let (ty, value) = operand.split_once(' ')?;
    let bits = ty.strip_prefix('i')?.parse::<u8>().ok()?;
    matches!(bits, 8 | 16 | 32 | 64).then_some((bits, value))
}

struct Operands<'a> {
    bits: u8,
    left: &'a str,
    right: &'a str,
    metadata: &'a str,
}

impl<'a> Operands<'a> {
    fn parse(operands: &'a str) -> Option<Self> {
        let (bits, values) = integer(operands)?;
        let (left, rest) = split_operand(values)?;
        let (right, metadata) = split_operand(rest).unwrap_or((rest, ""));
        Some(Self {
            bits,
            left,
            right,
            metadata,
        })
    }

    fn other(&self, constant: &str) -> Option<&'a str> {
        if self.left == constant {
            Some(self.right)
        } else if self.right == constant {
            Some(self.left)
        } else {
            None
        }
    }
}

struct Shift<'a> {
    value: &'a str,
    index: &'a str,
    bits: u8,
}

impl<'a> Shift<'a> {
    fn parse(mut operands: &'a str) -> Option<Self> {
        while let Some(("nuw" | "nsw" | "exact", rest)) = operands.split_once(' ') {
            operands = rest;
        }
        let shift = Operands::parse(operands)?;
        shift.right.starts_with('%').then_some(Self {
            value: shift.left,
            index: shift.right,
            bits: shift.bits,
        })
    }
}

pub(super) struct Test<'a> {
    bits: u8,
    index: &'a str,
    data: &'a str,
    result: &'a str,
    form: Form,
    metadata: &'a str,
}

#[derive(Clone, Copy)]
enum Form {
    Integer(u8),
    EqualsZero,
    DiffersFromZero,
}

impl Test<'_> {
    pub(super) fn write(&self, output: &mut String, base: &str) {
        let bits = self.bits;
        let end = bits - 1;
        let index = self.index;
        let data = self.data;
        // The shift selects the original bit and retains poison for an invalid index.
        let _ = writeln!(output, "  {base}.count = sub i{bits} {end}, {index}");
        let _ = writeln!(output, "  {base}.sign = shl i{bits} {data}, {base}.count");
        let predicate = match self.form {
            Form::EqualsZero => "sge",
            Form::Integer(_) | Form::DiffersFromZero => "slt",
        };
        let comparison = format!("icmp {predicate} i{bits} {base}.sign, 0");
        let instruction = if let Form::Integer(result_bits) = self.form {
            let _ = writeln!(output, "  {base}.set = {comparison}");
            format!("zext i1 {base}.set to i{result_bits}")
        } else {
            comparison
        };
        write_result(output, self.result, &instruction, self.metadata);
    }
}
