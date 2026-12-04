use super::{split_operand, write_result};
use std::{collections::BTreeSet, fmt::Write as _};

#[derive(Clone, Copy)]
enum End {
    Leading,
    Trailing,
}

pub(super) struct Count<'a> {
    result: &'a str,
    operand: &'a str,
    bits: u16,
    end: End,
    metadata: &'a str,
}

impl<'a> Count<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, instruction) = line.trim().split_once(" = ")?;
        let (header, intrinsic) = instruction.split_once(" @llvm.")?;
        if !header.split_ascii_whitespace().any(|token| token == "call") {
            return None;
        }
        let (name, intrinsic) = intrinsic.split_once('.')?;
        let end = match name {
            "ctlz" => End::Leading,
            "cttz" => End::Trailing,
            _ => return None,
        };
        let (ty, invocation) = intrinsic.split_once('(')?;
        let bits = ty.strip_prefix('i')?.parse().ok()?;
        if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
            return None;
        }
        let (arguments, suffix) = invocation.rsplit_once(')')?;
        let (operand, zero) = split_operand(arguments.strip_prefix(ty)?.strip_prefix(' ')?)?;
        if !matches!(zero, "i1 false" | "i1 true") {
            return None;
        }
        let (_, metadata) = suffix.split_once(',').unwrap_or((suffix, ""));
        Some(Self {
            end,
            result,
            operand,
            bits,
            metadata,
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str, popcounts: &mut BTreeSet<u16>) {
        // BSF/BSR are outside LLAM's baseline x86 profile.
        let instruction = match self.end {
            End::Leading => self.leading_instruction(output, base),
            End::Trailing => {
                popcounts.insert(self.bits);
                self.trailing_instruction(output, base)
            }
        };
        write_result(output, self.result, &instruction, self.metadata);
    }

    fn trailing_instruction(&self, output: &mut String, base: &str) -> String {
        let bits = self.bits;
        let operand = self.operand;
        // Subtraction flips all bits below the lowest one. Mask off higher bits.
        let _ = writeln!(output, "  {base}.before = sub i{bits} {operand}, 1");
        let _ = writeln!(output, "  {base}.inverted = xor i{bits} {operand}, -1");
        let _ = writeln!(
            output,
            "  {base}.zeros = and i{bits} {base}.before, {base}.inverted"
        );
        format!("call i{bits} @llvm.ctpop.i{bits}(i{bits} {base}.zeros)")
    }

    fn leading_instruction(&self, output: &mut String, base: &str) -> String {
        let bits = self.bits;
        let operand = self.operand;
        let mut value = operand.to_owned();
        let mut count = "0".to_owned();
        for stage in (0..bits.ilog2()).rev() {
            let shift = 1 << stage;
            let name = format!("{base}.{stage}");
            // Search the high half when it is nonzero, otherwise count it.
            let _ = writeln!(output, "  {name}.high = lshr i{bits} {value}, {shift}");
            let _ = writeln!(output, "  {name}.empty = icmp eq i{bits} {name}.high, 0");
            let _ = writeln!(
                output,
                "  {name}.skip = select i1 {name}.empty, i{bits} {shift}, i{bits} 0"
            );
            let _ = writeln!(output, "  {name}.count = add i{bits} {count}, {name}.skip");
            let _ = writeln!(
                output,
                "  {name}.next = select i1 {name}.empty, i{bits} {value}, i{bits} {name}.high"
            );
            value = format!("{name}.next");
            count = format!("{name}.count");
        }
        // The search inspects all but the final bit. A zero input has one more.
        let _ = writeln!(output, "  {base}.empty = icmp eq i{bits} {operand}, 0");
        let _ = writeln!(output, "  {base}.extra = zext i1 {base}.empty to i{bits}");
        format!("add i{bits} {count}, {base}.extra")
    }
}

pub(super) fn declare(output: &mut String, original: &str, bits: u16) {
    let declaration = format!("declare i{bits} @llvm.ctpop.i{bits}(");
    if !original.contains(&declaration) {
        writeln!(output, "\n{declaration}i{bits})").unwrap();
    }
}
