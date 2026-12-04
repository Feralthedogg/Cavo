use super::{split_operand, write_result};
use std::fmt::Write as _;

pub(super) struct IntegerPair<'a> {
    result: &'a str,
    predicate: &'a str,
    left: &'a str,
    right: &'a str,
    metadata: &'a str,
}

impl<'a> IntegerPair<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, comparison) = line.trim().split_once(" = icmp ")?;
        let (predicate, operands) = comparison.split_once(" <2 x i32> ")?;
        if !result.starts_with('%') || !matches!(predicate, "eq" | "ne") {
            return None;
        }
        let (left, tail) = split_operand(operands)?;
        let (right, metadata) = split_operand(tail).unwrap_or((tail, ""));
        Some(Self {
            result,
            predicate,
            left,
            right,
            metadata,
        })
    }

    pub(super) fn write(&self, output: &mut String, base: &str) {
        // Two lanes can be compared directly in general-purpose registers.
        // The widened vector compare can introduce an unqualified MOVMSKPD.
        for index in 0..2 {
            let _ = writeln!(
                output,
                "  {base}.left{index} = extractelement <2 x i32> {}, i32 {index}
  {base}.right{index} = extractelement <2 x i32> {}, i32 {index}
  {base}.flag{index} = icmp {} i32 {base}.left{index}, {base}.right{index}",
                self.left, self.right, self.predicate,
            );
        }
        let _ = writeln!(
            output,
            "  {base}.first = insertelement <2 x i1> poison, i1 {base}.flag0, i32 0"
        );
        write_result(
            output,
            self.result,
            &format!("insertelement <2 x i1> {base}.first, i1 {base}.flag1, i32 1"),
            self.metadata,
        );
    }
}
