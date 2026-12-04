use super::{split_operand, write_result};
use std::{collections::BTreeSet, fmt::Write as _};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Intrinsic(&'static str, &'static str);

impl Intrinsic {
    fn name(self) -> String {
        let Self(scalar, predicate) = self;
        if scalar == "float" {
            format!("llvm.x86.sse.ucomi{predicate}.ss")
        } else {
            format!("llvm.x86.sse2.ucomi{predicate}.sd")
        }
    }

    fn vector(self) -> &'static str {
        if self.0 == "float" {
            "<4 x float>"
        } else {
            "<2 x double>"
        }
    }

    pub(super) fn declare(self, output: &mut String, original: &str) {
        let name = self.name();
        let vector = self.vector();
        if !original.contains(&format!("declare i32 @{name}(")) {
            writeln!(output, "\ndeclare i32 @{name}({vector}, {vector})").unwrap();
        }
    }
}

enum Test {
    Direct(&'static str),
    Ordered,
    OrderedDifferent,
    Literal(bool),
}

fn predicate(name: &str) -> Option<(Test, bool)> {
    use Test::*;
    Some(match name {
        "oeq" => (Direct("eq"), false),
        "une" => (Direct("neq"), false),
        "olt" => (Direct("lt"), false),
        "ole" => (Direct("le"), false),
        "ogt" => (Direct("gt"), false),
        "oge" => (Direct("ge"), false),
        "ult" => (Direct("ge"), true),
        "ule" => (Direct("gt"), true),
        "ugt" => (Direct("le"), true),
        "uge" => (Direct("lt"), true),
        "ord" => (Ordered, false),
        "uno" => (Ordered, true),
        "one" => (OrderedDifferent, false),
        "ueq" => (OrderedDifferent, true),
        "true" => (Literal(true), false),
        "false" => (Literal(false), false),
        _ => return None,
    })
}

pub(super) struct Comparison<'a> {
    result: &'a str,
    scalar: &'static str,
    lanes: Option<usize>,
    left: &'a str,
    right: &'a str,
    test: Test,
    negate: bool,
    metadata: &'a str,
}

impl<'a> Comparison<'a> {
    pub(super) fn parse(line: &'a str) -> Option<Self> {
        let (result, operands) = line.trim().split_once(" = fcmp ")?;
        if !result.starts_with('%') {
            return None;
        }
        let (left, right) = split_operand(operands)?;
        let (right, metadata) = split_operand(right).unwrap_or((right, ""));
        let (predicate_text, scalar, lanes, left) =
            if let Some((prefix, vector)) = left.split_once('<') {
                let (shape, value) = vector.split_once("> ")?;
                let (lanes, scalar) = shape.split_once(" x ")?;
                (prefix, scalar, Some(lanes.parse().ok()?), value)
            } else if let Some((prefix, value)) = left.split_once(" float ") {
                (prefix, "float", None, value)
            } else {
                let (prefix, value) = left.split_once(" double ")?;
                (prefix, "double", None, value)
            };
        let scalar = match scalar {
            "float" => "float",
            "double" => "double",
            _ => return None,
        };
        let (test, negate) = predicate(predicate_text.split_whitespace().last()?)?;
        Some(Self {
            result,
            scalar,
            lanes,
            left,
            right,
            test,
            negate,
            metadata,
        })
    }

    pub(super) fn write(&self, out: &mut String, base: &str, used: &mut BTreeSet<Intrinsic>) {
        let Some(lanes) = self.lanes else {
            let result = self.write_lane(out, base, self.left, self.right, used);
            write_result(
                out,
                self.result,
                &format!("or i1 {result}, false"),
                self.metadata,
            );
            return;
        };
        let mut vector = "poison".to_owned();
        let scalar = self.scalar;
        for lane in 0..lanes {
            let name = format!("{base}.{lane}");
            let left = format!("{name}.left");
            let right = format!("{name}.right");
            writeln!(
                out,
                "  {left} = extractelement <{lanes} x {scalar}> {}, i32 {lane}",
                self.left
            )
            .unwrap();
            writeln!(
                out,
                "  {right} = extractelement <{lanes} x {scalar}> {}, i32 {lane}",
                self.right
            )
            .unwrap();
            let result = self.write_lane(out, &name, &left, &right, used);
            let insert = format!("insertelement <{lanes} x i1> {vector}, i1 {result}, i32 {lane}");
            if lane + 1 == lanes {
                write_result(out, self.result, &insert, self.metadata);
            } else {
                vector = format!("{name}.vector");
                writeln!(out, "  {vector} = {insert}").unwrap();
            }
        }
    }

    fn write_lane(
        &self,
        out: &mut String,
        base: &str,
        left: &str,
        right: &str,
        used: &mut BTreeSet<Intrinsic>,
    ) -> String {
        if let Test::Literal(value) = self.test {
            return value.to_string();
        }
        let vector = Intrinsic(self.scalar, "eq").vector();
        let a = format!("{base}.a");
        let b = format!("{base}.b");
        for (name, value) in [(&a, left), (&b, right)] {
            writeln!(
                out,
                "  {name} = insertelement {vector} poison, {} {value}, i32 0",
                self.scalar
            )
            .unwrap();
        }
        // The ucomi intrinsics produce flags and integer SETcc instructions,
        // including ordered and unordered NaN semantics from LLVM's lowering.
        let mut compare = |suffix, op, lhs: &str, rhs: &str| {
            let target = Intrinsic(self.scalar, op);
            used.insert(target);
            let name = format!("{base}.{suffix}");
            writeln!(
                out,
                "  {name}.int = call i32 @{}({vector} {lhs}, {vector} {rhs})",
                target.name()
            )
            .unwrap();
            writeln!(out, "  {name} = trunc i32 {name}.int to i1").unwrap();
            name
        };
        let value = match self.test {
            Test::Direct(op) => compare("test", op, &a, &b),
            Test::Ordered => {
                let left = compare("first", "eq", &a, &a);
                let right = compare("second", "eq", &b, &b);
                writeln!(out, "  {base}.test = and i1 {left}, {right}").unwrap();
                format!("{base}.test")
            }
            Test::OrderedDifferent => {
                let less = compare("first", "lt", &a, &b);
                let greater = compare("second", "gt", &a, &b);
                writeln!(out, "  {base}.test = or i1 {less}, {greater}").unwrap();
                format!("{base}.test")
            }
            Test::Literal(_) => unreachable!(),
        };
        if self.negate {
            writeln!(out, "  {base}.inv = xor i1 {value}, true").unwrap();
            return format!("{base}.inv");
        }
        value
    }
}
