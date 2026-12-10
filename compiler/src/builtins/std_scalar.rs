use crate::{
    reflection::Query,
    types::{GenericArg, Region, Ty, TyId, TypeContext},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
}

impl Arithmetic {
    pub(crate) fn opcode(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    Wrap,
    Check,
    Saturate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarOp {
    Size,
    Align,
    LayoutType { ty: TyId, alignment: bool },
    Describe(Query),
    DescribeType { query: Query, ty: TyId },
    EmptySlots,
    LeadingZeros,
    TrailingZeros,
    CountOnes,
    RotateLeft,
    RotateRight,
    SwapBytes,
    Integer(Arithmetic, Overflow),
    IntToFloat { signed: bool, bits: u16 },
    Float(FloatOp),
    ParseFloat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FloatOp {
    Sqrt,
    Abs,
    Fma,
    Sin,
    Cos,
    Tan,
    Atan2,
    Exp,
    Ln,
    Log2,
    Log10,
    Pow,
    Floor,
    Ceil,
    Round,
    Trunc,
    IsNan,
    IsInfinite,
}

impl ScalarOp {
    pub(crate) fn parse(name: &str) -> Option<Self> {
        use Arithmetic::*;
        use Overflow::*;
        Some(match name {
            "mem_size_of" => Self::Size,
            "mem_align_of" => Self::Align,
            "alloc_empty_slots" => Self::EmptySlots,
            "bit_leading_zeros" => Self::LeadingZeros,
            "bit_trailing_zeros" => Self::TrailingZeros,
            "bit_count_ones" => Self::CountOnes,
            "bit_rotate_left" => Self::RotateLeft,
            "bit_rotate_right" => Self::RotateRight,
            "bit_swap_bytes" => Self::SwapBytes,
            "int_wrapping_add" => Self::Integer(Add, Wrap),
            "int_wrapping_sub" => Self::Integer(Sub, Wrap),
            "int_wrapping_mul" => Self::Integer(Mul, Wrap),
            "int_checked_add" => Self::Integer(Add, Check),
            "int_checked_sub" => Self::Integer(Sub, Check),
            "int_checked_mul" => Self::Integer(Mul, Check),
            "int_saturating_add" => Self::Integer(Add, Saturate),
            "int_saturating_sub" => Self::Integer(Sub, Saturate),
            "int_saturating_mul" => Self::Integer(Mul, Saturate),
            "num_i64_to_f32" => Self::IntToFloat {
                signed: true,
                bits: 32,
            },
            "num_i64_to_f64" => Self::IntToFloat {
                signed: true,
                bits: 64,
            },
            "num_u64_to_f32" => Self::IntToFloat {
                signed: false,
                bits: 32,
            },
            "num_u64_to_f64" => Self::IntToFloat {
                signed: false,
                bits: 64,
            },
            "num_parse_float" => Self::ParseFloat,
            name if name.starts_with("meta_") => Self::Describe(Query::named(&name[5..])?),
            name => Self::Float(FloatOp::parse(name.strip_prefix("math_")?)?),
        })
    }

    pub(crate) fn static_text(self) -> bool {
        matches!(self, Self::Describe(q) | Self::DescribeType { query: q, .. } if q.text())
    }
}

impl FloatOp {
    const FUNCTIONS: &[(Self, &'static str)] = &[
        (Self::Sqrt, "sqrt"),
        (Self::Abs, "abs"),
        (Self::Fma, "fma"),
        (Self::Sin, "sin"),
        (Self::Cos, "cos"),
        (Self::Tan, "tan"),
        (Self::Atan2, "atan2"),
        (Self::Exp, "exp"),
        (Self::Ln, "ln"),
        (Self::Log2, "log2"),
        (Self::Log10, "log10"),
        (Self::Pow, "pow"),
        (Self::Floor, "floor"),
        (Self::Ceil, "ceil"),
        (Self::Round, "round"),
        (Self::Trunc, "trunc"),
        (Self::IsNan, "is_nan"),
        (Self::IsInfinite, "is_infinite"),
    ];

    fn parse(name: &str) -> Option<Self> {
        Self::FUNCTIONS
            .iter()
            .find_map(|&(operation, spelling)| (spelling == name).then_some(operation))
    }

    pub(crate) fn name(self) -> &'static str {
        Self::FUNCTIONS
            .iter()
            .find_map(|&(operation, spelling)| (operation == self).then_some(spelling))
            .expect("each float operation has a spelling")
    }

    pub(crate) fn arity(self) -> usize {
        match self {
            Self::Fma => 3,
            Self::Pow | Self::Atan2 => 2,
            _ => 1,
        }
    }

    pub(crate) fn llvm(self) -> Option<&'static str> {
        match self {
            Self::Sqrt => Some("sqrt"),
            Self::Abs => Some("fabs"),
            Self::Fma => Some("fma"),
            Self::Floor | Self::Ceil | Self::Round | Self::Trunc => Some(self.name()),
            _ => None,
        }
    }

    pub(crate) fn rounds(self) -> bool {
        matches!(self, Self::Floor | Self::Ceil | Self::Round | Self::Trunc)
    }

    pub(crate) fn classifies(self) -> bool {
        matches!(self, Self::IsNan | Self::IsInfinite)
    }

    pub(crate) fn may_use_libm(self) -> bool {
        self == Self::Fma || (self.llvm().is_none() && !self.classifies())
    }
}

pub(crate) fn shape(types: &TypeContext, args: &[TyId], result: TyId, op: ScalarOp) -> bool {
    let integer = |ty| matches!(types.get(ty), Ty::Parameter { .. } | Ty::Integer { .. });
    let count = |ty| {
        matches!(
            types.get(ty),
            Ty::Integer {
                bits: 32,
                signed: false
            }
        )
    };
    match (op, args) {
        (ScalarOp::Describe(query) | ScalarOp::DescribeType { query, .. }, args) => {
            let usize_ty = |ty| {
                matches!(
                    types.get(ty),
                    Ty::Integer {
                        signed: false,
                        bits: 0
                    }
                )
            };
            let valid_arguments = match args {
                [] => !query.indexed(),
                [index] => query.indexed() && usize_ty(*index),
                _ => false,
            };
            valid_arguments
                && if query.text() {
                    matches!(
                        types.get(result),
                        Ty::Reference {
                            region: Region::Static,
                            mutable: false,
                            inner: TyId::STR
                        }
                    )
                } else {
                    usize_ty(result)
                }
        }
        (ScalarOp::Size | ScalarOp::Align | ScalarOp::LayoutType { .. }, []) => {
            matches!(
                types.get(result),
                Ty::Integer {
                    bits: 0,
                    signed: false
                }
            )
        }
        (ScalarOp::EmptySlots, []) => {
            matches!(
                types.get(result),
                Ty::Array { .. } | Ty::SymbolicArray { .. }
            )
        }
        (ScalarOp::LeadingZeros | ScalarOp::TrailingZeros | ScalarOp::CountOnes, [word]) => {
            integer(*word) && count(result)
        }
        (ScalarOp::RotateLeft | ScalarOp::RotateRight, [word, distance]) => {
            integer(*word) && result == *word && count(*distance)
        }
        (ScalarOp::SwapBytes, [word]) => integer(*word) && result == *word,
        (ScalarOp::Integer(_, policy), [left, right]) => {
            integer(*left)
                && left == right
                && match policy {
                    Overflow::Check => matches!(types.get(result),
                        Ty::Named { arguments, .. } if arguments == &[GenericArg::Type(*left)]),
                    _ => result == *left,
                }
        }
        (ScalarOp::IntToFloat { signed, bits }, [word]) => {
            matches!(types.get(*word), Ty::Integer { bits: 64, signed: actual } if *actual == signed)
                && types.get(result) == &(Ty::Float { bits })
        }
        (ScalarOp::Float(operation), [first, ..]) => {
            matches!(types.get(*first), Ty::Float { bits: 32 | 64 })
                && args.len() == operation.arity()
                && args.iter().all(|arg| arg == first)
                && result
                    == if operation.classifies() {
                        TyId::BOOL
                    } else {
                        *first
                    }
        }
        (ScalarOp::ParseFloat, [input, value, index]) => {
            parse_shape(types, *input, *value, *index, result)
        }
        _ => false,
    }
}

fn parse_shape(types: &TypeContext, input: TyId, value: TyId, index: TyId, result: TyId) -> bool {
    matches!(
        types.get(input),
        Ty::Reference {
            mutable: false,
            inner: TyId::STR,
            ..
        }
    ) && matches!(types.get(value), Ty::Reference { mutable: true, inner, .. }
            if matches!(types.get(*inner), Ty::Float { bits: 32 | 64 }))
        && matches!(types.get(index), Ty::Reference { mutable: true, inner, .. }
            if matches!(types.get(*inner), Ty::Integer { bits: 0, signed: false }))
        && matches!(
            types.get(result),
            Ty::Integer {
                bits: 32,
                signed: true
            }
        )
}
