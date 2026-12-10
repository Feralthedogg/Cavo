use super::*;
use crate::{
    contracts::{Arithmetic as A, FloatOp as F, Overflow as O, ScalarOp as S},
    syntax::ast::BinaryOp as B,
};
use arithmetic::{mask, signed_value};

impl Machine<'_> {
    pub(super) fn scalar_intrinsic(&mut self, op: S, args: &[Value], ty: TyId) -> Result<Value> {
        match op {
            S::LayoutType {
                ty: queried,
                alignment,
            } => {
                let layout = self.layout(queried)?;
                let value = if alignment {
                    layout.alignment
                } else {
                    layout.size
                };
                Ok(Value::bits(ty, value.into()))
            }
            S::Size | S::Align => Err(Error::Undefined("unspecialized layout query")),
            S::Describe(_) => Err(Error::Undefined("unspecialized reflection query")),
            S::DescribeType {
                query,
                ty: inspected,
            } => {
                let values = query
                    .describe(
                        inspected,
                        &self.program.hir,
                        &self.program.layouts,
                        self.symbols,
                    )
                    .map_err(Error::Unsupported)?;
                let index = if let [value] = args {
                    value.unsigned()?
                } else {
                    0
                };
                let value = usize::try_from(index)
                    .ok()
                    .and_then(|index| values.get(index));
                self.constant(value.unwrap_or(&query.missing()), ty)
            }
            S::EmptySlots => self.empty_slots(ty),
            S::Integer(operation, policy) => self.policy(operation, policy, args, ty),
            S::IntToFloat { signed, bits } => integer_to_float(&args[0], ty, signed, bits),
            S::Float(operation) => {
                let Ty::Float { bits } = self.program.hir.types.get(args[0].ty) else {
                    return Err(Error::Undefined("floating-point intrinsic type"));
                };
                math(operation, args, ty, *bits)
            }
            S::ParseFloat => Err(Error::Unsupported(
                "platform float parsing requires native execution",
            )),
            _ => self.bit_operation(op, args, ty),
        }
    }

    fn empty_slots(&self, ty: TyId) -> Result<Value> {
        let Ty::Array { inner, length } = *self.program.hir.types.get(ty) else {
            return Err(Error::Undefined("inline storage has no array type"));
        };
        if length > self.limits.objects.min(self.remaining) as u64 {
            return Err(Error::Limit("inline storage element budget"));
        }
        let value = self.variant(inner, "None", Vec::new())?;
        Ok(Value {
            ty,
            kind: ValueKind::Fields(vec![value; length as usize]),
        })
    }

    fn bit_operation(&self, op: S, args: &[Value], ty: TyId) -> Result<Value> {
        let (width, _) = self.integer_type(args[0].ty)?;
        let bits = args[0].unsigned()? & mask(width);
        let value = match op {
            S::LeadingZeros => u128::from(bits.leading_zeros() - (128 - width)),
            S::TrailingZeros => u128::from(bits.trailing_zeros().min(width)),
            S::CountOnes => u128::from(bits.count_ones()),
            S::SwapBytes => bits.swap_bytes() >> (128 - width),
            S::RotateLeft | S::RotateRight => {
                let distance = args[1].unsigned()? % u128::from(width);
                if distance == 0 {
                    bits
                } else if op == S::RotateLeft {
                    (bits << distance | bits >> (u128::from(width) - distance)) & mask(width)
                } else {
                    (bits >> distance | bits << (u128::from(width) - distance)) & mask(width)
                }
            }
            _ => return Err(Error::Undefined("unexpected bit operation")),
        };
        Ok(Value::bits(ty, value))
    }

    fn policy(&self, op: A, policy: O, args: &[Value], ty: TyId) -> Result<Value> {
        let (width, signed) = self.integer_type(args[0].ty)?;
        let (left, right) = (args[0].unsigned()?, args[1].unsigned()?);
        if policy == O::Wrap {
            let wrapped = match op {
                A::Add => left.wrapping_add(right),
                A::Sub => left.wrapping_sub(right),
                A::Mul => left.wrapping_mul(right),
            };
            return Ok(Value::bits(ty, wrapped & mask(width)));
        }
        let operator = match op {
            A::Add => B::Add,
            A::Sub => B::Subtract,
            A::Mul => B::Multiply,
        };
        let checked = self.binary(operator, args[0].clone(), args[1].clone());
        match (policy, checked) {
            (O::Check, Ok(value)) => self.variant(ty, "Some", vec![value]),
            (O::Check, Err(Error::Trap(_))) => self.variant(ty, "None", Vec::new()),
            (O::Saturate, Ok(value)) => Ok(value),
            (O::Saturate, Err(Error::Trap(_))) => {
                Ok(Value::bits(ty, saturation(op, width, signed, left, right)))
            }
            (_, Err(error)) => Err(error),
            (O::Wrap, Ok(_)) => unreachable!("wrapping was handled before checked arithmetic"),
        }
    }
}

fn integer_to_float(value: &Value, ty: TyId, signed: bool, bits: u16) -> Result<Value> {
    let word = value.unsigned()? as u64;
    let float_bits = match (signed, bits) {
        (true, 32) => u64::from((word as i64 as f32).to_bits()),
        (false, 32) => u64::from((word as f32).to_bits()),
        (true, 64) => (word as i64 as f64).to_bits(),
        (false, 64) => (word as f64).to_bits(),
        _ => return Err(Error::Undefined("integer conversion result width")),
    };
    Ok(Value {
        ty,
        kind: ValueKind::FloatBits(float_bits),
    })
}

fn saturation(op: A, width: u32, signed: bool, left: u128, right: u128) -> u128 {
    if !signed {
        return if op == A::Sub { 0 } else { mask(width) };
    }
    let direction = if op == A::Mul { left ^ right } else { left };
    let bound = 1_u128 << (width - 1);
    if signed_value(direction, width) < 0 {
        bound
    } else {
        bound - 1
    }
}

macro_rules! evaluate_math {
    ($op:expr, $args:expr, $ty:expr, $float:ty, $bits:ty, $pack:path) => {{
        let operand = |index: usize| match $args.get(index).map(|value| &value.kind) {
            Some(ValueKind::FloatBits(raw)) => Ok(<$float>::from_bits(*raw as $bits)),
            _ => Err(Error::Undefined("floating-point intrinsic operand")),
        };
        let x = operand(0)?;
        let scalar = match $op {
            F::IsNan => return Ok(Value::boolean(x.is_nan())),
            F::IsInfinite => return Ok(Value::boolean(x.is_infinite())),
            F::Sqrt => x.sqrt(),
            F::Abs => x.abs(),
            F::Fma => x.mul_add(operand(1)?, operand(2)?),
            F::Sin => x.sin(),
            F::Cos => x.cos(),
            F::Tan => x.tan(),
            F::Atan2 => x.atan2(operand(1)?),
            F::Exp => x.exp(),
            F::Ln => x.ln(),
            F::Log2 => x.log2(),
            F::Log10 => x.log10(),
            F::Pow => x.powf(operand(1)?),
            F::Floor => x.floor(),
            F::Ceil => x.ceil(),
            F::Round => x.round(),
            F::Trunc => x.trunc(),
        };
        Ok(Value {
            ty: $ty,
            kind: ValueKind::FloatBits($pack(scalar.to_bits())),
        })
    }};
}

fn math(op: F, args: &[Value], ty: TyId, bits: u16) -> Result<Value> {
    // Classifier results are bool, so inspect the operand type at the call site.
    if bits == 32 {
        evaluate_math!(op, args, ty, f32, u32, u64::from)
    } else {
        evaluate_math!(op, args, ty, f64, u64, std::convert::identity)
    }
}
