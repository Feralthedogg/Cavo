use super::*;
use cavo_compiler::{contracts::SimdOperation as V, syntax::ast::BinaryOp as B};

impl Machine<'_> {
    pub(super) fn simd(&mut self, operation: V, arguments: &[Value], ty: TyId) -> Result<Value> {
        let (mask, left, right) = match (operation, arguments) {
            (V::Select, [mask, left, right]) => (Some(self.simd_array(mask)?), left, right),
            (V::Select, _) => return Err(Error::Undefined("SIMD select arguments")),
            (_, [left, right]) => (None, left, right),
            _ => return Err(Error::Undefined("SIMD binary arguments")),
        };
        let left = self.simd_array(left)?;
        let right = self.simd_array(right)?;
        let left = left.fields()?;
        let right = right.fields()?;
        let Ty::Array { length, .. } = *self.program.hir.types.get(ty) else {
            return Err(Error::Undefined("SIMD result array type"));
        };
        if left.len() as u64 != length || left.len() != right.len() {
            return Err(Error::Undefined("SIMD lane count"));
        }
        let fields = if let Some(mask) = mask.as_ref() {
            let mask = mask.fields()?;
            if mask.len() != left.len() {
                return Err(Error::Undefined("SIMD mask count"));
            }
            left.iter()
                .zip(right)
                .zip(mask)
                .map(|((left, right), lane)| {
                    Ok(if lane.boolean_value()? { left } else { right }.clone())
                })
                .collect::<Result<Vec<_>>>()?
        } else {
            left.iter()
                .zip(right)
                .map(|(left, right)| self.simd_binary(operation, left, right))
                .collect::<Result<Vec<_>>>()?
        };
        Ok(Value {
            ty,
            kind: ValueKind::Fields(fields),
        })
    }

    fn simd_array(&mut self, source: &Value) -> Result<Value> {
        let address = self.reference_target(source)?;
        self.read(&address)
    }

    fn simd_binary(&self, operation: V, left: &Value, right: &Value) -> Result<Value> {
        let operation = match operation {
            V::Add => B::Add,
            V::Subtract => B::Subtract,
            V::Multiply => B::Multiply,
            V::Divide => B::Divide,
            V::ShiftLeft => B::ShiftLeft,
            V::ShiftRight => B::ShiftRight,
            V::LessThan => B::Less,
            V::WrappingAdd | V::WrappingSubtract | V::WrappingMultiply => {
                let a = left.unsigned()?;
                let b = right.unsigned()?;
                let (width, _) = self.integer_type(left.ty)?;
                let value = match operation {
                    V::WrappingAdd => a.wrapping_add(b),
                    V::WrappingSubtract => a.wrapping_sub(b),
                    _ => a.wrapping_mul(b),
                };
                return Ok(Value::bits(left.ty, value & arithmetic::mask(width)));
            }
            V::Select => return Err(Error::Undefined("SIMD select requires a mask")),
        };
        self.binary(operation, left.clone(), right.clone())
    }
}
