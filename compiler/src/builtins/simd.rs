use crate::types::{ConstId, Ty, TyId, TypeContext};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Add,
    Subtract,
    Multiply,
    Divide,
    ShiftLeft,
    ShiftRight,
    WrappingAdd,
    WrappingSubtract,
    WrappingMultiply,
    LessThan,
    Select,
}

impl Operation {
    pub(crate) fn checked(self) -> bool {
        matches!(
            self,
            Self::Add
                | Self::Subtract
                | Self::Multiply
                | Self::Divide
                | Self::ShiftLeft
                | Self::ShiftRight
        )
    }

    pub(crate) fn integer_only(self) -> bool {
        matches!(
            self,
            Self::ShiftLeft
                | Self::ShiftRight
                | Self::WrappingAdd
                | Self::WrappingSubtract
                | Self::WrappingMultiply
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Length {
    Known(u64),
    Generic(ConstId),
}

fn array(types: &TypeContext, ty: TyId) -> Option<(TyId, Length)> {
    match *types.get(ty) {
        Ty::Array {
            inner,
            length: length @ 1..=64,
        } => Some((inner, Length::Known(length))),
        Ty::SymbolicArray { inner, length } => Some((inner, Length::Generic(length))),
        _ => None,
    }
}

fn borrowed_array(types: &TypeContext, ty: TyId) -> Option<(TyId, Length)> {
    let Ty::Reference {
        mutable: false,
        inner,
        ..
    } = *types.get(ty)
    else {
        return None;
    };
    array(types, inner)
}

pub(crate) fn lane(types: &TypeContext, element: TyId) -> bool {
    matches!(
        types.get(element),
        Ty::Integer {
            bits: 0 | 8 | 16 | 32 | 64,
            ..
        } | Ty::Float { bits: 32 | 64 }
    )
}

pub(crate) fn shape(types: &TypeContext, parameters: &[TyId], result: TyId, op: Operation) -> bool {
    let (mask, left, right) = match (op, parameters) {
        (Operation::Select, [mask, left, right]) => (Some(*mask), *left, *right),
        (Operation::Select, _) => return false,
        (_, [left, right]) => (None, *left, *right),
        _ => return false,
    };
    let Some((element, length)) = borrowed_array(types, left) else {
        return false;
    };
    let valid_lane = matches!(types.get(element), Ty::Parameter { .. })
        || lane(types, element) && (!op.integer_only() || types.integer(element));
    let result_element = if op == Operation::LessThan {
        TyId::BOOL
    } else {
        element
    };
    valid_lane
        && borrowed_array(types, right) == Some((element, length))
        && mask.is_none_or(|mask| borrowed_array(types, mask) == Some((TyId::BOOL, length)))
        && array(types, result) == Some((result_element, length))
}
