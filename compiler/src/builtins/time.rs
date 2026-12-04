use crate::{
    hir,
    types::{Ty, TyId},
};
pub(crate) fn shape(p: &hir::Program, ty: TyId, sleep: bool) -> bool {
    let Ty::Function {
        parameters,
        result,
        effects,
    } = p.types.get(ty)
    else {
        return false;
    };
    let u64_type = |t| {
        matches!(
            p.types.get(t),
            Ty::Integer {
                signed: false,
                bits: 64
            }
        )
    };
    effects.execution == crate::types::ExecutionClass::Managed
        && if sleep {
            parameters.len() == 1 && u64_type(parameters[0]) && *result == TyId::VOID
        } else {
            parameters.is_empty() && u64_type(*result)
        }
}
