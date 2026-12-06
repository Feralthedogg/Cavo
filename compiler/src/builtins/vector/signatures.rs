use super::*;
use crate::types::Region;

fn same(program: &hir::Program, a: TyId, b: TyId) -> bool {
    program.types.compatible(a, b) && program.types.region_invariant(a, b)
}

fn usize_type(program: &hir::Program, ty: TyId) -> bool {
    matches!(
        program.types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 0
        }
    )
}

fn receiver(program: &hir::Program, ty: TyId, mutable: bool) -> Option<(Region, TyId)> {
    match program.types.get(ty) {
        Ty::Reference {
            region,
            mutable: actual,
            inner,
        } if *actual == mutable => Some((*region, element(program, *inner)?)),
        _ => None,
    }
}

fn empty_error(program: &hir::Program, ty: TyId) -> bool {
    matches!(program.types.get(ty), Ty::Named { definition, arguments }
        if arguments.is_empty() && program.records.iter().any(|record|
            record.definition == *definition && record.fields.is_empty()))
}

fn result(program: &hir::Program, ty: TyId, value: TyId) -> bool {
    crate::owned::result_variants(program).is_some()
        && result_arguments(program, ty)
            .is_some_and(|(ok, err)| same(program, ok, value) && empty_error(program, err))
}

pub(crate) fn intrinsic_shape(program: &hir::Program, ty: TyId, role: Intrinsic) -> bool {
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    if effects.execution != crate::types::ExecutionClass::Managed {
        return false;
    }
    use Intrinsic::*;
    match role {
        VectorNew | VectorWithCapacity => constructor(program, role, parameters, *result),
        VectorLength | VectorCapacity | VectorGet | VectorGetMut | VectorSlice | VectorSliceMut => {
            access(program, role, parameters, *result)
        }
        _ => mutation(program, role, parameters, *result),
    }
}

fn constructor(program: &hir::Program, role: Intrinsic, parameters: &[TyId], output: TyId) -> bool {
    match (role, parameters) {
        (Intrinsic::VectorNew, []) => element(program, output).is_some(),
        (Intrinsic::VectorWithCapacity, [count]) => {
            usize_type(program, *count)
                && result_arguments(program, output).is_some_and(|(ok, err)| {
                    element(program, ok).is_some()
                        && empty_error(program, err)
                        && crate::owned::result_variants(program).is_some()
                })
        }
        _ => false,
    }
}

fn access(program: &hir::Program, role: Intrinsic, parameters: &[TyId], output: TyId) -> bool {
    use Intrinsic::*;
    match (role, parameters) {
        (VectorLength | VectorCapacity, [value]) => {
            receiver(program, *value, false).is_some() && usize_type(program, output)
        }
        (VectorGet | VectorGetMut, [value, index]) => {
            usize_type(program, *index) && view(program, *value, output, role, View::Element)
        }
        (VectorSlice | VectorSliceMut, [value]) => view(program, *value, output, role, View::Slice),
        _ => false,
    }
}

fn mutation(program: &hir::Program, role: Intrinsic, parameters: &[TyId], output: TyId) -> bool {
    use Intrinsic::*;
    match (role, parameters) {
        (VectorExtendBytes, [vector, bytes, start, count]) => {
            receiver(program, *vector, true).is_some_and(|(_, inner)| byte(program, inner))
                && matches!(program.types.get(*bytes), Ty::Reference { mutable: false, inner, .. }
                    if matches!(program.types.get(*inner), Ty::Slice(element) if byte(program, *element)))
                && usize_type(program, *start)
                && usize_type(program, *count)
                && result(program, output, TyId::VOID)
        }
        (VectorReserve | VectorReserveExactBytes, [value, count]) => {
            receiver(program, *value, true)
                .is_some_and(|(_, inner)| role == VectorReserve || byte(program, inner))
                && usize_type(program, *count)
                && result(program, output, TyId::VOID)
        }
        (VectorPush, [vector, value]) => push(program, *vector, *value, output),
        (VectorPop, [value]) => option_item(program, *value, output),
        (VectorIterNext, [value, cursor]) => {
            matches!(program.types.get(*cursor), Ty::Reference { inner, mutable: true, .. }
                if usize_type(program, *inner))
                && option_item(program, *value, output)
        }
        (VectorClear, [value]) => receiver(program, *value, true).is_some() && output == TyId::VOID,
        (VectorClearIter | VectorTruncate, [value, count]) => {
            receiver(program, *value, true).is_some()
                && usize_type(program, *count)
                && output == TyId::VOID
        }
        _ => false,
    }
}

fn option_item(program: &hir::Program, vector: TyId, output: TyId) -> bool {
    receiver(program, vector, true).is_some_and(|(_, inner)| {
        option_value(program, output).is_some_and(|found| same(program, inner, found))
    }) && option_variants(program).is_some()
}

fn byte(program: &hir::Program, ty: TyId) -> bool {
    matches!(
        program.types.get(ty),
        Ty::Integer {
            signed: false,
            bits: 8
        }
    )
}

fn push(program: &hir::Program, vector: TyId, value: TyId, output: TyId) -> bool {
    let Some((_, inner)) = receiver(program, vector, true) else {
        return false;
    };
    let Some((ok, error)) = result_arguments(program, output) else {
        return false;
    };
    ok == TyId::VOID
        && same(program, inner, value)
        && crate::owned::failure_value(program, error)
            .is_some_and(|returned| same(program, inner, returned))
        && crate::owned::result_variants(program).is_some()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum View {
    Element,
    Slice,
}

fn view(program: &hir::Program, vector: TyId, output: TyId, role: Intrinsic, view: View) -> bool {
    let Some(mutable) = borrow_mutability(role) else {
        return false;
    };
    let Some((region, element)) = receiver(program, vector, mutable) else {
        return false;
    };
    let output = if view == View::Slice {
        output
    } else {
        if option_variants(program).is_none() {
            return false;
        }
        let Some(output) = option_value(program, output) else {
            return false;
        };
        output
    };
    let Ty::Reference {
        region: found,
        mutable: actual,
        inner,
    } = program.types.get(output)
    else {
        return false;
    };
    let inner = if view == View::Slice {
        let Ty::Slice(inner) = program.types.get(*inner) else {
            return false;
        };
        *inner
    } else {
        *inner
    };
    *actual == mutable && *found == region && same(program, element, inner)
}
