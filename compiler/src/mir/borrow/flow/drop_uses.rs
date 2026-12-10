use super::*;

pub(super) fn loans<'a>(
    value: &'a Value,
    ty: TyId,
    context: &'a Context<'_>,
) -> impl Iterator<Item = (LoanId, LoanAvailability)> + 'a {
    value
        .fields
        .iter()
        .filter(move |(path, _)| value.unknown || value.opaque || observes(ty, path, context))
        .flat_map(move |(path, loans)| value.field_loans(path, loans))
}

pub(super) fn observes(mut ty: TyId, mut path: &[Key], context: &Context<'_>) -> bool {
    loop {
        if !context.properties.get(ty).may_drop {
            return false;
        }
        if crate::locks::guard(context.hir, ty).is_some() {
            // Unlock uses its owner reference, never T or references obtained
            // from T. A guard does not execute the payload's destructor.
            return path.first() == Some(&Key::Field(0));
        }
        // A user destructor can inspect any retained field, including otherwise
        // trivial references. Unknown structural paths remain conservative.
        if context.properties.user_drop(ty) || context.properties.union(ty) {
            return true;
        }
        if crate::tasks::task_arguments(context.hir, ty).is_some() {
            // Observation handles do not access future results on Drop. The
            // registry's ordinary drain use retains child/result ownership.
            return false;
        }
        let Some((child, rest)) = project(ty, path, context) else {
            return true;
        };
        ty = child;
        path = rest;
    }
}

pub(super) fn project<'a>(
    ty: TyId,
    path: &'a [Key],
    context: &Context<'_>,
) -> Option<(TyId, &'a [Key])> {
    let (step, rest) = path.split_first()?;
    let (child, rest) = match step {
        Key::Owned => (crate::shared::logical_element(context.hir, ty)?, rest),
        Key::Field(index) => (*context.properties.fields(ty)?.get(*index as usize)?, rest),
        Key::Variant(variant) => {
            let (Key::Field(index), rest) = rest.split_first()? else {
                return None;
            };
            (
                *context
                    .properties
                    .variant_fields(ty, *variant)?
                    .get(*index as usize)?,
                rest,
            )
        }
        Key::Element | Key::Index(_) => (crate::vector::sequence_element(context.hir, ty)?, rest),
        Key::TaskResult | Key::Split { .. } | Key::Window | Key::Deref => return None,
    };
    Some((child, rest))
}
