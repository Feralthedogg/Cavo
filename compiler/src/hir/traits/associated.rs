use super::*;
use crate::hir::Program;
use crate::types::Ty;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AssociatedTypes {
    /// The declaration's generic arguments are Self followed by trait arguments.
    pub members: BTreeMap<DefId, DefId>,
    /// Each value is expressed in the implementing definition's parameter scope.
    pub values: BTreeMap<(DefId, DefId), TyId>,
}

pub(crate) fn associated_value(
    program: &mut Program,
    member: DefId,
    arguments: &[GenericArg],
) -> Result<Option<TyId>, SelectionError> {
    let Some(&trait_id) = program.associated.members.get(&member) else {
        return Ok(None);
    };
    let [GenericArg::Type(target), rest @ ..] = arguments else {
        return Err(SelectionError(
            "associated type requires a Self argument".into(),
        ));
    };
    if *target == TyId::ERROR {
        return Ok(Some(TyId::ERROR));
    }
    let reference = TraitRef {
        definition: trait_id,
        arguments: rest.to_vec(),
    };
    let Some((index, inferred)) = select_trait(program, *target, &reference)? else {
        return Ok(None);
    };
    let owner = program.implementations[index].definition;
    let Some(&value) = program.associated.values.get(&(owner, member)) else {
        return Ok(None);
    };
    if check_bounds(program, owner, &inferred).is_err() {
        // In a generic signature a projection can remain symbolic until
        // the enclosing bounds and concrete arguments become available.
        return Ok(None);
    }
    let mapped = program
        .types
        .substitute_generics(value, owner, &inferred)
        .map_err(|error| SelectionError(error.to_string()))?;
    if matches!(program.types.get(mapped), Ty::Named { definition, arguments: found }
        if *definition == member && found == arguments)
    {
        return Err(SelectionError(
            "associated type definition is recursive".into(),
        ));
    }
    Ok(Some(mapped))
}
