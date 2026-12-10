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

pub(super) struct Selection {
    pub owner: DefId,
    pub arguments: Vec<GenericArg>,
    value: TyId,
}

pub(crate) fn associated_value(
    program: &mut Program,
    member: DefId,
    arguments: &[GenericArg],
) -> Result<Option<TyId>, SelectionError> {
    if matches!(arguments.first(), Some(GenericArg::Type(ty)) if *ty == TyId::ERROR)
        && program.associated.members.contains_key(&member)
    {
        return Ok(Some(TyId::ERROR));
    }
    let Some(selected) = select(program, member, arguments)? else {
        return Ok(None);
    };
    if check_bounds(program, selected.owner, &selected.arguments).is_err() {
        // A generic projection can remain symbolic until concrete arguments
        // establish the requirements of the selected implementation.
        return Ok(None);
    }
    selected.instantiate(program, member, arguments).map(Some)
}

pub(super) fn select(
    program: &Program,
    member: DefId,
    arguments: &[GenericArg],
) -> Result<Option<Selection>, SelectionError> {
    let Some(&trait_id) = program.associated.members.get(&member) else {
        return Ok(None);
    };
    let [GenericArg::Type(target), rest @ ..] = arguments else {
        return Err(SelectionError(
            "associated type requires a Self argument".into(),
        ));
    };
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
    Ok(Some(Selection {
        owner,
        arguments: inferred,
        value,
    }))
}

impl Selection {
    pub(super) fn instantiate(
        self,
        program: &mut Program,
        member: DefId,
        arguments: &[GenericArg],
    ) -> Result<TyId, SelectionError> {
        let mapped = program
            .types
            .substitute_generics(self.value, self.owner, &self.arguments)
            .map_err(|error| SelectionError(error.to_string()))?;
        if matches!(program.types.get(mapped), Ty::Named { definition, arguments: found }
            if *definition == member && found == arguments)
        {
            return Err(SelectionError(
                "associated type definition is recursive".into(),
            ));
        }
        Ok(mapped)
    }
}
