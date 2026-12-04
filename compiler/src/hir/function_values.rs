//! A source-scoped specialized address. Mono resolves the original checked
//! function instance; this private declaration has no runtime thunk or trust.
use super::*;
use crate::types::Ty;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Value {
    pub owner: DefId,
    pub target: DefId,
    pub arguments: Vec<GenericArg>,
    pub signature: TyId,
}

pub(crate) fn has_required_contract(program: &Program, definition: DefId) -> bool {
    let required = |definition: DefId| {
        program.definitions[definition]
            .declaration_clauses
            .iter()
            .any(|(kind, _)| *kind == ClauseKind::Requires)
    };
    required(definition)
        || program
            .implementations
            .iter()
            .flat_map(|item| &item.methods)
            .filter(|method| method.implementation == definition)
            .filter_map(|method| method.declaration)
            .any(required)
}

pub(crate) fn validate(program: &Program) -> Result<(), InvariantError> {
    for (&definition, value) in &program.modular.function_values {
        let item = program
            .definitions
            .get(definition.0 as usize)
            .ok_or_else(|| {
                InvariantError("invalid specialized function value definition".into())
            })?;
        let target = program
            .definitions
            .get(value.target.0 as usize)
            .ok_or_else(|| InvariantError("invalid specialized function value target".into()))?;
        if value.owner >= definition
            || value.target >= definition
            || item.kind != DefinitionKind::Function
            || item.ty != value.signature
            || !item.generic_parameter_kinds.is_empty()
            || target.kind != DefinitionKind::Function
            || value.arguments.len() != target.generic_parameter_kinds.len()
            || has_required_contract(program, value.target)
            || program.contracts.intrinsics.contains_key(&value.target)
        {
            return Err(InvariantError(
                "specialized function value does not retain its checked source identity".into(),
            ));
        }
        if !matches!(
            program.types.get(value.signature),
            Ty::Function { .. } | Ty::ForAll { .. }
        ) {
            return Err(InvariantError("function value is not callable".into()));
        }
        for (&argument, &kind) in value.arguments.iter().zip(&target.generic_parameter_kinds) {
            if argument.kind() != kind || program.types.validate_generic_arg(argument).is_err() {
                return Err(InvariantError("invalid function value argument".into()));
            }
        }
    }
    Ok(())
}
