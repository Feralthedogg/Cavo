//! Checked signature bounds. A schema is a static call contract, never a cast
//! from an arbitrary value to a function pointer. Mono resolves it again.
use super::*;
use crate::types::{CallableEffects, Ty};
use traits::{MethodSelection, SelectionError};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bound {
    pub owner: DefId,
    pub definition: DefId,
    pub source_subject: TyId,
    pub subject: TyId,
    pub signature: TyId,
    pub open_signature: TyId,
    pub kind: ClosureKind,
}

pub(crate) enum Target {
    Pointer {
        ty: TyId,
        references: usize,
    },
    Method {
        selection: MethodSelection,
        environment: TyId,
        kind: ClosureKind,
        references: usize,
    },
}
pub(crate) struct Description {
    pub signature: TyId,
    pub target: Target,
}

pub(crate) fn schemas(program: &Program, owner: DefId) -> Vec<Bound> {
    program
        .modular
        .callable_owners
        .get(&owner)
        .into_iter()
        .flatten()
        .filter_map(|id| program.modular.callables.get(id))
        .cloned()
        .collect()
}

pub(crate) fn inference_signature(
    program: &mut Program,
    ty: TyId,
    kind: ClosureKind,
) -> Result<TyId, SelectionError> {
    if let Some(signature) = assumed_signature(program, ty, kind)? {
        return Ok(signature);
    }
    describe(program, ty, kind).map(|description| description.signature)
}

pub(crate) fn check_bound(
    program: &mut Program,
    bound: &Bound,
    arguments: &[GenericArg],
) -> Result<Option<MethodSelection>, SelectionError> {
    let subject = program
        .types
        .substitute_generics(bound.subject, bound.definition, arguments)
        .map_err(error)?;
    let expected = program
        .types
        .substitute_generics(bound.signature, bound.definition, arguments)
        .map_err(error)?;
    let (actual, target) = if let Some(signature) = assumed_signature(program, subject, bound.kind)?
    {
        (signature, None)
    } else {
        let description = describe(program, subject, bound.kind)?;
        (description.signature, Some(description.target))
    };
    if !program.types.compatible(actual, expected) {
        return Err(error(
            "callable bound signature, effects, boundedness or lifetime preconditions are not satisfied",
        ));
    }
    Ok(match target {
        Some(Target::Method { selection, .. }) => Some(selection),
        _ => None,
    })
}

fn assumed_signature(
    program: &mut Program,
    subject: TyId,
    kind: ClosureKind,
) -> Result<Option<TyId>, SelectionError> {
    let owners = traits::parameter_owners(&program.types, subject)
        .ok_or_else(|| error("callable bound traversal limit exceeded"))?;
    let candidates: Vec<_> = owners
        .into_iter()
        .flat_map(|owner| schemas(program, owner))
        .filter(|bound| bound.source_subject == subject && bound.kind.supports(kind))
        .collect();
    if let Some(bound) = strongest(program, candidates)? {
        let arguments = program.types.generic_arguments(bound.owner);
        let signature = program
            .types
            .substitute_generics(bound.signature, bound.definition, &arguments)
            .map_err(error)?;
        let signature = if kind == ClosureKind::FnOnce && bound.kind != kind {
            consuming_signature(program, signature, subject)?
        } else {
            signature
        };
        return Ok(Some(signature));
    }
    Ok(None)
}

pub(crate) fn strongest(
    program: &mut Program,
    candidates: Vec<Bound>,
) -> Result<Option<Bound>, SelectionError> {
    let mut signatures = Vec::new();
    for bound in &candidates {
        let arguments = program.types.generic_arguments(bound.owner);
        signatures.push(
            program
                .types
                .substitute_generics(bound.signature, bound.definition, &arguments)
                .map_err(error)?,
        );
    }
    for (index, bound) in candidates.iter().enumerate() {
        if candidates.iter().enumerate().all(|(other, candidate)| {
            bound.kind.supports(candidate.kind)
                && program
                    .types
                    .compatible(signatures[index], signatures[other])
        }) {
            return Ok(Some(bound.clone()));
        }
    }
    if candidates.is_empty() {
        Ok(None)
    } else {
        Err(error(
            "callable bounds have incomparable signatures; provide one unambiguous callable contract",
        ))
    }
}

fn consuming_signature(
    program: &mut Program,
    signature: TyId,
    subject: TyId,
) -> Result<TyId, SelectionError> {
    if traits::is_copy(program, subject) {
        return Ok(signature);
    }
    let ty = program
        .types
        .callable(signature)
        .ok_or_else(|| error("callable signature is not a function"))?;
    let Ty::Function {
        parameters,
        result,
        mut effects,
    } = program.types.get(ty).clone()
    else {
        unreachable!();
    };
    let mut row = effects
        .row
        .map(|id| program.types.effect_row(id).clone())
        .unwrap_or_else(|| crate::types::EffectRow {
            fixed: effects.upper.clone(),
            ..Default::default()
        });
    row.terms.insert(crate::types::EffectTerm::Drop(subject));
    effects.row = Some(program.types.intern_effect_row(row));
    effects.upper.extend([
        crate::mir::effects::Effect::MemoryWrite,
        crate::mir::effects::Effect::MemoryFree,
        crate::mir::effects::Effect::Ffi,
    ]);
    let inner = program.types.intern(Ty::Function {
        parameters,
        result,
        effects,
    });
    Ok(
        if let Ty::ForAll { parameters, .. } = program.types.get(signature) {
            let parameters = *parameters;
            program.types.intern(Ty::ForAll { parameters, inner })
        } else {
            inner
        },
    )
}

pub(crate) fn describe(
    program: &mut Program,
    ty: TyId,
    requested: ClosureKind,
) -> Result<Description, SelectionError> {
    let mut environment = ty;
    let mut references = 0usize;
    let mut writable = true;
    while let Ty::Reference { inner, mutable, .. } = program.types.get(environment) {
        if references == 128 {
            return Err(error("callable reference nesting exceeds its limit"));
        }
        references += 1;
        writable &= *mutable;
        environment = *inner;
    }
    if program.types.callable(environment).is_some() {
        return Ok(Description {
            signature: environment,
            target: Target::Pointer {
                ty: environment,
                references,
            },
        });
    }
    let callable = closure_target(program, environment, requested, references, writable)
        .or_else(|| nominal_target(program, environment, requested, references, writable));
    let (selection, kind) = callable.ok_or_else(|| {
        error("value does not provide the required Fn, FnMut or FnOnce receiver permission")
    })?;
    let signature = method_signature(program, &selection)?;
    Ok(Description {
        signature,
        target: Target::Method {
            selection,
            environment,
            kind,
            references,
        },
    })
}

fn closure_target(
    program: &Program,
    environment: TyId,
    requested: ClosureKind,
    references: usize,
    writable: bool,
) -> Option<(MethodSelection, ClosureKind)> {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(environment)
    else {
        return None;
    };
    let closure = program
        .closures
        .iter()
        .find(|closure| closure.environment == *definition)?;
    let kind = target_kind(closure.kind, requested, references, writable)?;
    let definition = if closure.kind == kind {
        closure.function
    } else {
        closure.adapters.iter().find(|(found, _)| *found == kind)?.1
    };
    Some((
        MethodSelection {
            definition,
            type_arguments: arguments.clone(),
        },
        kind,
    ))
}

fn target_kind(
    actual: ClosureKind,
    requested: ClosureKind,
    references: usize,
    writable: bool,
) -> Option<ClosureKind> {
    if references == 0 {
        return actual.supports(requested).then_some(requested);
    }
    match actual {
        ClosureKind::Fn => Some(ClosureKind::Fn),
        ClosureKind::FnMut if writable && requested != ClosureKind::Fn => Some(ClosureKind::FnMut),
        _ => None,
    }
}

fn nominal_target(
    program: &Program,
    environment: TyId,
    requested: ClosureKind,
    references: usize,
    writable: bool,
) -> Option<(MethodSelection, ClosureKind)> {
    for implementation in &program.implementations {
        if implementation.negative {
            continue;
        }
        let Some(reference) = implementation.trait_ref.as_ref() else {
            continue;
        };
        let trait_ = program
            .traits
            .iter()
            .find(|item| item.definition == reference.definition)?;
        let kind = match trait_.language_item {
            Some(traits::LanguageItem::Fn) => ClosureKind::Fn,
            Some(traits::LanguageItem::FnMut) => ClosureKind::FnMut,
            Some(traits::LanguageItem::FnOnce) => ClosureKind::FnOnce,
            _ => continue,
        };
        if target_kind(kind, requested, references, writable) != Some(kind) {
            continue;
        }
        let mut matcher = traits::Matcher::new(program, implementation.definition);
        if !matcher.ty(implementation.target, environment, 0).ok()? {
            continue;
        }
        let Some(arguments) = matcher.complete() else {
            continue;
        };
        let method = implementation.methods.first()?.implementation;
        return Some((
            MethodSelection {
                definition: method,
                type_arguments: arguments,
            },
            kind,
        ));
    }
    None
}

fn method_signature(
    program: &mut Program,
    selected: &MethodSelection,
) -> Result<TyId, SelectionError> {
    if super::function_values::has_required_contract(program, selected.definition) {
        return Err(error(
            "callable preconditions require a direct checked call or an adapter",
        ));
    }
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program
        .types
        .get(program.definitions[selected.definition].ty)
        .clone()
    else {
        return Err(error("callable method is not a function"));
    };
    let tail = program.types.intern(Ty::Function {
        parameters: parameters.into_iter().skip(1).collect(),
        result,
        effects,
    });
    // Close only call-owned anonymous regions before inserting capture types;
    // a captured region must never become an arbitrary or static lifetime.
    let tail = program
        .types
        .close_callable_elision(tail)
        .ok_or_else(|| error("callable lifetime binder exceeds its limit"))?;
    program
        .types
        .substitute_generics(tail, selected.definition, &selected.type_arguments)
        .map_err(error)
}

pub(crate) fn validate(program: &Program) -> Result<(), InvariantError> {
    let mut indexed = std::collections::BTreeSet::new();
    for (&owner, ids) in &program.modular.callable_owners {
        for id in ids {
            if !indexed.insert(*id)
                || program
                    .modular
                    .callables
                    .get(id)
                    .is_none_or(|bound| bound.owner != owner || bound.definition != *id)
            {
                return Err(InvariantError("invalid callable owner index".into()));
            }
        }
    }
    if indexed.len() != program.modular.callables.len() {
        return Err(InvariantError(
            "callable schema is missing its owner index".into(),
        ));
    }
    for bound in program.modular.callables.values() {
        validate_schema(program, bound)?;
    }
    Ok(())
}

fn validate_schema(program: &Program, bound: &Bound) -> Result<(), InvariantError> {
    let item = schema_declaration(program, bound)?;
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(item.ty)
    else {
        return Err(InvariantError(
            "callable schema has no function signature".into(),
        ));
    };
    let Ty::Function {
        parameters: args,
        result: output,
        effects: operation,
    } = program.types.get(bound.open_signature)
    else {
        return Err(InvariantError("invalid open callable signature".into()));
    };
    let receiver = parameters
        .first()
        .copied()
        .ok_or_else(|| InvariantError("callable schema lacks a receiver".into()))?;
    let receiver_valid = match bound.kind {
        ClosureKind::FnOnce => receiver == bound.subject,
        kind => {
            matches!(program.types.get(receiver),Ty::Reference { inner,mutable,.. } if *inner==bound.subject && *mutable==(kind==ClosureKind::FnMut))
        }
    };
    if !program
        .types
        .compatible(bound.signature, bound.open_signature)
        || !receiver_valid
        || parameters[1..] != *args
        || result != output
        || effects.bounded != operation.bounded
        || !schema_effects(program, effects, operation)
    {
        return Err(InvariantError(
            "callable schema does not retain its signature and receiver contract".into(),
        ));
    }
    Ok(())
}

fn schema_declaration<'a>(
    program: &'a Program,
    bound: &Bound,
) -> Result<&'a Definition, InvariantError> {
    if [
        bound.subject,
        bound.source_subject,
        bound.signature,
        bound.open_signature,
    ]
    .iter()
    .any(|ty| *ty == TyId::ERROR || ty.0 as usize >= program.types.values().len())
    {
        return Err(InvariantError("invalid callable schema type".into()));
    }
    let item = program
        .definitions
        .get(bound.definition.0 as usize)
        .ok_or_else(|| InvariantError("invalid callable schema definition".into()))?;
    if bound.owner >= bound.definition || item.kind != DefinitionKind::Function {
        return Err(InvariantError(
            "callable schema has a cyclic or invalid owner".into(),
        ));
    }
    Ok(item)
}

fn schema_effects(
    program: &Program,
    actual: &CallableEffects,
    operation: &CallableEffects,
) -> bool {
    let extra = [
        crate::mir::effects::Effect::Poll,
        crate::mir::effects::Effect::Cancel,
    ];
    let mut upper = operation.upper.clone();
    if !operation.bounded && operation.row.is_none() {
        upper.extend(extra);
    }
    let row_valid = match (actual.row, operation.row) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            let mut expected = program.types.effect_row(b).clone();
            if !operation.bounded {
                expected.fixed.extend(extra);
            }
            *program.types.effect_row(a) == expected
        }
        _ => false,
    };
    actual.execution == operation.execution
        && actual.requires_outlives == operation.requires_outlives
        && actual.upper == upper
        && row_valid
}

fn error(message: impl ToString) -> SelectionError {
    SelectionError(message.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn program() -> Program {
        let mut compilation = crate::Compilation::default();
        let file = compilation
            .sources
            .add(
                "schema.cavo",
                "void apply<F: Fn() -> void @effects()>(F op) { op(); }".into(),
            )
            .unwrap();
        compilation.parse(file);
        let program = compilation.check_types().expect("valid callable bound");
        assert!(program.validate().is_ok());
        program
    }

    #[test]
    fn a_schema_cannot_accept_wider_effects_than_its_call_contract() {
        let mut program = program();
        let bad = program.types.intern(Ty::Function {
            parameters: Vec::new(),
            result: TyId::VOID,
            effects: CallableEffects::default(),
        });
        program
            .modular
            .callables
            .values_mut()
            .next()
            .unwrap()
            .signature = bad;
        assert!(program.validate().is_err());
    }

    #[test]
    fn a_missing_owner_index_is_invalid_ir_instead_of_an_absent_obligation() {
        let mut program = program();
        program.modular.callable_owners.clear();
        assert!(program.validate().is_err());
    }
}
