use super::*;

#[derive(Clone, Copy)]
pub(in crate::hir::traits::select) enum EffectMatch {
    Argument {
        pattern: EffectRowId,
        actual: EffectRowId,
    },
    Callable {
        pattern: TyId,
        actual: TyId,
    },
}

pub(super) fn bindings(
    program: &mut Program,
    owner: DefId,
    known: &[Option<GenericArg>],
    required: &[GenericArg],
    witness: &[GenericArg],
) -> Result<Option<Vec<Option<GenericArg>>>, SelectionError> {
    let mut matcher = Matcher::new(program, owner);
    matcher.inferred.clone_from_slice(known);
    matcher.effect_matches = Some(Vec::new());
    if !matcher.arguments(required, witness, 0)? {
        return Ok(None);
    }
    let mut inferred = matcher.inferred;
    let comparisons = matcher.effect_matches.expect("effect matching was enabled");
    // Learn bare rows from the entire witness before checking unions such as
    // effect(E, panic). The same rule applies inside type and callable arguments.
    let types = &mut program.types;
    for &comparison in &comparisons {
        if !comparison.bind(types, owner, known, &mut inferred) {
            return Ok(None);
        }
    }
    let matches = comparisons
        .into_iter()
        .all(|comparison| comparison.accepts(types, owner, &inferred));
    Ok(matches.then_some(inferred))
}

impl EffectMatch {
    fn bind(
        self,
        types: &mut TypeContext,
        owner: DefId,
        known: &[Option<GenericArg>],
        inferred: &mut [Option<GenericArg>],
    ) -> bool {
        let pattern = match self {
            Self::Argument { pattern, .. } => Some(pattern),
            Self::Callable { pattern, .. } => types.callable_bound(pattern).and_then(|b| b.row),
        };
        let Some(index) = pattern.and_then(|row| effect_parameter(types.effect_row(row), owner))
        else {
            return true;
        };
        let index = index as usize;
        if matches!(self, Self::Callable { .. }) && known[index].is_some() {
            return true;
        }
        let actual = GenericArg::Effect(match self {
            Self::Argument { actual, .. } => actual,
            Self::Callable { actual, .. } => callable_row(types, actual),
        });
        match &mut inferred[index] {
            Some(old) => *old == actual,
            slot @ None => {
                *slot = Some(actual);
                true
            }
        }
    }

    fn accepts(
        self,
        types: &mut TypeContext,
        owner: DefId,
        inferred: &[Option<GenericArg>],
    ) -> bool {
        match self {
            Self::Argument { pattern, actual } => {
                if let Some(index) = effect_parameter(types.effect_row(pattern), owner) {
                    return inferred[index as usize] == Some(GenericArg::Effect(actual));
                }
                let Ok(GenericArg::Effect(expected)) =
                    types.substitute_available_arg(GenericArg::Effect(pattern), owner, inferred)
                else {
                    return false;
                };
                types.resolved_effect_row(expected) == types.resolved_effect_row(actual)
            }
            Self::Callable { pattern, actual } => {
                let Ok(expected) = types.substitute_available_generics(pattern, owner, inferred)
                else {
                    return false;
                };
                let expected = types
                    .callable_bound(expected)
                    .expect("matched callable type");
                let actual = types.callable_bound(actual).expect("matched callable type");
                actual.refines(expected, types)
            }
        }
    }
}

fn callable_row(types: &mut TypeContext, ty: TyId) -> EffectRowId {
    let effects = types.callable_bound(ty).expect("matched callable type");
    if let Some(row) = effects.row {
        return row;
    }
    types.intern_effect_row(EffectRow {
        fixed: effects.upper.clone(),
        ..EffectRow::default()
    })
}
