use super::*;
use crate::types::GenericArg;

#[derive(Default)]
pub(super) struct Signatures {
    direct: HashMap<hir::DefId, HashMap<Vec<GenericArg>, TyId>>,
    dynamic: HashMap<(TyId, hir::DefId), TyId>,
}

pub(super) fn direct_calls(body: &Body) -> impl Iterator<Item = (hir::DefId, &[GenericArg])> {
    body.blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Call {
                callee: Operand::Function { definition, .. },
                type_arguments,
                ..
            }
            | Terminator::Spawn {
                callee: Operand::Function { definition, .. },
                type_arguments,
                ..
            } => Some((*definition, type_arguments.as_slice())),
            _ => None,
        })
}

fn unique_calls(mir: &Program) -> HashSet<(hir::DefId, &[GenericArg])> {
    mir.functions.iter().flat_map(direct_calls).collect()
}

impl Signatures {
    pub fn same_dynamic(&self, current: &Self) -> bool {
        self.dynamic == current.dynamic
    }

    pub fn same_direct(&self, current: &Self, body: &Body) -> bool {
        direct_calls(body).all(|(definition, arguments)| {
            self.direct(definition, arguments) == current.direct(definition, arguments)
        })
    }

    pub fn matches_calls(&self, mir: &Program) -> bool {
        let current = unique_calls(mir);
        current.len() == self.direct.values().map(HashMap::len).sum::<usize>()
            && current
                .into_iter()
                .all(|(definition, arguments)| self.direct(definition, arguments).is_some())
    }

    pub fn prepare(mir: &Program, hir: &mut hir::Program) -> Result<Self, InvariantError> {
        let mut result = Self::default();
        // Call signatures can intern types, constants and effects. Prepare
        // distinct instances in the same order regardless of call locations.
        let mut calls: Vec<_> = unique_calls(mir).into_iter().collect();
        calls.sort_unstable();
        for (definition, arguments) in calls {
            let ty = instantiate(hir, definition, arguments)?;
            prepare_call_row(hir, definition, arguments)?;
            result
                .direct
                .entry(definition)
                .or_default()
                .insert(arguments.to_vec(), ty);
        }
        result.prepare_dynamic_types(hir)?;
        Ok(result)
    }

    fn prepare_dynamic_types(&mut self, hir: &mut hir::Program) -> Result<(), InvariantError> {
        let dynamic_types: Vec<_> = hir
            .types
            .interned_types()
            .filter_map(|(id, ty)| {
                if let Ty::Dynamic {
                    trait_definition,
                    arguments,
                } = ty
                {
                    Some((
                        id,
                        hir::traits::TraitRef {
                            definition: *trait_definition,
                            arguments: arguments.clone(),
                        },
                    ))
                } else {
                    None
                }
            })
            .collect();
        for (ty, principal) in dynamic_types {
            self.prepare_dynamic(hir, ty, &principal)?;
        }
        Ok(())
    }

    fn prepare_dynamic(
        &mut self,
        hir: &mut hir::Program,
        ty: TyId,
        principal: &hir::traits::TraitRef,
    ) -> Result<(), InvariantError> {
        let traits = hir::traits::supertraits(hir, principal)
            .map_err(|error| InvariantError::new(error.to_string()))?;
        for trait_ref in traits {
            let methods = hir
                .traits
                .iter()
                .find(|item| item.definition == trait_ref.definition)
                .ok_or_else(|| InvariantError::new("dynamic type has no trait metadata".into()))?
                .methods
                .clone();
            for method in methods {
                let mut arguments = vec![GenericArg::Type(ty)];
                arguments.extend(&trait_ref.arguments);
                let kinds = hir.definitions[method.definition]
                    .generic_parameter_kinds
                    .clone();
                for kind in &kinds[arguments.len().min(kinds.len())..] {
                    require(
                        *kind == crate::types::GenericParamKind::Lifetime,
                        "dynamic method has unresolved generic arguments",
                    )?;
                    arguments.push(GenericArg::Lifetime(hir.types.fresh_region()));
                }
                let signature = instantiate(hir, method.definition, &arguments)?;
                self.dynamic.insert((ty, method.definition), signature);
            }
        }
        Ok(())
    }

    pub fn direct(&self, definition: hir::DefId, arguments: &[GenericArg]) -> Option<TyId> {
        self.direct.get(&definition)?.get(arguments).copied()
    }
    pub fn dynamic(&self, ty: TyId, method: hir::DefId) -> Option<TyId> {
        self.dynamic.get(&(ty, method)).copied()
    }
}

fn instantiate(
    hir: &mut hir::Program,
    definition: hir::DefId,
    arguments: &[GenericArg],
) -> Result<TyId, InvariantError> {
    let item = hir
        .definitions
        .get(definition.0 as usize)
        .ok_or_else(|| InvariantError::new("invalid call definition".into()))?;
    require(
        item.generic_parameter_kinds.len() == arguments.len(),
        "call generic argument count mismatch",
    )?;
    for (&argument, &kind) in arguments.iter().zip(&item.generic_parameter_kinds) {
        require(
            argument.kind() == kind,
            "call generic argument kind mismatch",
        )?;
        hir.types
            .validate_generic_arg(argument)
            .map_err(|error| InvariantError::new(error.to_string()))?;
    }
    // Verification must not manufacture fresh caller regions on every replay.
    // The call carries its resolved lifetime arguments; substitute those and
    // retain the declaration's own closed callable binders.
    let signature = hir
        .types
        .substitute_generics(item.ty, definition, arguments)
        .map_err(|error| InvariantError::new(error.to_string()))?;
    let signature =
        crate::ctfe::normalize_type_constants(hir, signature, crate::ctfe::Limits::default())
            .map_err(|error| InvariantError::new(error.to_string()))?;
    Ok(hir.types.callable(signature).unwrap_or(signature))
}

fn prepare_call_row(
    hir: &mut hir::Program,
    definition: hir::DefId,
    arguments: &[GenericArg],
) -> Result<(), InvariantError> {
    if let Some(row) = hir
        .modular
        .functions
        .get(&definition)
        .and_then(|contract| contract.row)
        && hir
            .types
            .effect_row_instance(row, definition, arguments)
            .is_none()
    {
        // Bind the exact arguments on a direct MIR call. Dynamic signature
        // validation uses fresh regions and must not cache its temporary keys.
        hir.types
            .substitute_effect_row(row, definition, arguments)
            .map_err(|error| InvariantError::new(error.to_string()))?;
    }
    Ok(())
}

impl Verifier<'_> {
    pub(super) fn call_structure(&self, terminator: &Terminator) -> Result<(), InvariantError> {
        let Terminator::Call {
            callee,
            type_arguments,
            arguments,
            parameter_types,
            destination,
            normal,
            panic,
            cancel,
        } = terminator
        else {
            return fail("expected a call terminator");
        };
        self.intrinsic_payload(callee, parameter_types, destination)?;
        let callee_ty = self.operand(callee)?;
        let signature = if let Operand::Function { definition, .. } = callee {
            self.signatures
                .direct(*definition, type_arguments)
                .ok_or_else(|| InvariantError::new("missing instantiated call signature".into()))?
        } else {
            require(
                type_arguments.is_empty(),
                "indirect call has generic arguments",
            )?;
            match self.ty(callee_ty)? {
                Ty::ForAll { inner, .. } => *inner,
                _ => callee_ty,
            }
        };
        if matches!(callee, Operand::Function { definition, .. } if self.program.definitions[*definition].c_variadic)
        {
            self.variadic_arguments(signature, arguments, parameter_types, destination)?;
        } else {
            self.check_arguments(signature, arguments, parameter_types, destination)?;
        }
        self.block(*normal)?;
        self.abnormal_target(*panic, ExitKind::Panic)?;
        self.abnormal_target(*cancel, ExitKind::Cancel)
    }

    fn intrinsic_payload(
        &self,
        callee: &Operand,
        parameters: &[TyId],
        destination: &Place,
    ) -> Result<(), InvariantError> {
        let Operand::Function { definition, .. } = callee else {
            return Ok(());
        };
        let Some(&role) = self.program.contracts.intrinsics.get(definition) else {
            return Ok(());
        };
        let (payload, message) = if crate::cell::intrinsic(role) {
            (
                crate::cell::payload(self.program, role, parameters, self.place(destination)?),
                "Cell operations require a Copy payload",
            )
        } else if role == crate::contracts::Intrinsic::LocalGet {
            (
                crate::vector::option_value(self.program, self.place(destination)?),
                "task-local snapshots require Copy",
            )
        } else {
            return Ok(());
        };
        let payload = payload
            .ok_or_else(|| InvariantError::new("intrinsic Copy payload is missing".into()))?;
        require(self.properties.get(payload).copy, message)
    }

    pub(super) fn dynamic_structure(&self, terminator: &Terminator) -> Result<(), InvariantError> {
        let Terminator::DynCall {
            receiver,
            trait_method,
            arguments,
            parameter_types,
            destination,
            normal,
            panic,
            cancel,
        } = terminator
        else {
            return fail("expected a dynamic call terminator");
        };
        let receiver_ty = self.operand(receiver)?;
        let Ty::Reference { inner, .. } = self.ty(receiver_ty)? else {
            return fail("dynamic receiver is not a reference");
        };
        let signature = self
            .signatures
            .dynamic(*inner, *trait_method)
            .ok_or_else(|| {
                InvariantError::new("method is not present in the dynamic trait".into())
            })?;
        let Ty::Function {
            parameters, result, ..
        } = self.ty(signature)?
        else {
            return fail("dynamic method is not callable");
        };
        let (self_ty, rest) = parameters
            .split_first()
            .ok_or_else(|| InvariantError::new("dynamic method has no receiver".into()))?;
        self.compatible(receiver_ty, *self_ty)?;
        self.argument_types(rest, arguments, parameter_types)?;
        self.compatible(self.place(destination)?, *result)?;
        self.block(*normal)?;
        self.abnormal_target(*panic, ExitKind::Panic)?;
        self.abnormal_target(*cancel, ExitKind::Cancel)
    }

    fn check_arguments(
        &self,
        signature: TyId,
        arguments: &[Operand],
        supplied: &[TyId],
        destination: &Place,
    ) -> Result<(), InvariantError> {
        let Ty::Function {
            parameters, result, ..
        } = self.ty(signature)?
        else {
            return fail("call operand is not callable");
        };
        self.argument_types(parameters, arguments, supplied)?;
        self.compatible(self.value_place(destination)?, *result)
    }

    fn variadic_arguments(
        &self,
        signature: TyId,
        arguments: &[Operand],
        supplied: &[TyId],
        destination: &Place,
    ) -> Result<(), InvariantError> {
        let Ty::Function {
            parameters, result, ..
        } = self.ty(signature)?
        else {
            return fail("variadic operand is not callable");
        };
        require(
            arguments.len() >= parameters.len() && supplied.len() == arguments.len(),
            "variadic call argument count mismatch",
        )?;
        self.argument_types(
            parameters,
            &arguments[..parameters.len()],
            &supplied[..parameters.len()],
        )?;
        for (argument, &ty) in arguments[parameters.len()..]
            .iter()
            .zip(&supplied[parameters.len()..])
        {
            self.compatible(self.operand(argument)?, ty)?;
            require(
                matches!(
                    self.ty(ty)?,
                    Ty::Bool | Ty::Integer { .. } | Ty::Float { bits: 32 | 64 }
                ),
                "unqualified C variadic argument type",
            )?;
        }
        self.compatible(self.value_place(destination)?, *result)
    }

    fn argument_types(
        &self,
        expected: &[TyId],
        arguments: &[Operand],
        supplied: &[TyId],
    ) -> Result<(), InvariantError> {
        require(
            expected.len() == arguments.len() && supplied.len() == arguments.len(),
            "call argument count mismatch",
        )?;
        for ((argument, supplied), expected) in arguments.iter().zip(supplied).zip(expected) {
            self.compatible(self.operand(argument)?, *supplied)?;
            self.compatible(*supplied, *expected)?;
        }
        Ok(())
    }
}
