//! A checked callable type supplies an upper memory frame even without a known
//! implementation. Unmodeled raw/opaque/owned-task shapes still fail closed.
use super::*;
use crate::types::GenericArg;

pub(in crate::mir::borrow) struct Callable {
    pub frame: Frame,
    pub summary: FunctionSummary,
    pub loans: [Vec<LoanId>; 3],
    pub direct: bool,
}

impl Callable {
    pub fn build(
        body: &Body,
        exit: &Terminator,
        hir: &hir::Program,
        properties: &Structural,
    ) -> Option<Self> {
        let (parameters, result) = signature(body, exit)?;
        if matches!(exit, Terminator::Spawn { .. }) && !properties.carries_origins(result) {
            return None;
        }
        let raw = |ty| properties.raw_pointers(ty);
        if parameters.iter().any(|ty| raw(*ty)) || raw(result) {
            return None;
        }
        let (frame, result) = call_frame(body, exit, hir, properties, &parameters, result)?;
        if !frame.is_complete()
            || frame
                .result
                .paths
                .iter()
                .any(|r| r.kind == RequirementKind::TaskScope)
            || frame
                .inputs
                .iter()
                .any(|i| crate::tasks::task_arguments(hir, i.ty).is_some())
        {
            return None;
        }
        let contract = crate::modular::Contract::conservative(body.block(body.entry).span);
        let summary = declarations::from_signature(
            body.definition,
            &contract,
            &frame,
            result,
            hir,
            properties,
        )?;
        if !covers_return_sources(&frame, &summary, hir, properties) {
            return None;
        }
        Some(Self {
            frame,
            summary,
            loans: Default::default(),
            direct: false,
        })
    }

    pub fn declared_instance(
        body: &Body,
        exit: &Terminator,
        hir: &hir::Program,
        properties: &Structural,
        summaries: &Summaries,
    ) -> Option<Self> {
        let Terminator::Call {
            callee: Operand::Function { definition, .. },
            type_arguments,
            parameter_types,
            destination,
            ..
        } = exit
        else {
            return None;
        };
        let index = definition.0 as usize;
        let declared = summaries.declared[index].as_ref()?;
        if declared.complete
            || summaries.requires_body_outcomes(*definition)
            || hir.contracts.intrinsics.contains_key(definition)
            || !destination.projection.is_empty()
            || !type_arguments
                .iter()
                .any(|argument| argument.ty().is_some())
        {
            return None;
        }
        let contract = hir.modular.functions.get(definition)?;
        let result = body.local(destination.local).ty;
        let mut frame = Frame::signature(parameter_types, result, hir, properties);
        // The concrete shape can close a missing part of the frame. Lifetime
        // binders still come from the declaration, including distinct binders
        // that happen to use the same region at this call.
        if !frame.covers_contract(contract)
            || !bind_instance(
                &mut frame,
                summaries.frames[index].as_ref()?,
                type_arguments,
                result,
                hir,
                properties,
            )
        {
            return None;
        }
        let summary =
            declarations::from_signature(*definition, contract, &frame, result, hir, properties)?;
        if contract.returns.is_none() && !covers_return_sources(&frame, &summary, hir, properties) {
            return None;
        }
        Some(Self {
            frame,
            summary,
            loans: Default::default(),
            direct: true,
        })
    }
}

fn bind_instance(
    frame: &mut Frame,
    declaration: &Frame,
    arguments: &[GenericArg],
    result: TyId,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    let mut types = arguments.iter().copied().filter_map(GenericArg::ty);
    if types.clone().all(|ty| !properties.carries_origins(ty)) {
        return frame.retain_declaration_regions(declaration);
    }
    // Newly revealed views can use the concrete frame when there are no
    // declaration binders to remap or returned capabilities to trace. The
    // declared summary still models writes through each mutable view, whose
    // pointee must be unable to store origins.
    declaration.inputs.is_empty()
        && declaration.preconditions.is_empty()
        && declaration.result.paths.is_empty()
        && !properties.carries_origins(result)
        && types.all(|ty| !properties.raw_pointers(ty))
        && frame.inputs.iter().all(|input| {
            matches!(hir.types.get(input.ty), Ty::Reference { inner, .. }
                if !properties.carries_origins(*inner))
        })
}

fn call_frame(
    body: &Body,
    exit: &Terminator,
    hir: &hir::Program,
    properties: &Structural,
    parameters: &[TyId],
    result: TyId,
) -> Option<(Frame, TyId)> {
    let bound = match exit {
        Terminator::Call {
            callee: Operand::Copy(place) | Operand::Move(place),
            ..
        }
        | Terminator::Spawn {
            callee: Operand::Copy(place) | Operand::Move(place),
            ..
        } => {
            let ty = drops::place_type(body, place, hir, properties)?;
            Some(hir.types.get(hir.types.callable(ty)?))
        }
        _ => None,
    };
    let Some(Ty::Function {
        parameters: inputs,
        result: output,
        effects,
    }) = bound
    else {
        return Some((
            Frame::signature(parameters, result, hir, properties),
            result,
        ));
    };
    if effects.requires_outlives.is_empty() {
        return Some((
            Frame::signature(parameters, result, hir, properties),
            result,
        ));
    }
    let mut frame = Frame::signature(inputs, *output, hir, properties);
    frame.relations.extend(&effects.requires_outlives);
    frame.preconditions.clone_from(&effects.requires_outlives);
    Some((frame, *output))
}

fn covers_return_sources(
    frame: &Frame,
    summary: &FunctionSummary,
    hir: &hir::Program,
    properties: &Structural,
) -> bool {
    let Some(normal) = &summary.normal else {
        return false;
    };
    for requirement in frame
        .result
        .paths
        .iter()
        .filter(|r| !r.path.contains(&Step::Deref))
    {
        let mut mapped_input = false;
        let mut disjoint_input = false;
        for (index, input) in frame.inputs.iter().enumerate() {
            if !frame.outlives(index as u32, requirement.region) {
                continue;
            }
            if requirement.mutable && external::writable(index as u32, frame).is_none() {
                continue;
            }
            let mapped = normal
                .returned
                .fields
                .get(&requirement.path)
                .is_some_and(|origins| {
                    origins.iter().any(|origin| match origin {
                        Origin::Input(input) => *input as usize == index,
                        Origin::Fresh(fresh) => normal.loans[*fresh as usize]
                            .targets
                            .iter()
                            .any(|target| target.input as usize == index),
                        Origin::Static => false,
                    })
                });
            if mapped {
                mapped_input = true;
            } else if declarations::disjoint_return_source(input, requirement, hir, properties) {
                disjoint_input = true;
            } else {
                return false;
            }
        }
        // Require a modeled input when a result's lifetime depends on input
        // storage. Keep unrepresented views opaque even with a static origin.
        if disjoint_input && !mapped_input {
            return false;
        }
    }
    true
}

fn signature(body: &Body, exit: &Terminator) -> Option<(Vec<TyId>, TyId)> {
    match exit {
        Terminator::Call {
            callee: Operand::Copy(_) | Operand::Move(_),
            parameter_types,
            destination,
            ..
        } if destination.projection.is_empty() => {
            Some((parameter_types.clone(), body.local(destination.local).ty))
        }
        Terminator::Spawn {
            callee: Operand::Copy(_) | Operand::Move(_),
            parameter_types,
            child_result,
            ..
        } => Some((parameter_types.clone(), *child_result)),
        Terminator::DynCall {
            receiver: Operand::Copy(place) | Operand::Move(place),
            parameter_types,
            destination,
            ..
        } if place.projection.is_empty() && destination.projection.is_empty() => {
            let mut parameters = vec![body.local(place.local).ty];
            parameters.extend(parameter_types);
            Some((parameters, body.local(destination.local).ty))
        }
        _ => None,
    }
}
