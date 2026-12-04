//! A checked callable type supplies an upper memory frame even without a known
//! implementation. Unmodeled raw/opaque/owned-task shapes still fail closed.
use super::*;

pub(in crate::mir::borrow) struct Callable {
    pub frame: Frame,
    pub summary: FunctionSummary,
    pub loans: [Vec<LoanId>; 3],
}

impl Callable {
    pub fn build(
        body: &Body,
        exit: &Terminator,
        hir: &hir::Program,
        properties: &Properties,
    ) -> Option<Self> {
        let (parameters, destination) = signature(body, exit)?;
        let raw = |ty| std::ops::Deref::deref(properties).get(ty).raw_pointers;
        if parameters.iter().any(|ty| raw(*ty)) {
            return None;
        }
        let result = body.local(destination.local).ty;
        if !destination.projection.is_empty() || raw(result) {
            return None;
        }
        let (frame, result) = call_frame(body, exit, hir, properties, &parameters, result);
        if !frame.complete
            || frame
                .result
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
        if !covers_return_sources(&frame, &summary) {
            return None;
        }
        Some(Self {
            frame,
            summary,
            loans: Default::default(),
        })
    }
}

fn call_frame(
    body: &Body,
    exit: &Terminator,
    hir: &hir::Program,
    properties: &Properties,
    parameters: &[TyId],
    mut result: TyId,
) -> (Frame, TyId) {
    let mut frame = Frame::signature(parameters, result, hir, properties);
    if let Terminator::Call {
        callee: Operand::Copy(place) | Operand::Move(place),
        ..
    } = exit
        && place.projection.is_empty()
        && let Some(ty) = hir.types.callable(body.local(place.local).ty)
        && let Ty::Function {
            parameters,
            result: output,
            effects,
        } = hir.types.get(ty)
        && !effects.requires_outlives.is_empty()
    {
        frame = Frame::signature(parameters, *output, hir, properties);
        frame.relations.extend(&effects.requires_outlives);
        frame.preconditions.clone_from(&effects.requires_outlives);
        result = *output;
    }
    (frame, result)
}

fn covers_return_sources(frame: &Frame, summary: &FunctionSummary) -> bool {
    let Some(normal) = &summary.normal else {
        return false;
    };
    for requirement in frame
        .result
        .iter()
        .filter(|r| !r.path.contains(&Step::Deref))
    {
        for index in 0..frame.inputs.len() {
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
            // A missing structural mapping is not proof of static storage.
            // Opaque/DST reinterpretations need a richer frame before approval.
            if !mapped {
                return false;
            }
        }
    }
    true
}

fn signature<'a>(body: &Body, exit: &'a Terminator) -> Option<(Vec<TyId>, &'a Place)> {
    match exit {
        Terminator::Call {
            callee: Operand::Copy(_) | Operand::Move(_),
            parameter_types,
            destination,
            ..
        } => Some((parameter_types.clone(), destination)),
        Terminator::DynCall {
            receiver: Operand::Copy(place) | Operand::Move(place),
            parameter_types,
            destination,
            ..
        } if place.projection.is_empty() => {
            let mut parameters = vec![body.local(place.local).ty];
            parameters.extend(parameter_types);
            Some((parameters, destination))
        }
        _ => None,
    }
}
