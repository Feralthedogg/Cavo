pub(super) use crate::hir::regions::{Signature, SignatureProblem, signature};
use crate::{
    diagnostic::{Diagnostic, report},
    hir::{self, properties::Structural, regions::RegionContract},
    types::Ty,
};

pub(super) fn contracts(
    program: &hir::Program,
    properties: &Structural,
    bodies: &[bool],
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<Option<RegionContract>> {
    program
        .definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| {
            if definition.kind != hir::DefinitionKind::Function {
                return None;
            }
            let Ty::Function {
                parameters, result, ..
            } = program.types.get(definition.ty)
            else {
                return None;
            };
            let (contract, problem) = signature(
                Signature {
                    definition: hir::DefId(index as u32),
                    parameters,
                    result: *result,
                    span: definition.span,
                    has_body: bodies[index],
                },
                program,
                properties,
            );
            if let Some(problem) = problem {
                report(diagnostics, problem.diagnostic());
            }
            Some(contract)
        })
        .collect()
}
