//! Execution forms representable by the source CFG reporter.
use crate::{
    hir::{self, ExprKind as H, StmtKind as S},
    syntax::ast::{BinaryOp, UnaryOp},
    types::Ty,
};

/// Structured expressions have early exits and arm-specific ownership commits;
/// the legacy expression-atomic CFG cannot represent their effects faithfully.
pub(crate) fn requires_execution_mir(program: &mut hir::Program) -> bool {
    if has_structured_forms(program) {
        return true;
    }
    let iterables: Vec<_> = program
        .functions
        .iter()
        .flat_map(|function| {
            function
                .statements
                .iter()
                .filter_map(|statement| match statement.kind {
                    S::ForIn { iterable, .. } => Some(function.expressions[iterable].ty),
                    _ => None,
                })
        })
        .collect();
    iterables
        .into_iter()
        .any(|ty| !hir::traits::is_copy(program, ty))
}

fn has_structured_forms(program: &hir::Program) -> bool {
    has_callable_contracts(program)
        || program
            .definitions
            .iter()
            .any(|d| d.kind == hir::DefinitionKind::Union)
        || !program.tasks.scopes.is_empty()
        || !program.contracts.predicates.is_empty()
        || !program.contracts.intrinsics.is_empty()
        || program
            .contracts
            .signatures
            .values()
            .any(|function| !function.clauses.is_empty())
        || !program.implementations.is_empty()
        || !program.traits.is_empty()
        || !program.closures.is_empty()
        || program
            .types
            .values()
            .iter()
            .any(|ty| matches!(ty, Ty::Dynamic { .. } | Ty::SymbolicArray { .. }))
        || program.functions.iter().any(|function| {
            function
                .statements
                .iter()
                .any(|statement| matches!(statement.kind, S::Assume(_)))
                || (!function.clauses.is_empty()
                    && program.definitions[function.definition]
                        .const_origin
                        .is_some())
                || has_index_refinements(program, function)
                || function.expressions.iter().any(|expression| {
                    if let H::Unary {
                        op: UnaryOp::Dereference,
                        operand,
                    } = expression.kind
                        && matches!(
                            program.types.get(function.expressions[operand].ty),
                            Ty::Pointer { .. }
                        )
                    {
                        return true;
                    }
                    matches!(
                        expression.kind,
                        H::Match { .. }
                            | H::BlockValue { .. }
                            | H::IsVariant { .. }
                            | H::VariantField { .. }
                            | H::DynCoerce { .. }
                            | H::DynCall { .. }
                            | H::ConstTerm(_)
                            | H::RepeatConst { .. }
                    )
                })
        })
}

fn has_index_refinements(program: &hir::Program, function: &hir::Function) -> bool {
    let usize_type = |ty| {
        matches!(
            program.types.get(ty),
            Ty::Integer {
                signed: false,
                bits: 0
            }
        )
    };
    // Only this case needs the result of an index comparison on a CFG edge.
    let compared = function
        .parameters
        .iter()
        .filter(|&&local| usize_type(function.locals[local].ty))
        .nth(1)
        .is_some()
        && function.expressions.iter().any(|expression| {
            matches!(expression.kind,
                H::Binary {
                    op: BinaryOp::Equal | BinaryOp::NotEqual | BinaryOp::Less | BinaryOp::Greater,
                    left, right,
                } if usize_type(function.expressions[left].ty)
                    && usize_type(function.expressions[right].ty))
        });
    compared
        && function.expressions.iter().any(|expression| {
            matches!(expression.kind, H::Index { index, .. }
            if !matches!(function.expressions[index].kind, H::Constant(_)))
        })
}

fn has_callable_contracts(program: &hir::Program) -> bool {
    if program
        .modular
        .functions
        .keys()
        .any(|&id| crate::modular::usable(program, id))
    {
        return true;
    }
    let top = crate::mir::effects::all_effects();
    // Declaring a foreign row supplies no memory/region summary. Keep its
    // missing-summary behavior rather than treating the row as a certificate.
    program.types.values().iter().any(|ty| {
        matches!(ty,
        Ty::Function { effects, .. } if effects.execution == crate::types::ExecutionClass::Managed
            && (effects.bounded || effects.upper != top))
    })
}
