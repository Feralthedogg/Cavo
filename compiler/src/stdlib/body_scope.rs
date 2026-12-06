//! A package may replay the bundled MIR proof if ordinary language semantics
//! cannot depend on the omitted std bodies. Keep all declarations and restrict
//! this path to scalar operations and statically named non-std calls.
use crate::{
    Compilation,
    hir::{self, ExprKind, StmtKind, traits::LanguageItem},
    source::FileId,
    syntax::ast::{self, UnaryOp},
    types::{GenericArg, Ty, TyId},
};
use std::collections::BTreeSet;

/// Reject obvious dependencies before attempting any body checking. The HIR
/// check below remains responsible for resolving implicit and inferred uses.
pub(crate) fn candidate(compilation: &Compilation) -> bool {
    let ast = &compilation.ast;
    let project = |file| !compilation.stdlib_files.contains(&file);
    let is_std = |path: &[ast::Name]| {
        path.first()
            .is_some_and(|name| compilation.symbols.get(name.symbol) == "std")
    };
    ast.items
        .iter()
        .filter(|item| project(item.span.file))
        .all(|item| {
            matches!(&item.kind, ast::ItemKind::Function(function) if !function.constant)
                && item.attributes.iter().all(|attr| {
                    matches!(
                        compilation.symbols.get(attr.name.symbol),
                        "effects" | "bounded" | "nopreempt"
                    )
                })
        })
        && ast
            .types
            .iter()
            .filter(|ty| project(ty.span.file))
            .all(|ty| match &ty.kind {
                ast::TypeKind::Path { path, arguments } => path.len() == 1 && arguments.is_empty(),
                ast::TypeKind::Infer => true,
                _ => false,
            })
        && ast
            .expressions
            .iter()
            .filter(|expr| project(expr.span.file))
            .all(|expr| match &expr.kind {
                ast::ExprKind::Path(path) => !is_std(path),
                ast::ExprKind::Literal(ast::LiteralKind::String | ast::LiteralKind::ByteString)
                | ast::ExprKind::Field { .. }
                | ast::ExprKind::Format(_)
                | ast::ExprKind::Record { .. }
                | ast::ExprKind::Array(_)
                | ast::ExprKind::Repeat { .. }
                | ast::ExprKind::Closure { .. } => false,
                _ => true,
            })
}

pub(crate) fn independent(program: &hir::Program, bundled: &BTreeSet<FileId>) -> bool {
    let scope = Scope { program, bundled };
    program.closures.is_empty()
        && program.tasks.scopes.is_empty()
        && program.implementations.iter().all(|implementation| {
            bundled.contains(&program.definitions[implementation.definition].span.file)
        })
        && program
            .functions
            .iter()
            .all(|function| scope.function(function))
}

struct Scope<'a> {
    program: &'a hir::Program,
    bundled: &'a BTreeSet<FileId>,
}

impl Scope<'_> {
    fn function(&self, function: &hir::Function) -> bool {
        function.clauses.is_empty()
            && function.contract_calls.is_empty()
            && self.scalar(function.result)
            && function.locals.iter().all(|local| self.scalar(local.ty))
            && function.statements.iter().all(|statement| {
                matches!(
                    statement.kind,
                    StmtKind::Declare { .. }
                        | StmtKind::Assign { .. }
                        | StmtKind::Expression(_)
                        | StmtKind::Discard(_)
                        | StmtKind::Return(_)
                        | StmtKind::If { .. }
                        | StmtKind::While { .. }
                        | StmtKind::For { .. }
                        | StmtKind::Block(_)
                        | StmtKind::Break
                        | StmtKind::Continue
                        | StmtKind::Empty
                )
            })
            && function
                .expressions
                .iter()
                .all(|expr| self.expression(function, expr))
    }

    fn expression(&self, function: &hir::Function, expr: &hir::Expr) -> bool {
        if let ExprKind::Definition(definition) = expr.kind {
            let definition = &self.program.definitions[definition];
            return definition.kind == hir::DefinitionKind::Function
                && !self.bundled.contains(&definition.span.file);
        }
        self.scalar(expr.ty)
            && match &expr.kind {
                ExprKind::Local(_)
                | ExprKind::Constant(_)
                | ExprKind::Group(_)
                | ExprKind::IntegerCast(_)
                | ExprKind::Binary { .. }
                | ExprKind::Unary {
                    op:
                        UnaryOp::Negate
                        | UnaryOp::Positive
                        | UnaryOp::Not
                        | UnaryOp::BitNot
                        | UnaryOp::Move,
                    ..
                } => true,
                ExprKind::Call {
                    callee,
                    type_arguments,
                    parameter_types,
                    ..
                } => {
                    matches!(function.expressions[*callee].kind, ExprKind::Definition(_))
                        && parameter_types.iter().all(|&ty| self.scalar(ty))
                        && type_arguments
                            .iter()
                            .all(|&arg| matches!(arg, GenericArg::Type(ty) if self.scalar(ty)))
                }
                _ => false,
            }
    }

    fn scalar(&self, ty: TyId) -> bool {
        match *self.program.types.get(ty) {
            Ty::Void | Ty::Bool | Ty::Char | Ty::Integer { .. } | Ty::Float { .. } => true,
            Ty::Parameter { owner, index } => {
                hir::traits::parameter_has_role(self.program, owner, index, LanguageItem::Copy)
            }
            _ => false,
        }
    }
}
