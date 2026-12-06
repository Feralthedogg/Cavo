use super::{
    build::Builder,
    data::{Data, Payload, Shape},
    *,
};

pub(super) fn expand(
    ast: &mut Ast,
    symbols: &mut Interner,
    id: ItemId,
    origin: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<ItemId> {
    let mut data = Data::describe(ast, id, origin, diagnostics)?;
    let mut b = Builder {
        ast,
        symbols,
        origin,
    };
    let trait_type = b.path_type(&["std", "prelude", "PartialEq"], Vec::new());
    data.constrain_fields(trait_type, origin);
    let methods = vec![method(&mut b, &data)];
    let target = b.target(data.name, &data.generics);
    Some(b.implementation(data.generics, target, trait_type, methods, data.predicates))
}

fn method(b: &mut Builder<'_>, data: &Data) -> ItemId {
    let ty = b.path_type(&["Self"], Vec::new());
    let reference = b.reference(ty, false);
    let parameters = vec![
        Parameter {
            name: b.name("self"),
            ty: reference,
            moved: false,
        },
        Parameter {
            name: b.name("__cavo_other"),
            ty: reference,
            moved: false,
        },
    ];
    let value = match &data.shape {
        Shape::Record(fields) => record(b, fields),
        Shape::Enum(variants) => enumeration(b, data.name, variants),
    };
    let returned = b.ast.add_stmt(StmtKind::Return(Some(value)), b.origin);
    let result = b.path_type(&["bool"], Vec::new());
    let name = b.name("eq");
    b.ast.add_item(Item {
        name: Some(name),
        visibility: Visibility::Private,
        attributes: Vec::new(),
        where_clause: Vec::new(),
        span: b.origin,
        kind: ItemKind::Function(Function {
            constant: false,
            generics: Vec::new(),
            parameters,
            result,
            clauses: Vec::new(),
            variadic: false,
            body: Some(Block {
                statements: vec![returned],
                span: b.origin,
            }),
        }),
    })
}

fn compare(b: &mut Builder<'_>, left: ExprId, right: ExprId) -> ExprId {
    let callee = b.path(&["std", "prelude", "PartialEq", "eq"]);
    b.ast.add_expr(
        ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: vec![left, right],
        },
        b.origin,
    )
}
fn conjunction(b: &mut Builder<'_>, values: Vec<ExprId>) -> ExprId {
    let mut result = b
        .ast
        .add_expr(ExprKind::Literal(LiteralKind::Bool(true)), b.origin);
    for value in values {
        result = b.ast.add_expr(
            ExprKind::Binary {
                op: BinaryOp::And,
                left: result,
                right: value,
            },
            b.origin,
        );
    }
    result
}
fn borrowed_field(b: &mut Builder<'_>, owner: &str, field: Name) -> ExprId {
    let base = b.path(&[owner]);
    let operand = b
        .ast
        .add_expr(ExprKind::Field { base, name: field }, field.span);
    b.ast.add_expr(
        ExprKind::Unary {
            op: UnaryOp::Borrow,
            operand,
        },
        field.span,
    )
}
fn record(b: &mut Builder<'_>, fields: &[(Name, TypeId)]) -> ExprId {
    let mut values = Vec::with_capacity(fields.len());
    for (name, _) in fields {
        let left = borrowed_field(b, "self", *name);
        let right = borrowed_field(b, "__cavo_other", *name);
        values.push(compare(b, left, right));
    }
    conjunction(b, values)
}
fn dereference(b: &mut Builder<'_>, name: &str) -> ExprId {
    let operand = b.path(&[name]);
    b.ast.add_expr(
        ExprKind::Unary {
            op: UnaryOp::Dereference,
            operand,
        },
        b.origin,
    )
}
fn enumeration(b: &mut Builder<'_>, owner: Name, variants: &[(Name, Payload)]) -> ExprId {
    let mut arms = Vec::with_capacity(variants.len());
    for (variant, payload) in variants {
        let (pattern, left) = payload.bindings(b, owner, *variant, "left");
        let (other, right) = payload.bindings(b, owner, *variant, "right");
        let values = left
            .iter()
            .zip(right)
            .map(|(left, right)| {
                let left = b.ast.add_expr(ExprKind::Path(vec![*left]), b.origin);
                let right = b.ast.add_expr(ExprKind::Path(vec![right]), b.origin);
                compare(b, left, right)
            })
            .collect();
        let yes = conjunction(b, values);
        let no = b
            .ast
            .add_expr(ExprKind::Literal(LiteralKind::Bool(false)), b.origin);
        let value = dereference(b, "__cavo_other");
        let value = b.ast.add_expr(
            ExprKind::Match {
                value,
                arms: vec![
                    MatchArm {
                        pattern: other,
                        guard: None,
                        value: yes,
                        binding_span: b.origin,
                    },
                    MatchArm {
                        pattern: Pattern {
                            kind: PatternKind::Wildcard,
                            span: b.origin,
                        },
                        guard: None,
                        value: no,
                        binding_span: b.origin,
                    },
                ],
            },
            b.origin,
        );
        arms.push(MatchArm {
            pattern,
            guard: None,
            value,
            binding_span: b.origin,
        });
    }
    let value = dereference(b, "self");
    b.ast.add_expr(ExprKind::Match { value, arms }, b.origin)
}
