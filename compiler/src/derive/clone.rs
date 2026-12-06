use super::{
    build::Builder,
    data::{Data, Payload, Shape},
    *,
};

pub(super) fn expand(
    ast: &mut Ast,
    symbols: &mut Interner,
    id: ItemId,
    kind: DerivedTrait,
    origin: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<ItemId> {
    let mut data = Data::describe(ast, id, origin, diagnostics)?;
    let mut b = Builder {
        ast,
        symbols,
        origin,
    };
    let trait_type = b.path_type(&["std", "prelude", kind.name()], Vec::new());
    data.constrain_fields(trait_type, origin);
    let method = method(&mut b, &data, kind);
    let target = b.target(data.name, &data.generics);
    Some(b.implementation(
        data.generics,
        target,
        trait_type,
        vec![method],
        data.predicates,
    ))
}

fn method(b: &mut Builder<'_>, data: &Data, kind: DerivedTrait) -> ItemId {
    let result = b.path_type(&["Self"], Vec::new());
    let reference = b.reference(result, false);
    let parameters = vec![Parameter {
        name: b.name("self"),
        ty: reference,
        moved: false,
    }];
    let value = match &data.shape {
        Shape::Record(fields) => record(b, fields, kind),
        Shape::Enum(variants) => enumeration(b, data.name, variants, kind),
    };
    let (result, value) = if kind == DerivedTrait::TryClone {
        success_result(b, result, value)
    } else {
        (result, value)
    };
    let returned = b.ast.add_stmt(StmtKind::Return(Some(value)), b.origin);
    let name = b.name(if kind == DerivedTrait::Clone {
        "clone"
    } else {
        "try_clone"
    });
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

fn success_result(b: &mut Builder<'_>, result: TypeId, value: ExprId) -> (TypeId, ExprId) {
    let error = b.path_type(&["std", "prelude", "AllocError"], Vec::new());
    let result = b.path_type(
        &["std", "prelude", "Result"],
        vec![GenericArg::Type(result), GenericArg::Type(error)],
    );
    let callee = b.path(&["std", "prelude", "Result", "Ok"]);
    let value = b.ast.add_expr(
        ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: vec![value],
        },
        b.origin,
    );
    (result, value)
}

fn field_clone(b: &mut Builder<'_>, reference: ExprId, kind: DerivedTrait) -> ExprId {
    let callee = b.path(&[
        "std",
        "prelude",
        kind.name(),
        if kind == DerivedTrait::Clone {
            "clone"
        } else {
            "try_clone"
        },
    ]);
    let value = b.ast.add_expr(
        ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: vec![reference],
        },
        b.origin,
    );
    if kind == DerivedTrait::TryClone {
        b.ast.add_expr(
            ExprKind::Try {
                value,
                question: None,
            },
            b.origin,
        )
    } else {
        value
    }
}

fn record(b: &mut Builder<'_>, fields: &[(Name, TypeId)], kind: DerivedTrait) -> ExprId {
    let mut values = Vec::with_capacity(fields.len());
    for (name, _) in fields {
        let base = b.path(&["self"]);
        let operand = b
            .ast
            .add_expr(ExprKind::Field { base, name: *name }, name.span);
        let reference = b.ast.add_expr(
            ExprKind::Unary {
                op: UnaryOp::Borrow,
                operand,
            },
            name.span,
        );
        values.push((*name, field_clone(b, reference, kind)));
    }
    let name = b.name("Self");
    b.ast.add_expr(
        ExprKind::Record {
            target: RecordTarget::Path(vec![name]),
            fields: values,
        },
        b.origin,
    )
}

fn enumeration(
    b: &mut Builder<'_>,
    owner: Name,
    variants: &[(Name, Payload)],
    kind: DerivedTrait,
) -> ExprId {
    let mut arms = Vec::with_capacity(variants.len());
    for (variant, payload) in variants {
        let (pattern, bindings) = payload.bindings(b, owner, *variant, "clone");
        let fields = bindings
            .into_iter()
            .map(|name| {
                let reference = b.ast.add_expr(ExprKind::Path(vec![name]), b.origin);
                field_clone(b, reference, kind)
            })
            .collect();
        let value = construct_variant(b, owner, *variant, payload, fields);
        arms.push(MatchArm {
            pattern,
            guard: None,
            value,
            binding_span: b.origin,
        });
    }
    let operand = b.path(&["self"]);
    let value = b.ast.add_expr(
        ExprKind::Unary {
            op: UnaryOp::Dereference,
            operand,
        },
        b.origin,
    );
    b.ast.add_expr(ExprKind::Match { value, arms }, b.origin)
}

fn construct_variant(
    b: &mut Builder<'_>,
    owner: Name,
    variant: Name,
    payload: &Payload,
    fields: Vec<ExprId>,
) -> ExprId {
    let path = vec![owner, variant];
    match payload {
        Payload::Unit => b.ast.add_expr(ExprKind::Path(path), b.origin),
        Payload::Positional(_) => {
            let callee = b.ast.add_expr(ExprKind::Path(path), b.origin);
            b.ast.add_expr(
                ExprKind::Call {
                    callee,
                    type_arguments: Vec::new(),
                    arguments: fields,
                },
                b.origin,
            )
        }
        Payload::Named(names) => {
            let fields = names
                .iter()
                .zip(fields)
                .map(|((name, _), value)| (*name, value))
                .collect();
            b.ast.add_expr(
                ExprKind::Record {
                    target: RecordTarget::Path(path),
                    fields,
                },
                b.origin,
            )
        }
    }
}
