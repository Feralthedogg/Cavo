use super::{
    build::{Builder, generic_name},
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
    let trait_type = b.path_type(&["std", "prelude", "Hash"], Vec::new());
    data.constrain_fields(trait_type, origin);
    let method = method(&mut b, &data);
    let target = b.target(data.name, &data.generics);
    Some(b.implementation(
        data.generics,
        target,
        trait_type,
        vec![method],
        data.predicates,
    ))
}

fn fresh(b: &mut Builder<'_>, base: &str, generics: &[GenericParam]) -> Name {
    let mut text = base.to_owned();
    loop {
        let name = b.name(&text);
        if !generics
            .iter()
            .any(|p| generic_name(p).symbol == name.symbol)
        {
            return name;
        }
        text.push('_');
    }
}

fn method(b: &mut Builder<'_>, data: &Data) -> ItemId {
    let hasher = fresh(b, "__cavo_hasher_type", &data.generics);
    let state = fresh(b, "__cavo_hash_state", &data.generics);
    let bound = b.path_type(&["std", "prelude", "Hasher"], Vec::new());
    let parameters = parameters(b, hasher, state);
    let statements = match &data.shape {
        Shape::Record(fields) => record(b, state, fields),
        Shape::Enum(variants) => enumeration(b, state, data.name, variants),
    };
    let name = b.name("hash");
    let result = b.path_type(&["void"], Vec::new());
    b.ast.add_item(Item {
        name: Some(name),
        visibility: Visibility::Private,
        attributes: Vec::new(),
        where_clause: Vec::new(),
        span: b.origin,
        kind: ItemKind::Function(Function {
            constant: false,
            generics: vec![GenericParam::Type {
                name: hasher,
                bounds: vec![bound],
            }],
            parameters,
            result,
            clauses: Vec::new(),
            variadic: false,
            body: Some(Block {
                statements,
                span: b.origin,
            }),
        }),
    })
}

fn parameters(b: &mut Builder<'_>, hasher: Name, state: Name) -> Vec<Parameter> {
    let self_type = b.path_type(&["Self"], Vec::new());
    let self_type = b.reference(self_type, false);
    let hasher_type = b.ast.add_type(
        TypeKind::Path {
            path: vec![hasher],
            arguments: Vec::new(),
        },
        b.origin,
    );
    let state_type = b.reference(hasher_type, true);
    vec![
        Parameter {
            name: b.name("self"),
            ty: self_type,
            moved: false,
        },
        Parameter {
            name: state,
            ty: state_type,
            moved: false,
        },
    ]
}

fn word(b: &mut Builder<'_>, state: Name, value: u64) -> StmtId {
    let callee = b.path(&["std", "prelude", "Hasher", "write_u64"]);
    let state = b.ast.add_expr(ExprKind::Path(vec![state]), b.origin);
    let value = b.ast.add_expr(ExprKind::GeneratedInteger(value), b.origin);
    let call = b.ast.add_expr(
        ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: vec![state, value],
        },
        b.origin,
    );
    b.statement(call)
}
fn field(b: &mut Builder<'_>, state: Name, value: ExprId) -> StmtId {
    let callee = b.path(&["std", "prelude", "Hash", "hash"]);
    let state = b.ast.add_expr(ExprKind::Path(vec![state]), b.origin);
    let call = b.ast.add_expr(
        ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: vec![value, state],
        },
        b.origin,
    );
    b.statement(call)
}
fn record(b: &mut Builder<'_>, state: Name, fields: &[(Name, TypeId)]) -> Vec<StmtId> {
    let mut statements = vec![word(b, state, 0x5354), word(b, state, fields.len() as u64)];
    for (index, (name, _)) in fields.iter().enumerate() {
        statements.push(word(b, state, index as u64));
        let base = b.path(&["self"]);
        let operand = b
            .ast
            .add_expr(ExprKind::Field { base, name: *name }, name.span);
        let value = b.ast.add_expr(
            ExprKind::Unary {
                op: UnaryOp::Borrow,
                operand,
            },
            name.span,
        );
        statements.push(field(b, state, value));
    }
    statements
}
fn enumeration(
    b: &mut Builder<'_>,
    state: Name,
    owner: Name,
    variants: &[(Name, Payload)],
) -> Vec<StmtId> {
    let mut arms = Vec::with_capacity(variants.len());
    for (index, (variant, payload)) in variants.iter().enumerate() {
        let (pattern, bindings) = payload.bindings(b, owner, *variant, "hash");
        let mut statements = vec![
            word(b, state, 0x454e),
            word(b, state, index as u64),
            word(b, state, bindings.len() as u64),
        ];
        for (index, binding) in bindings.into_iter().enumerate() {
            statements.push(word(b, state, index as u64));
            let value = b.ast.add_expr(ExprKind::Path(vec![binding]), b.origin);
            statements.push(field(b, state, value));
        }
        let value = b.ast.add_expr(
            ExprKind::Block {
                body: Block {
                    statements,
                    span: b.origin,
                },
                value: None,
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
    let operand = b.path(&["self"]);
    let value = b.ast.add_expr(
        ExprKind::Unary {
            op: UnaryOp::Dereference,
            operand,
        },
        b.origin,
    );
    let value = b.ast.add_expr(ExprKind::Match { value, arms }, b.origin);
    vec![b.statement(value)]
}
