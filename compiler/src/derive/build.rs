use super::*;
use crate::symbol::Symbol;

pub(super) struct Builder<'a> {
    pub ast: &'a mut Ast,
    pub symbols: &'a mut Interner,
    pub origin: Span,
}

impl Builder<'_> {
    pub fn name(&mut self, text: &str) -> Name {
        Name {
            symbol: self.symbols.intern(text),
            span: self.origin,
        }
    }
    pub fn path_type(&mut self, names: &[&str], arguments: Vec<GenericArg>) -> TypeId {
        let path = names.iter().map(|n| self.name(n)).collect();
        self.ast
            .add_type(TypeKind::Path { path, arguments }, self.origin)
    }
    pub fn path(&mut self, names: &[&str]) -> ExprId {
        let path = names.iter().map(|n| self.name(n)).collect();
        self.ast.add_expr(ExprKind::Path(path), self.origin)
    }
    pub fn reference(&mut self, inner: TypeId, mutable: bool) -> TypeId {
        self.ast.add_type(
            TypeKind::Reference {
                lifetime: None,
                mutable,
                inner,
            },
            self.origin,
        )
    }
    pub fn statement(&mut self, expression: ExprId) -> StmtId {
        self.ast
            .add_stmt(StmtKind::Expression(expression), self.origin)
    }
    pub fn formatter_call(&mut self, method: &str, arguments: Vec<ExprId>) -> StmtId {
        let span = arguments
            .first()
            .map_or(self.origin, |&value| self.ast.expr(value).span);
        let base = self.path(&["__cavo_formatter"]);
        let name = self.name(method);
        let callee = self
            .ast
            .add_expr(ExprKind::Field { base, name }, self.origin);
        let call = self.ast.add_expr(
            ExprKind::Call {
                callee,
                type_arguments: Vec::new(),
                arguments,
            },
            span,
        );
        self.ast.add_stmt(StmtKind::Expression(call), span)
    }
    pub fn text(&mut self, text: String) -> StmtId {
        let value = self
            .ast
            .add_expr(ExprKind::GeneratedString(text), self.origin);
        self.formatter_call("text", vec![value])
    }
    pub fn value(&mut self, value: ExprId) -> StmtId {
        self.formatter_call("value", vec![value])
    }
    pub fn target(&mut self, name: Name, generics: &[GenericParam]) -> TypeId {
        let arguments = generics
            .iter()
            .map(|p| match p {
                GenericParam::Type { name, .. } | GenericParam::Const { name, .. } => {
                    GenericArg::Path(vec![*name])
                }
                GenericParam::Lifetime(name) => GenericArg::Lifetime(*name),
                GenericParam::Effect(name) => GenericArg::Effect(EffectSyntax {
                    kind: EffectSyntaxKind::Union(vec![EffectAtom::Path(vec![*name])]),
                    span: name.span,
                }),
            })
            .collect();
        self.ast.add_type(
            TypeKind::Path {
                path: vec![name],
                arguments,
            },
            self.origin,
        )
    }
    fn capacity(&mut self, generics: &[GenericParam]) -> GenericParam {
        let mut suffix = String::from("__cavo_debug_capacity");
        let name = loop {
            let name = self.name(&suffix);
            if !generics
                .iter()
                .any(|p| generic_name(p).symbol == name.symbol)
            {
                break name;
            }
            suffix.push('_');
        };
        GenericParam::Const {
            name,
            ty: self.path_type(&["usize"], Vec::new()),
        }
    }

    fn method_parameters(&mut self, capacity: Name) -> Vec<Parameter> {
        let ty = self.path_type(
            &["std", "fmt", "Formatter"],
            vec![GenericArg::Path(vec![capacity])],
        );
        let formatter = Parameter {
            name: self.name("__cavo_formatter"),
            ty: self.reference(ty, true),
            moved: false,
        };
        let ty = self.path_type(&["Self"], Vec::new());
        let receiver = Parameter {
            name: self.name("self"),
            ty: self.reference(ty, false),
            moved: false,
        };
        vec![receiver, formatter]
    }

    pub fn method(&mut self, generics: &[GenericParam], statements: Vec<StmtId>) -> ItemId {
        let capacity = self.capacity(generics);
        let parameters = self.method_parameters(generic_name(&capacity));
        let result = self.path_type(&["void"], Vec::new());
        let name = self.name("debug");
        let function = Function {
            constant: false,
            generics: vec![capacity],
            parameters,
            result,
            clauses: Vec::new(),
            variadic: false,
            body: Some(Block {
                statements,
                span: self.origin,
            }),
        };
        self.ast.add_item(Item {
            name: Some(name),
            visibility: Visibility::Private,
            attributes: Vec::new(),
            where_clause: Vec::new(),
            span: self.origin,
            kind: ItemKind::Function(function),
        })
    }

    pub fn implementation(
        &mut self,
        generics: Vec<GenericParam>,
        target: TypeId,
        trait_type: TypeId,
        methods: Vec<ItemId>,
        where_clause: Vec<WherePredicate>,
    ) -> ItemId {
        self.ast.add_item(Item {
            name: None,
            visibility: Visibility::Private,
            attributes: Vec::new(),
            where_clause,
            span: self.origin,
            kind: ItemKind::Impl {
                negative: false,
                generics,
                trait_type: Some(trait_type),
                target,
                methods,
                trusted_reason: None,
            },
        })
    }
}

pub(super) fn generic_name(parameter: &GenericParam) -> Name {
    match parameter {
        GenericParam::Type { name, .. }
        | GenericParam::Const { name, .. }
        | GenericParam::Lifetime(name)
        | GenericParam::Effect(name) => *name,
    }
}

pub(super) fn used_parameters(
    ast: &Ast,
    ty: TypeId,
    symbols: &Interner,
    used: &mut HashSet<Symbol>,
) {
    match &ast.ty(ty).kind {
        TypeKind::Path { path, arguments } => {
            if path.len() == 1 {
                used.insert(path[0].symbol);
            }
            // Pointers are described without reading their target, even when T has no Debug impl.
            if path.last().is_some_and(|n| symbols.get(n.symbol) == "ptr") {
                return;
            }
            for arg in arguments {
                match arg {
                    GenericArg::Type(ty) => used_parameters(ast, *ty, symbols, used),
                    GenericArg::Path(path) if path.len() == 1 => {
                        used.insert(path[0].symbol);
                    }
                    _ => {}
                }
            }
        }
        TypeKind::Reference { inner, .. }
        | TypeKind::Const(inner)
        | TypeKind::Slice(inner)
        | TypeKind::Array { inner, .. } => used_parameters(ast, *inner, symbols, used),
        _ => {}
    }
}
