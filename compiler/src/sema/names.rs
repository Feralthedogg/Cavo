//! Validate source bindings before adding implicit Self or generated HIR locals.
use super::*;
use crate::syntax::token::Keyword;

impl Context<'_> {
    pub(super) fn check_source_names(&mut self) {
        let ast = self.ast;
        let scopes = CallableScopes::collect(ast);
        for (index, item) in ast.items.iter().enumerate() {
            self.item_binding_names(ast::ItemId(index as u32), item, &scopes);
        }
        self.local_binding_names();
    }

    fn item_binding_names(&mut self, id: ast::ItemId, item: &ast::Item, scopes: &CallableScopes) {
        if let Some(name) = item.name {
            let member_spawn =
                scopes.methods.contains(&id) && self.symbols.get(name.symbol) == "spawn";
            if !member_spawn {
                self.binding_name(name);
            }
        }
        self.generic_names(item_generics(&item.kind));
        match &item.kind {
            ItemKind::Function(function) => self.function_binding_names(id, item, function, scopes),
            ItemKind::Record { fields, .. } => self.field_names(fields),
            ItemKind::Enum { variants, .. } => {
                for variant in variants {
                    self.binding_name(variant.name);
                    if let Some(fields) = &variant.named_fields {
                        self.field_names(fields);
                    }
                }
            }
            ItemKind::Contract { parameters, .. } => self.parameter_names(parameters),
            ItemKind::EffectAlias(_)
                if scopes.methods.contains(&id)
                    || scopes.foreign.contains(&id)
                    || !item.attributes.is_empty() =>
            {
                self.error(
                    "E-EFFECT-DECL",
                    "effect aliases are module items and take no attributes",
                    item.span,
                );
            }
            ItemKind::Impl { .. } | ItemKind::Extern { .. }
                if item.visibility != Visibility::Private =>
            {
                self.error("E-VISIBILITY-TARGET", "visibility belongs on individual methods or external functions, not on the block", item.span);
            }
            _ => {}
        }
    }

    fn function_binding_names(
        &mut self,
        id: ast::ItemId,
        item: &ast::Item,
        function: &ast::Function,
        scopes: &CallableScopes,
    ) {
        // The parser only produces `self` as the first short receiver of a
        // method. Its expanded Self type is retained by the ordinary checker.
        let parameters = if scopes.methods.contains(&id)
            && function
                .parameters
                .first()
                .is_some_and(|p| self.symbols.get(p.name.symbol) == "self")
        {
            &function.parameters[1..]
        } else {
            &function.parameters
        };
        self.parameter_names(parameters);
        self.function_provider(
            item,
            function,
            scopes.traits.contains(&id) || scopes.foreign.contains(&id),
        );
    }

    fn binding_name(&mut self, name: Name) {
        let text = self.symbols.get(name.symbol);
        let reason = if matches!(text, "self" | "Self") {
            "this name is reserved for method receivers and their type"
        } else if crate::types::builtin_kind(text).is_some() {
            "a primitive type name cannot be redefined"
        } else if Keyword::from_text(text).is_some() {
            "this name is a reserved keyword"
        } else {
            return;
        };
        report(
            self.diagnostics,
            Diagnostic::error("E-NAME-RESERVED", reason, name.span).primary_label(format!(
                "choose a different binding name instead of `{text}`"
            )),
        );
    }

    fn generic_names(&mut self, parameters: &[GenericParam]) {
        for parameter in parameters {
            match parameter {
                GenericParam::Type { name, .. }
                | GenericParam::Const { name, .. }
                | GenericParam::Effect(name) => self.binding_name(*name),
                // Lifetime is its own lexical token (SYN-005), so `'scope`
                // does not declare the ordinary keyword `scope`. The generic
                // collector separately forbids declaring `'static`.
                GenericParam::Lifetime(_) => {}
            }
        }
    }

    fn parameter_names(&mut self, parameters: &[ast::Parameter]) {
        for parameter in parameters {
            self.binding_name(parameter.name);
        }
    }
    fn field_names(&mut self, fields: &[ast::Field]) {
        for field in fields {
            self.binding_name(field.name);
        }
    }

    fn function_provider(
        &mut self,
        item: &ast::Item,
        function: &ast::Function,
        declared_boundary: bool,
    ) {
        if function.body.is_some()
            || declared_boundary
            || item
                .attributes
                .iter()
                .any(|a| self.symbols.get(a.name.symbol) == "intrinsic")
            || item.name.is_some_and(|name| {
                self.verified_modules
                    .get(&name.span.file)
                    .is_some_and(|m| m.certified_offsets.contains(&name.span.start))
            })
        {
            return;
        }
        report(self.diagnostics, Diagnostic::error("E-FUNCTION-DECL", "an ordinary Cavo function requires a body", item.span)
            .primary_label("no checked implementation or interface certificate is available")
            .help("provide a body, or declare a foreign function inside an `extern` block with an explicit effect contract"));
    }

    fn local_binding_names(&mut self) {
        let ast = self.ast;
        for statement in &ast.statements {
            match &statement.kind {
                ast::StmtKind::Variable(v) | ast::StmtKind::ForIn { variable: v, .. } => {
                    self.binding_name(v.name)
                }
                _ => {}
            }
        }
        for expression in &ast.expressions {
            match &expression.kind {
                ast::ExprKind::Closure { parameters, .. } => self.parameter_names(parameters),
                ast::ExprKind::Match { arms, .. } => {
                    for arm in arms {
                        self.pattern_binding_names(&arm.pattern);
                    }
                }
                _ => {}
            }
        }
    }

    fn pattern_binding_names(&mut self, pattern: &ast::Pattern) {
        let mut pending = vec![pattern];
        while let Some(pattern) = pending.pop() {
            if let ast::PatternKind::Path { path, fields } = &pattern.kind {
                if path.len() == 1 && fields.is_empty() {
                    self.binding_name(path[0]);
                }
                pending.extend(fields);
            } else if let ast::PatternKind::Ref { name, .. } = pattern.kind {
                self.binding_name(name);
            } else if let ast::PatternKind::Or(alternatives) = &pattern.kind {
                pending.extend(alternatives);
            } else if let ast::PatternKind::Record { fields, .. } = &pattern.kind {
                pending.extend(fields.iter().map(|(_, field)| field));
            }
        }
    }
}

struct CallableScopes {
    methods: HashSet<ast::ItemId>,
    traits: HashSet<ast::ItemId>,
    foreign: HashSet<ast::ItemId>,
}
impl CallableScopes {
    fn collect(ast: &Ast) -> Self {
        let mut scopes = Self {
            methods: HashSet::new(),
            traits: HashSet::new(),
            foreign: HashSet::new(),
        };
        for item in &ast.items {
            match &item.kind {
                ItemKind::Trait { methods, .. } => {
                    scopes.methods.extend(methods);
                    scopes.traits.extend(methods);
                }
                ItemKind::Impl { methods, .. } => scopes.methods.extend(methods),
                ItemKind::Extern { items, .. } => scopes.foreign.extend(items),
                _ => {}
            }
        }
        scopes
    }
}

fn item_generics(kind: &ItemKind) -> &[GenericParam] {
    match kind {
        ItemKind::Function(f) => &f.generics,
        ItemKind::TypeAlias { generics, .. }
        | ItemKind::Record { generics, .. }
        | ItemKind::Enum { generics, .. }
        | ItemKind::Trait { generics, .. }
        | ItemKind::Impl { generics, .. }
        | ItemKind::Contract { generics, .. } => generics,
        _ => &[],
    }
}
