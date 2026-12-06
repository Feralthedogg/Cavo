//! The native declaration digest excludes separately checked scalar
//! functions. Root functions may also use a closed set of scalar callees.
use super::{CheckedInterface, Header, Source, fingerprint_source, normalized};
use crate::{
    Compilation,
    external::{Digest, digest::sha256},
    mono::native::Scalar,
    source::Span,
    symbol::Symbol,
    syntax::{
        ast::{
            Ast, BinaryOp, Block, ExprId, ExprKind, Function, GenericArg, GenericParam, Item,
            ItemKind, LiteralKind, StmtKind, TypeId, TypeKind, UnaryOp, Visibility,
        },
        token::TokenKind,
    },
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct NativeView {
    pub interface: CheckedInterface,
    pub abi: Digest,
    headers: Vec<Vec<Template>>,
    root: bool,
}

struct Template {
    name: String,
    declaration: u32,
    body: Span,
    item: Span,
    key: Digest,
    closed_signature: bool,
    callees: BTreeSet<String>,
}

impl NativeView {
    pub fn new(interface: CheckedInterface) -> Result<Self, String> {
        if interface
            .headers
            .iter()
            .all(|header| !header.source.text.contains('<'))
        {
            return Ok(Self {
                abi: interface.digest,
                headers: (0..interface.headers.len()).map(|_| Vec::new()).collect(),
                interface,
                root: false,
            });
        }
        let mut parser = Compilation::default();
        for header in &interface.headers {
            let file = parser
                .sources
                .add(&header.source.name, header.source.text.clone())?;
            parser.parse(file);
        }
        if !parser.diagnostics.is_empty() {
            return Err("invalid checked native header".into());
        }
        Self::collect(interface, &parser, false)
    }

    pub fn root(parser: &Compilation) -> Result<Self, String> {
        let headers = parser
            .sources
            .files()
            .iter()
            .map(|file| Header {
                source: Source {
                    name: file.path.to_string_lossy().into_owned(),
                    text: file.text().into(),
                },
                certified_offsets: BTreeSet::new(),
            })
            .collect();
        Self::collect(
            CheckedInterface {
                digest: Digest([0; 32]),
                headers,
            },
            parser,
            true,
        )
    }

    fn collect(
        interface: CheckedInterface,
        parser: &Compilation,
        root: bool,
    ) -> Result<Self, String> {
        let mut headers: Vec<Vec<Template>> =
            (0..interface.headers.len()).map(|_| Vec::new()).collect();
        for module in &parser.ast.modules {
            let scope = module
                .name
                .iter()
                .map(|entry| parser.symbols.get(entry.symbol))
                .collect::<Vec<_>>()
                .join("::");
            for &item in &module.items {
                if let Some(template) = template(parser, parser.ast.item(item), &scope, root)? {
                    headers[module.file.0 as usize].push(template);
                }
            }
        }
        for items in &mut headers {
            items.sort_by_key(|item| item.body.start);
        }
        if root {
            retain_closed_calls(&mut headers);
        }
        let mut view = Self {
            abi: interface.digest,
            interface,
            headers,
            root,
        };
        if !root && view.names().next().is_some() {
            view.abi = view.declaration_digest()?;
        }
        Ok(view)
    }

    pub fn bodies(&self) -> impl Iterator<Item = Span> + '_ {
        self.headers.iter().flatten().map(|item| item.body)
    }

    pub fn root_source(&self, selected: &str) -> Option<Source> {
        if !self.root {
            return None;
        }
        let (scope, _) = selected.rsplit_once("::")?;
        let (source, _) = self.find_template(selected)?;
        let mut text = format!("module {scope};\n");
        for (header, template) in self.root_closure(selected)? {
            let item = template.item;
            text.push_str(
                header
                    .source
                    .text
                    .get(item.start as usize..item.end as usize)?,
            );
            text.push('\n');
        }
        Some(Source {
            name: source.source.name.clone(),
            text,
        })
    }

    pub fn is_root(&self) -> bool {
        self.root
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.headers.iter().flatten().map(|item| item.name.as_str())
    }

    pub fn template_key(&self, name: &str) -> Option<(Digest, bool)> {
        let (_, template) = self.find_template(name)?;
        if !self.root || template.callees.is_empty() {
            return Some((template.key, template.closed_signature));
        }
        let dependencies = self.root_closure(name)?;
        let mut bytes = Vec::with_capacity(32 * dependencies.len());
        for (_, dependency) in dependencies {
            bytes.extend_from_slice(&dependency.key.0);
        }
        Some((sha256(&bytes), template.closed_signature))
    }

    fn find_template(&self, name: &str) -> Option<(&Header, &Template)> {
        self.interface
            .headers
            .iter()
            .zip(&self.headers)
            .find_map(|(header, items)| {
                items
                    .iter()
                    .find(|item| item.name == name)
                    .map(|item| (header, item))
            })
    }

    fn root_closure<'a>(&'a self, selected: &'a str) -> Option<Vec<(&'a Header, &'a Template)>> {
        let mut pending = vec![selected];
        let mut visited = BTreeMap::new();
        while let Some(name) = pending.pop() {
            if visited.contains_key(name) {
                continue;
            }
            let (header, template) = self.find_template(name)?;
            visited.insert(name, (header, template));
            pending.extend(template.callees.iter().map(String::as_str));
        }
        Some(visited.into_values().collect())
    }

    pub fn load(&self, compilation: &mut Compilation, body: Option<&str>) -> Result<(), String> {
        for (header, templates) in self.interface.headers.iter().zip(&self.headers) {
            if templates.is_empty() {
                header.load_into(compilation, self.abi, &BTreeSet::new())?;
            } else {
                mask(header, templates, body).load_into(compilation, self.abi, &BTreeSet::new())?;
            }
        }
        if !compilation.diagnostics.is_empty() {
            return Err("verified native declarations did not parse".into());
        }
        Ok(())
    }

    fn declaration_digest(&self) -> Result<Digest, String> {
        let mut bytes = Vec::new();
        for (header, templates) in self.interface.headers.iter().zip(&self.headers) {
            let source = mask(header, templates, None).source;
            fingerprint_source(&mut bytes, &source.name, &normalized(&source.text)?);
        }
        Ok(sha256(&bytes))
    }
}

fn retain_closed_calls(headers: &mut [Vec<Template>]) {
    let mut reverse = BTreeMap::<_, Vec<_>>::new();
    let mut names = BTreeSet::new();
    let mut rejected = BTreeSet::new();
    for template in headers.iter().flatten() {
        if !names.insert(template.name.as_str()) {
            rejected.insert(template.name.as_str());
        }
        for name in &template.callees {
            reverse
                .entry(name.as_str())
                .or_default()
                .push(template.name.as_str());
        }
    }
    rejected.extend(
        reverse
            .keys()
            .filter(|name| !names.contains(*name))
            .copied(),
    );
    let mut pending: Vec<_> = rejected.iter().copied().collect();
    while let Some(name) = pending.pop() {
        if let Some(callers) = reverse.get(name) {
            pending.extend(
                callers
                    .iter()
                    .copied()
                    .filter(|caller| rejected.insert(*caller)),
            );
        }
    }
    let rejected: BTreeSet<_> = rejected.into_iter().map(str::to_owned).collect();
    for items in headers {
        items.retain(|item| !rejected.contains(&item.name));
    }
}

fn mask(header: &Header, templates: &[Template], selected: Option<&str>) -> Header {
    let mut text = String::with_capacity(header.source.text.len());
    let mut offsets = BTreeSet::new();
    let mut existing = header.certified_offsets.iter().copied().peekable();
    let mut position = 0;
    let mut removed = 0;
    for template in templates
        .iter()
        .filter(|item| Some(item.name.as_str()) != selected)
    {
        let span = template.body;
        while let Some(offset) = existing.next_if(|&offset| offset < span.start) {
            offsets.insert(offset - removed);
        }
        offsets.insert(template.declaration - removed);
        text.push_str(&header.source.text[position..span.start as usize]);
        text.push(';');
        position = span.end as usize;
        removed += span.end - span.start - 1;
    }
    offsets.extend(existing.map(|offset| offset - removed));
    text.push_str(&header.source.text[position..]);
    Header {
        source: Source {
            name: header.source.name.clone(),
            text,
        },
        certified_offsets: offsets,
    }
}

fn template(
    compilation: &Compilation,
    item: &Item,
    scope: &str,
    root: bool,
) -> Result<Option<Template>, String> {
    let ItemKind::Function(function) = &item.kind else {
        return Ok(None);
    };
    let (Some(name), Some(body)) = (item.name, function.body.as_ref()) else {
        return Ok(None);
    };
    let name_text = compilation.symbols.get(name.symbol);
    let closed_signature = closed_signature(compilation, item, function);
    if (!root && (item.visibility != Visibility::Public || function.generics.is_empty()))
        || (root && (!closed_signature || name_text == "main" || !explicit_row(compilation, item)))
        || function.constant
        || function.generics.len() > 8
        || !function.clauses.is_empty()
        || item.attributes.iter().any(|attr| {
            !matches!(
                compilation.symbols.get(attr.name.symbol),
                "effects" | "bounded"
            )
        })
    {
        return Ok(None);
    }
    let Some(types) = function
        .generics
        .iter()
        .map(|param| match param {
            GenericParam::Type { name, .. } => Some(name.symbol),
            _ => None,
        })
        .collect::<Option<BTreeSet<_>>>()
    else {
        return Ok(None);
    };
    let mut callees = BTreeSet::new();
    if !scalar_body(compilation, function, &types, root, &mut callees) {
        return Ok(None);
    }
    let path = format!("{scope}::{name_text}");
    let file = compilation.sources.file(item.span.file);
    let key = sha256(normalized(file.slice(item.span))?.as_bytes());
    Ok(Some(Template {
        name: path,
        declaration: name.span.start,
        body: body.span,
        item: item.span,
        key,
        closed_signature,
        callees: callees
            .into_iter()
            .map(|name| format!("{scope}::{}", compilation.symbols.get(name)))
            .collect(),
    }))
}

fn explicit_row(compilation: &Compilation, item: &Item) -> bool {
    item.attributes
        .iter()
        .any(|attribute| compilation.symbols.get(attribute.name.symbol) == "effects")
}

fn closed_signature(compilation: &Compilation, item: &Item, function: &Function) -> bool {
    // Scalar leaf bodies have no user call or layout dependency. A signature
    // using only built-in effects and the Copy bound can therefore keep its
    // concrete object when an unrelated exported declaration changes. The
    // caller revalidates the type argument bounds on an ABI change.
    item.where_clause.is_empty()
        && item.attributes.iter().all(|attribute| {
            attribute.arguments.iter().all(|token| match token.kind {
                TokenKind::Ident(symbol) => {
                    matches!(compilation.symbols.get(symbol), "pure" | "bounded")
                }
                TokenKind::Comma => true,
                _ => false,
            })
        })
        && function.generics.iter().all(|param| {
            let GenericParam::Type { bounds, .. } = param else {
                return false;
            };
            bounds.iter().all(|&bound| {
                matches!(
                    &compilation.ast.ty(bound).kind,
                    TypeKind::Path { path, arguments }
                        if path.len() == 1 && arguments.is_empty()
                            && compilation.symbols.get(path[0].symbol) == "Copy"
                )
            })
        })
}

fn scalar_body(
    compilation: &Compilation,
    function: &Function,
    types: &BTreeSet<Symbol>,
    allow_calls: bool,
    callees: &mut BTreeSet<Symbol>,
) -> bool {
    let body = function.body.as_ref().expect("template body");
    let valid_name = |symbol: Symbol| {
        let name = compilation.symbols.get(symbol);
        types.contains(&symbol) || name == "void" || Scalar::named(name).is_some()
    };
    let valid_type = |ty: TypeId| match &compilation.ast.ty(ty).kind {
        TypeKind::Path { path, arguments } if path.len() == 1 && arguments.is_empty() => {
            valid_name(path[0].symbol)
        }
        TypeKind::Infer => true,
        _ => false,
    };
    if !valid_type(function.result) || !function.parameters.iter().all(|param| valid_type(param.ty))
    {
        return false;
    }
    let locals = function
        .parameters
        .iter()
        .map(|param| param.name.symbol)
        .collect();
    ScalarBody {
        ast: &compilation.ast,
        valid_type: &valid_type,
        valid_name: &valid_name,
        callees: allow_calls.then_some(callees),
    }
    .block(body, locals)
}

struct ScalarBody<'a> {
    ast: &'a Ast,
    valid_type: &'a dyn Fn(TypeId) -> bool,
    valid_name: &'a dyn Fn(Symbol) -> bool,
    callees: Option<&'a mut BTreeSet<Symbol>>,
}

impl ScalarBody<'_> {
    fn block(&mut self, body: &Block, mut locals: BTreeSet<Symbol>) -> bool {
        for &statement in &body.statements {
            match &self.ast.stmt(statement).kind {
                StmtKind::Variable(variable) if (self.valid_type)(variable.ty)
                    && variable.initializer.is_some_and(|expr| self.expression(expr, &locals, 0)) =>
                {
                    locals.insert(variable.name.symbol);
                }
                StmtKind::Return(value) if value.is_none_or(|expr| self.expression(expr, &locals, 0)) => {}
                StmtKind::If { condition, then_block, otherwise } if self.expression(*condition, &locals, 0)
                    && self.block(then_block, locals.clone())
                    && otherwise.is_none_or(|statement| {
                        matches!(&self.ast.stmt(statement).kind, StmtKind::Block(block) if self.block(block, locals.clone()))
                    }) => {}
                _ => return false,
            }
        }
        true
    }

    fn expression(&mut self, expr: ExprId, locals: &BTreeSet<Symbol>, depth: u8) -> bool {
        if depth >= 32 {
            return false;
        }
        let ast = self.ast;
        let mut nested = |expr| self.expression(expr, locals, depth + 1);
        match &ast.expr(expr).kind {
            ExprKind::Path(path) => path.len() == 1 && locals.contains(&path[0].symbol),
            ExprKind::Literal(kind) => matches!(
                kind,
                LiteralKind::Integer
                    | LiteralKind::Float
                    | LiteralKind::Char
                    | LiteralKind::Byte(_)
                    | LiteralKind::Bool(_)
            ),
            ExprKind::Group(inner)
            | ExprKind::Unary {
                op: UnaryOp::Move | UnaryOp::Not | UnaryOp::BitNot,
                operand: inner,
            } => nested(*inner),
            ExprKind::Binary {
                op:
                    BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual
                    | BinaryOp::Equal
                    | BinaryOp::NotEqual
                    | BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::BitXor
                    | BinaryOp::Add
                    | BinaryOp::Subtract
                    | BinaryOp::Multiply
                    | BinaryOp::And
                    | BinaryOp::Or,
                left,
                right,
            } => nested(*left) && nested(*right),
            ExprKind::Call {
                callee,
                type_arguments,
                arguments,
            } => {
                self.call(*callee, type_arguments, locals)
                    && arguments
                        .iter()
                        .copied()
                        .all(|expr| self.expression(expr, locals, depth + 1))
            }
            _ => false,
        }
    }

    fn call(&mut self, callee: ExprId, types: &[GenericArg], locals: &BTreeSet<Symbol>) -> bool {
        let Some(callees) = &mut self.callees else {
            return false;
        };
        let ExprKind::Path(path) = &self.ast.ungrouped_expr(callee).kind else {
            return false;
        };
        let [name] = path.as_slice() else {
            return false;
        };
        if locals.contains(&name.symbol)
            || !types.iter().all(|arg| match arg {
                GenericArg::Type(ty) => (self.valid_type)(*ty),
                GenericArg::Path(path) if path.len() == 1 => (self.valid_name)(path[0].symbol),
                _ => false,
            })
        {
            return false;
        }
        callees.insert(name.symbol);
        true
    }
}
