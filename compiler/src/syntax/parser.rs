use super::{
    ast::*,
    token::{Keyword as K, Token, TokenKind as T},
};
use crate::{
    diagnostic::{Diagnostic, report},
    source::{FileId, Span},
    symbol::{Interner, Symbol},
};

type Parsed<V> = Result<V, ()>;
mod callable_bounds;
mod closures;
mod defer;
mod effects;
mod format;
mod let_patterns;
mod modules;
mod parameters;
mod parentheses;
mod patterns;
mod pipeline;
mod types;
mod values;
mod where_clause;
use parameters::ParameterScope;
use parentheses::ParenthesisSite;

pub fn parse(
    file: FileId,
    tokens: &[Token],
    symbols: &mut Interner,
    ast: &mut Ast,
    diagnostics: &mut Vec<Diagnostic>,
) {
    symbols.intern("main");
    let self_type = symbols.intern("Self");
    Parser {
        file,
        tokens,
        symbols,
        position: 0,
        pending: None,
        previous: tokens[0].span,
        ast,
        diagnostics,
        depth: 0,
        self_type,
        parameter_scope: ParameterScope::Function,
    }
    .module();
}

#[derive(Clone, Copy)]
struct Mode {
    record: bool,
    stop_try: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IfPosition {
    Value,
    Statement,
}
impl Mode {
    const NORMAL: Self = Self {
        record: true,
        stop_try: false,
    };
}

struct Parser<'a> {
    file: FileId,
    tokens: &'a [Token],
    symbols: &'a Interner,
    position: usize,
    pending: Option<Token>,
    previous: Span,
    ast: &'a mut Ast,
    diagnostics: &'a mut Vec<Diagnostic>,
    depth: usize,
    self_type: Symbol,
    parameter_scope: ParameterScope,
}

impl Parser<'_> {
    fn current(&self) -> Token {
        self.pending.unwrap_or(self.tokens[self.position])
    }
    fn at(&self, kind: T) -> bool {
        self.current().kind == kind
    }
    fn kw(&self, keyword: K) -> bool {
        self.at(T::Keyword(keyword))
    }
    fn peek(&self, distance: usize) -> T {
        if self.pending.is_some() {
            if distance == 0 {
                return self.current().kind;
            }
            return self
                .tokens
                .get(self.position + distance - 1)
                .map_or(T::Eof, |t| t.kind);
        }
        self.tokens
            .get(self.position + distance)
            .map_or(T::Eof, |t| t.kind)
    }
    fn bump(&mut self) -> Token {
        let token = self.current();
        if self.pending.take().is_none() && token.kind != T::Eof {
            self.position += 1;
        }
        self.previous = token.span;
        token
    }
    fn eat(&mut self, kind: T) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn eat_kw(&mut self, keyword: K) -> bool {
        self.eat(T::Keyword(keyword))
    }
    fn eat_reference(&mut self) -> bool {
        if self.eat(T::Amp) {
            return true;
        }
        if self.at(T::AmpAmp) {
            let token = self.bump();
            let middle = token.span.start + 1;
            self.previous = Span::new(token.span.file, token.span.start, middle);
            self.pending = Some(Token {
                kind: T::Amp,
                span: Span::new(token.span.file, middle, token.span.end),
            });
            return true;
        }
        false
    }
    fn expect(&mut self, kind: T) -> Parsed<Token> {
        if self.at(kind) {
            Ok(self.bump())
        } else {
            let found = self.current();
            let mut diagnostic = Diagnostic::error(
                "E-PARSE-001",
                format!("expected {kind}, found {}", found.kind),
                found.span,
            );
            if kind == T::Semicolon {
                diagnostic.primary = Span::new(self.file, self.previous.end, self.previous.end);
                diagnostic = diagnostic
                    .primary_label("expected `;` here")
                    .help("add `;` to finish this statement");
            }
            report(self.diagnostics, diagnostic);
            Err(())
        }
    }
    fn error(&mut self, code: &'static str, message: impl Into<String>) {
        report(
            self.diagnostics,
            Diagnostic::error(code, message, self.current().span),
        );
    }
    fn name(&mut self) -> Parsed<Name> {
        if let T::Ident(symbol) = self.current().kind {
            Ok(Name {
                symbol,
                span: self.bump().span,
            })
        } else if let T::Keyword(keyword) = self.current().kind {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-NAME-RESERVED",
                    format!("`{}` is a reserved keyword", keyword.spelling()),
                    self.current().span,
                )
                .primary_label("choose a different identifier for this declaration")
                .help("keywords are case-sensitive and cannot be used as binding names"),
            );
            Err(())
        } else {
            self.error("E-PARSE-001", "expected an identifier");
            Err(())
        }
    }
    // `spawn` remains a keyword in expressions and ordinary bindings; member
    // position is unambiguous and supports Supervisor's library operation.
    fn method_name(&mut self) -> Parsed<Name> {
        if self.kw(K::Spawn) {
            let span = self.bump().span;
            let Some(symbol) = self.symbols.lookup("spawn") else {
                self.error("E-PARSE-001", "contextual `spawn` symbol is unavailable");
                return Err(());
            };
            return Ok(Name { symbol, span });
        }
        self.name()
    }
    fn path(&mut self) -> Parsed<Vec<Name>> {
        let mut path = vec![self.name()?];
        while self.at(T::ColonColon) && matches!(self.peek(1), T::Ident(_)) {
            self.bump();
            path.push(self.name()?);
        }
        Ok(path)
    }
    fn span_from(&self, start: Span) -> Span {
        start.join(self.previous)
    }
    fn enter(&mut self) -> Parsed<()> {
        if self.depth >= 128 {
            self.error("E-PARSE-DEPTH", "syntax nesting exceeds 128 levels");
            Err(())
        } else {
            self.depth += 1;
            Ok(())
        }
    }

    fn declaration_path(&mut self) -> Parsed<Vec<Name>> {
        let path = self.path()?;
        if self.at(T::Dot) {
            self.error("E-PARSE-PATH", "module and import paths use '::', not '.'");
            return Err(());
        }
        Ok(path)
    }

    fn recover(&mut self, inside: bool) {
        let mut depth = 0_usize;
        while !self.at(T::Eof) {
            if depth == 0 {
                if self.eat(T::Semicolon) {
                    return;
                }
                if self.at(T::RightBrace) {
                    if !inside {
                        self.bump();
                    }
                    return;
                }
            }
            match self.bump().kind {
                T::LeftBrace => depth += 1,
                T::RightBrace => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return;
                    }
                }
                _ => {}
            }
        }
    }

    fn attributes(&mut self) -> Parsed<Vec<Attribute>> {
        let mut attributes = Vec::new();
        while self.eat(T::At) {
            let start = self.previous;
            let name = self.name()?;
            let mut arguments = Vec::new();
            let mut expression = None;
            let mut drop_types = Vec::new();
            if self.eat(T::LeftParen) {
                if self.symbols.get(name.symbol) == "align" {
                    let begin = self.position;
                    expression = Some(self.expression()?);
                    arguments.extend_from_slice(&self.tokens[begin..self.position]);
                    self.expect(T::RightParen)?;
                } else {
                    arguments = self.attribute_tokens()?;
                    if self.symbols.get(name.symbol) == "effects" {
                        drop_types = self.effect_drop_types(&arguments)?;
                    }
                }
            }
            attributes.push(Attribute {
                name,
                arguments,
                expression,
                drop_types,
                span: self.span_from(start),
            });
        }
        Ok(attributes)
    }

    fn attribute_tokens(&mut self) -> Parsed<Vec<Token>> {
        let mut arguments = Vec::new();
        let mut closers = vec![T::RightParen];
        while !closers.is_empty() && !self.at(T::Eof) {
            let token = self.bump();
            match token.kind {
                T::LeftParen => closers.push(T::RightParen),
                T::LeftBrace => closers.push(T::RightBrace),
                T::LeftBracket => closers.push(T::RightBracket),
                T::RightParen | T::RightBrace | T::RightBracket
                    if closers.pop() != Some(token.kind) =>
                {
                    self.error("E-PARSE-001", "mismatched attribute delimiter");
                    return Err(());
                }
                _ => {}
            }
            if !closers.is_empty() {
                arguments.push(token);
            }
        }
        if !closers.is_empty() {
            self.error("E-PARSE-001", "unterminated attribute");
            return Err(());
        }
        Ok(arguments)
    }

    fn visibility(&mut self) -> Parsed<Visibility> {
        if !self.eat_kw(K::Pub) {
            return Ok(Visibility::Private);
        }
        if self.eat(T::LeftParen) {
            self.expect(T::Keyword(K::Package))?;
            self.expect(T::RightParen)?;
            Ok(Visibility::Package)
        } else {
            Ok(Visibility::Public)
        }
    }

    fn item(&mut self) -> Parsed<ItemId> {
        let start = self.current().span;
        let mut where_clause = Vec::new();
        let attributes = self.attributes()?;
        let visibility = self.visibility()?;
        let (name, kind) = if self.eat_kw(K::StaticAssert) {
            (None, ItemKind::StaticAssert(self.static_assert(start)?))
        } else if self.eat_kw(K::Effect) {
            let (name, paths) = self.effect_alias()?;
            (Some(name), ItemKind::EffectAlias(paths))
        } else if self.eat_kw(K::Type) {
            let name = self.name()?;
            if self.parameter_scope == ParameterScope::Method {
                let target = self.eat(T::Equal).then(|| self.ty()).transpose()?;
                self.expect(T::Semicolon)?;
                (Some(name), ItemKind::AssociatedType(target))
            } else {
                let generics = self.generics()?;
                where_clause = self.where_clause()?;
                self.expect(T::Equal)?;
                let target = self.ty()?;
                self.expect(T::Semicolon)?;
                (Some(name), ItemKind::TypeAlias { generics, target })
            }
        } else if self.kw(K::Struct) || self.kw(K::Union) {
            let union = self.eat_kw(K::Union);
            if !union {
                self.bump();
            }
            let name = self.name()?;
            let generics = self.generics()?;
            where_clause = self.where_clause()?;
            let (fields, assertions) = self.record_fields()?;
            self.reject_aggregate_semicolon();
            (
                Some(name),
                ItemKind::Record {
                    union,
                    generics,
                    fields,
                    assertions,
                },
            )
        } else if self.eat_kw(K::Enum) {
            let name = self.name()?;
            let generics = self.generics()?;
            where_clause = self.where_clause()?;
            let variants = self.enum_variants()?;
            self.reject_aggregate_semicolon();
            (Some(name), ItemKind::Enum { generics, variants })
        } else if self.eat_kw(K::Trait) {
            let name = self.name()?;
            let generics = self.generics()?;
            let bounds = self.bounds()?;
            where_clause = self.where_clause()?;
            let methods = self.item_block(ParameterScope::Method)?;
            (
                Some(name),
                ItemKind::Trait {
                    generics,
                    bounds,
                    methods,
                },
            )
        } else if self.eat_kw(K::Impl) {
            {
                let (kind, predicates) = self.implementation(false)?;
                where_clause = predicates;
                (None, kind)
            }
        } else if self.eat_kw(K::Contract) {
            if self.eat_kw(K::Impl) {
                {
                    let (kind, predicates) = self.implementation(true)?;
                    where_clause = predicates;
                    (None, kind)
                }
            } else {
                let name = self.name()?;
                let generics = self.generics()?;
                let (parameters, variadic) = self.parameters(ParameterScope::Function)?;
                where_clause = self.where_clause()?;
                if variadic {
                    self.error("E-PARSE-001", "contracts cannot be variadic");
                    return Err(());
                }
                self.expect(T::LeftBrace)?;
                let mut requirements = Vec::new();
                while self.eat_kw(K::Requires) {
                    requirements.push(self.required_parentheses(ParenthesisSite::Requires)?);
                    self.expect(T::Semicolon)?;
                }
                self.expect(T::RightBrace)?;
                (
                    Some(name),
                    ItemKind::Contract {
                        generics,
                        parameters,
                        requirements,
                    },
                )
            }
        } else if self.eat_kw(K::Extern) {
            let token = self.expect(T::String)?;
            let abi = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::String), token.span);
            let items = self.item_block(ParameterScope::Function)?;
            (None, ItemKind::Extern { abi, items })
        } else {
            let constant = self.eat_kw(K::Const);
            let result = self.ty()?;
            let name = if self.parameter_scope == ParameterScope::Method {
                self.method_name()?
            } else {
                self.name()?
            };
            let generics = self.generics()?;
            if self.at(T::LeftParen) {
                let (parameters, variadic) = self.parameters(self.parameter_scope)?;
                where_clause = self.where_clause()?;
                let clauses = self.clauses()?;
                let body = if self.eat(T::Semicolon) {
                    None
                } else {
                    Some(self.block()?)
                };
                (
                    Some(name),
                    ItemKind::Function(Function {
                        constant,
                        generics,
                        parameters,
                        result,
                        clauses,
                        body,
                        variadic,
                    }),
                )
            } else {
                if !generics.is_empty() {
                    self.error("E-PARSE-001", "global bindings cannot be generic");
                    return Err(());
                }
                let initializer = if self.eat(T::Equal) {
                    Some(self.expression()?)
                } else {
                    None
                };
                self.expect(T::Semicolon)?;
                (
                    Some(name),
                    ItemKind::Global(Variable {
                        constant,
                        name,
                        ty: result,
                        initializer,
                    }),
                )
            }
        };
        Ok(self.ast.add_item(Item {
            name,
            visibility,
            attributes,
            where_clause,
            kind,
            span: self.span_from(start),
        }))
    }

    fn fields(&mut self) -> Parsed<Vec<Field>> {
        let (fields, assertions) = self.record_fields()?;
        if !assertions.is_empty() {
            self.error(
                "E-PARSE-001",
                "static_assert is not allowed in a variant field list",
            );
            return Err(());
        }
        Ok(fields)
    }

    fn record_fields(&mut self) -> Parsed<(Vec<Field>, Vec<StaticAssert>)> {
        self.expect(T::LeftBrace)?;
        let mut fields = Vec::new();
        let mut assertions = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            if self.kw(K::StaticAssert) {
                let start = self.bump().span;
                assertions.push(self.static_assert(start)?);
                continue;
            }
            let attributes = self.attributes()?;
            let visibility = self.visibility()?;
            let ty = self.ty()?;
            let name = self.name()?;
            self.expect(T::Semicolon)?;
            fields.push(Field {
                attributes,
                name,
                ty,
                visibility,
            });
        }
        self.expect(T::RightBrace)?;
        Ok((fields, assertions))
    }

    fn static_assert(&mut self, start: Span) -> Parsed<StaticAssert> {
        self.expect(T::LeftParen)?;
        let condition = self.expression()?;
        let message = if self.eat(T::Comma) {
            let token = self.expect(T::String)?;
            Some(
                self.ast
                    .add_expr(ExprKind::Literal(LiteralKind::String), token.span),
            )
        } else {
            None
        };
        self.expect(T::RightParen)?;
        self.expect(T::Semicolon)?;
        Ok(StaticAssert {
            condition,
            message,
            span: self.span_from(start),
        })
    }

    fn reject_aggregate_semicolon(&mut self) {
        if self.at(T::Semicolon) {
            self.error(
                "E-PARSE-ITEM-END",
                "struct and enum definitions do not end with ';'",
            );
            self.bump();
        }
    }

    fn item_block(&mut self, scope: ParameterScope) -> Parsed<Vec<ItemId>> {
        self.enter()?;
        let previous = std::mem::replace(&mut self.parameter_scope, scope);
        let result = self.item_block_inner();
        self.parameter_scope = previous;
        self.depth -= 1;
        result
    }
    fn item_block_inner(&mut self) -> Parsed<Vec<ItemId>> {
        self.expect(T::LeftBrace)?;
        let mut items = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            match self.item() {
                Ok(item) => items.push(item),
                Err(()) => self.recover(true),
            }
        }
        self.expect(T::RightBrace)?;
        Ok(items)
    }
    fn implementation(&mut self, trusted: bool) -> Parsed<(ItemKind, Vec<WherePredicate>)> {
        let generics = self.generics()?;
        let negative = self.eat(T::Bang);
        if negative && trusted {
            self.error(
                "E-IMPL-POLARITY",
                "negative impls are restrictions and cannot use `contract impl` or `because`",
            );
            return Err(());
        }
        let first = self.ty()?;
        let (trait_type, target) = if self.eat_kw(K::For) {
            (Some(first), self.ty()?)
        } else {
            (None, first)
        };
        let where_clause = self.where_clause()?;
        let (trusted_reason, methods) = if trusted {
            self.expect(T::Keyword(K::Because))?;
            let token = self.expect(T::String)?;
            let reason = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::String), token.span);
            self.expect(T::Semicolon)?;
            (Some(reason), Vec::new())
        } else {
            (None, self.item_block(ParameterScope::Method)?)
        };
        Ok((
            ItemKind::Impl {
                negative,
                generics,
                trait_type,
                target,
                methods,
                trusted_reason,
            },
            where_clause,
        ))
    }

    fn generics(&mut self) -> Parsed<Vec<GenericParam>> {
        let mut generics = Vec::new();
        if self.eat(T::Less) {
            while !self.at_gt() && !self.at(T::Eof) {
                if let T::Lifetime(symbol) = self.current().kind {
                    generics.push(GenericParam::Lifetime(Name {
                        symbol,
                        span: self.bump().span,
                    }));
                } else if self.eat_kw(K::Effect) {
                    generics.push(GenericParam::Effect(self.name()?));
                } else if self.eat_kw(K::Const) {
                    let ty = self.ty()?;
                    let name = self.name()?;
                    generics.push(GenericParam::Const { name, ty });
                } else {
                    let name = self.name()?;
                    let bounds = self.bounds()?;
                    generics.push(GenericParam::Type { name, bounds });
                }
                if !self.eat(T::Comma) {
                    break;
                }
            }
            self.close_gt()?;
        }
        Ok(generics)
    }
    fn enum_variants(&mut self) -> Parsed<Vec<Variant>> {
        self.expect(T::LeftBrace)?;
        let mut variants = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            variants.push(self.enum_variant()?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBrace)?;
        Ok(variants)
    }

    fn enum_variant(&mut self) -> Parsed<Variant> {
        let name = self.name()?;
        let mut fields = Vec::new();
        let mut named_fields = None;
        if self.eat(T::LeftParen) {
            if self.at(T::RightParen) {
                report(self.diagnostics,Diagnostic::error("E-PARSE-ENUM-PAYLOAD", "an empty positional enum payload is not part of S1",name.span.join(self.current().span))
                    .help("use the unit variant name without parentheses, or use `Name {}` for an empty named payload"));
                return Err(());
            }
            while !self.at(T::RightParen) && !self.at(T::Eof) {
                fields.push(self.ty()?);
                if !self.eat(T::Comma) {
                    break;
                }
            }
            self.expect(T::RightParen)?;
        } else if self.at(T::LeftBrace) {
            named_fields = Some(self.fields()?);
        }
        let discriminant = if self.eat(T::Equal) {
            Some(self.expression()?)
        } else {
            None
        };
        Ok(Variant {
            name,
            fields,
            named_fields,
            discriminant,
        })
    }

    fn bounds(&mut self) -> Parsed<Vec<TypeId>> {
        let mut bounds = Vec::new();
        if self.eat(T::Colon) {
            loop {
                bounds.push(self.ty()?);
                if !self.eat(T::Plus) {
                    break;
                }
            }
        }
        Ok(bounds)
    }
    fn clauses(&mut self) -> Parsed<Vec<Clause>> {
        let mut clauses = Vec::new();
        while self.kw(K::Requires) || self.kw(K::Ensures) {
            let kind = if self.eat_kw(K::Requires) {
                ClauseKind::Requires
            } else {
                self.bump();
                ClauseKind::Ensures
            };
            if kind == ClauseKind::Requires
                && clauses
                    .last()
                    .is_some_and(|c: &Clause| c.kind == ClauseKind::Ensures)
            {
                self.error(
                    "E-PARSE-CLAUSE",
                    "requires clauses must precede ensures clauses",
                );
                return Err(());
            }
            clauses.push(Clause {
                kind,
                predicate: self.required_parentheses(match kind {
                    ClauseKind::Requires => ParenthesisSite::Requires,
                    ClauseKind::Ensures => ParenthesisSite::Ensures,
                })?,
            });
        }
        Ok(clauses)
    }

    fn block(&mut self) -> Parsed<Block> {
        self.enter()?;
        let result = self.block_inner();
        self.depth -= 1;
        result
    }
    fn block_inner(&mut self) -> Parsed<Block> {
        let start = self.expect(T::LeftBrace)?.span;
        let mut statements = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            let position = (self.position, self.pending);
            match self.statement() {
                Ok(statement) => statements.push(statement),
                Err(()) => self.recover(true),
            }
            if position == (self.position, self.pending) && !self.at(T::RightBrace) {
                self.bump();
            }
        }
        self.expect(T::RightBrace)?;
        Ok(Block {
            statements,
            span: self.span_from(start),
        })
    }

    fn statement(&mut self) -> Parsed<StmtId> {
        self.enter()?;
        let result = self.statement_inner();
        self.depth -= 1;
        result
    }
    fn statement_inner(&mut self) -> Parsed<StmtId> {
        let start = self.current().span;
        let kind = if self.eat_kw(K::StaticAssert) {
            StmtKind::StaticAssert(self.static_assert(start)?)
        } else if self.at(T::LeftBrace) {
            StmtKind::Block(self.block()?)
        } else if self.eat_kw(K::Return) {
            let value = if self.at(T::Semicolon) {
                None
            } else {
                Some(self.expression()?)
            };
            self.expect(T::Semicolon)?;
            StmtKind::Return(value)
        } else if self.eat_kw(K::If) {
            return self.if_chain(start);
        } else if self.eat_kw(K::While) {
            if self.kw(K::Let) {
                return self.while_let(start);
            }
            let condition = self.condition()?;
            StmtKind::While {
                condition,
                body: self.block()?,
            }
        } else if self.kw(K::For) && self.peek(1) != T::Less && self.eat_kw(K::For) {
            self.for_statement()?
        } else if self.eat_kw(K::Scope) {
            let name = if matches!(self.current().kind, T::Ident(_)) {
                Some(self.name()?)
            } else {
                None
            };
            StmtKind::Scope {
                name,
                body: self.block()?,
            }
        } else if self.eat_kw(K::Contract) {
            StmtKind::Contract(self.block()?)
        } else if self.eat_kw(K::Defer) {
            self.defer_statement()?
        } else if self.eat_kw(K::Assume) {
            let predicate = self.required_parentheses(ParenthesisSite::Assume)?;
            self.expect(T::Keyword(K::Because))?;
            let token = self.expect(T::String)?;
            let reason = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::String), token.span);
            self.expect(T::Semicolon)?;
            StmtKind::Assume { predicate, reason }
        } else if self.eat_kw(K::Break) {
            self.expect(T::Semicolon)?;
            StmtKind::Break
        } else if self.eat_kw(K::Continue) {
            self.expect(T::Semicolon)?;
            StmtKind::Continue
        } else if self.eat(T::Semicolon) {
            StmtKind::Empty
        } else if self.looks_like_variable() {
            let variable = self.variable()?;
            self.statement_end()?;
            StmtKind::Variable(variable)
        } else {
            let kind = self.expression_statement()?;
            self.statement_end()?;
            kind
        };
        Ok(self.ast.add_stmt(kind, self.span_from(start)))
    }
    fn statement_end(&mut self) -> Parsed<()> {
        if self.expect(T::Semicolon).is_ok() || self.at(T::RightBrace) {
            Ok(())
        } else {
            Err(())
        }
    }
    fn condition(&mut self) -> Parsed<ExprId> {
        self.expect(T::LeftParen)?;
        let condition = self.expression()?;
        self.expect(T::RightParen)?;
        Ok(condition)
    }
    fn variable(&mut self) -> Parsed<Variable> {
        let constant = self.eat_kw(K::Const);
        let ty = self.ty()?;
        let name = self.name()?;
        let initializer = if self.eat(T::Equal) {
            Some(self.expression()?)
        } else {
            None
        };
        Ok(Variable {
            constant,
            name,
            ty,
            initializer,
        })
    }
    fn expression_statement(&mut self) -> Parsed<StmtKind> {
        let target = self.expression()?;
        self.assignment_statement(target)
    }
    fn assignment_statement(&mut self, target: ExprId) -> Parsed<StmtKind> {
        let operation = match self.current().kind {
            T::Equal => Some(None),
            T::PlusEqual => Some(Some(BinaryOp::Add)),
            T::MinusEqual => Some(Some(BinaryOp::Subtract)),
            T::StarEqual => Some(Some(BinaryOp::Multiply)),
            T::SlashEqual => Some(Some(BinaryOp::Divide)),
            T::PercentEqual => Some(Some(BinaryOp::Remainder)),
            T::AmpEqual => Some(Some(BinaryOp::BitAnd)),
            T::PipeEqual => Some(Some(BinaryOp::BitOr)),
            T::CaretEqual => Some(Some(BinaryOp::BitXor)),
            T::ShiftLeftEqual => Some(Some(BinaryOp::ShiftLeft)),
            T::ShiftRightEqual => Some(Some(BinaryOp::ShiftRight)),
            _ => None,
        };
        if let Some(op) = operation {
            self.bump();
            Ok(StmtKind::Assign {
                target,
                op,
                value: self.expression()?,
            })
        } else {
            Ok(StmtKind::Expression(target))
        }
    }
    fn for_statement(&mut self) -> Parsed<StmtKind> {
        self.expect(T::LeftParen)?;
        let initialize = if self.eat(T::Semicolon) {
            None
        } else {
            let start = self.current().span;
            let kind = if self.looks_like_variable() {
                let variable = self.variable()?;
                if self.eat_kw(K::In) {
                    let iterable = self.expression()?;
                    self.expect(T::RightParen)?;
                    return Ok(StmtKind::ForIn {
                        variable,
                        iterable,
                        body: self.block()?,
                    });
                }
                StmtKind::Variable(variable)
            } else {
                self.expression_statement()?
            };
            self.expect(T::Semicolon)?;
            Some(self.ast.add_stmt(kind, self.span_from(start)))
        };
        let condition = if self.eat(T::Semicolon) {
            None
        } else {
            let condition = self.expression()?;
            self.expect(T::Semicolon)?;
            Some(condition)
        };
        let update = if self.at(T::RightParen) {
            None
        } else {
            let start = self.current().span;
            let kind = self.expression_statement()?;
            Some(self.ast.add_stmt(kind, self.span_from(start)))
        };
        self.expect(T::RightParen)?;
        Ok(StmtKind::For {
            initialize,
            condition,
            update,
            body: self.block()?,
        })
    }

    fn looks_like_variable(&self) -> bool {
        if self.kw(K::Const) || self.kw(K::Auto) {
            return true;
        }
        let Some(index) = self.skip_type(0, 0) else {
            return false;
        };
        matches!(self.peek(index), T::Ident(_))
    }
    fn if_chain(&mut self, mut start: Span) -> Parsed<StmtId> {
        let mut arms = Vec::new();
        let mut otherwise = loop {
            if self.kw(K::Let) {
                break Some(self.if_let(start)?);
            }
            let condition = self.condition()?;
            let then_block = self.block()?;
            arms.push((start, condition, then_block));
            if !self.eat_kw(K::Else) {
                break None;
            }
            if self.kw(K::If) {
                start = self.bump().span;
                continue;
            }
            if !self.at(T::LeftBrace) {
                self.error("E-PARSE-001", "else requires a block or if");
                return Err(());
            }
            break Some(self.statement()?);
        };
        let end = self.previous;
        for (start, condition, then_block) in arms.into_iter().rev() {
            otherwise = Some(self.ast.add_stmt(
                StmtKind::If {
                    condition,
                    then_block,
                    otherwise,
                },
                start.join(end),
            ));
        }
        let Some(statement) = otherwise else {
            self.error("E-PARSE-001", "incomplete if chain");
            return Err(());
        };
        Ok(statement)
    }

    fn expression(&mut self) -> Parsed<ExprId> {
        self.expression_mode(Mode::NORMAL)
    }
    fn expression_mode(&mut self, mode: Mode) -> Parsed<ExprId> {
        self.expression_bp(0, mode)
    }
    fn expression_bp(&mut self, minimum: u8, mode: Mode) -> Parsed<ExprId> {
        self.enter()?;
        let result = self.expression_inner(minimum, mode);
        self.depth -= 1;
        result
    }
    fn expression_inner(&mut self, minimum: u8, mode: Mode) -> Parsed<ExprId> {
        let left = self.prefix(mode)?;
        self.remaining_expression(left, minimum, mode)
    }
    fn remaining_expression(&mut self, left: ExprId, minimum: u8, mode: Mode) -> Parsed<ExprId> {
        let value = self.expression_suffix(left, minimum, mode)?;
        if minimum == 0 && self.at(T::PipeGreater) {
            return self.pipeline(value, mode);
        }
        Ok(value)
    }
    fn expression_suffix(&mut self, mut left: ExprId, minimum: u8, mode: Mode) -> Parsed<ExprId> {
        loop {
            let start = self.ast.expr(left).span;
            if minimum <= 23 {
                if mode.record
                    && self.at(T::LeftBrace)
                    && let ExprKind::TypeMember { owner, name } = self.ast.expr(left).kind
                {
                    left = self.record_initializer(
                        RecordTarget::Variant { owner, name },
                        start,
                        mode,
                    )?;
                    continue;
                }
                if self.at(T::LeftParen) {
                    let arguments = self.arguments()?;
                    left = self.ast.add_expr(
                        ExprKind::Call {
                            callee: left,
                            type_arguments: Vec::new(),
                            arguments,
                        },
                        self.span_from(start),
                    );
                    continue;
                }
                if self.at(T::ColonColon) && self.peek(1) == T::Less {
                    self.eat(T::ColonColon);
                    let type_arguments = self.type_arguments()?;
                    if self.eat(T::ColonColon) {
                        left = self.type_member(left, type_arguments, start)?;
                        continue;
                    }
                    if mode.record && self.at(T::LeftBrace) {
                        let owner = self.instantiated_owner(left, type_arguments, start)?;
                        left = self.record_initializer(RecordTarget::Type(owner), start, mode)?;
                        continue;
                    }
                    if !self.at(T::LeftParen) {
                        left = self.ast.add_expr(
                            ExprKind::FunctionValue {
                                callee: left,
                                arguments: type_arguments,
                            },
                            self.span_from(start),
                        );
                        continue;
                    }
                    let arguments = self.arguments()?;
                    left = self.ast.add_expr(
                        ExprKind::Call {
                            callee: left,
                            type_arguments,
                            arguments,
                        },
                        self.span_from(start),
                    );
                    continue;
                }
                if self.eat(T::Dot) {
                    let Ok(name) = self.method_name() else {
                        // Preserve the typed receiver in a recoverable tree,
                        // while still diagnosing the missing name.
                        break;
                    };
                    left = self
                        .ast
                        .add_expr(ExprKind::Field { base: left, name }, self.span_from(start));
                    continue;
                }
                if self.eat(T::LeftBracket) {
                    let index = self.expression()?;
                    self.expect(T::RightBracket)?;
                    left = self
                        .ast
                        .add_expr(ExprKind::Index { base: left, index }, self.span_from(start));
                    continue;
                }
                if !mode.stop_try && self.eat(T::Question) {
                    left = self.ast.add_expr(
                        ExprKind::Try {
                            value: left,
                            question: Some(self.previous),
                        },
                        self.span_from(start),
                    );
                    continue;
                }
            }
            let Some((power, op)) = binary(self.current().kind) else {
                if minimum <= 20 && self.eat_kw(K::As) {
                    let target = self.ty()?;
                    left = self.ast.add_expr(
                        ExprKind::Cast {
                            value: left,
                            target,
                        },
                        self.span_from(start),
                    );
                    continue;
                }
                break;
            };
            if power < minimum {
                break;
            }
            if comparison(op)
                && matches!(self.ast.expr(left).kind, ExprKind::Binary { op: previous, .. } if comparison(previous))
            {
                self.error(
                    "E-PARSE-CHAIN",
                    "comparison chains require explicit grouping or &&",
                );
                return Err(());
            }
            self.bump();
            let right = self.expression_bp(power + 1, mode)?;
            if comparison(op)
                && matches!(self.ast.expr(right).kind, ExprKind::Binary { op: following, .. } if comparison(following))
            {
                self.error(
                    "E-PARSE-CHAIN",
                    "comparison chains require explicit grouping or &&",
                );
                return Err(());
            }
            left = self.ast.add_expr(
                ExprKind::Binary { op, left, right },
                start.join(self.ast.expr(right).span),
            );
        }
        Ok(left)
    }
    fn value_block(&mut self) -> Parsed<ExprId> {
        let (body, value) = self.value_block_parts()?;
        let span = body.span;
        Ok(self.ast.add_expr(ExprKind::Block { body, value }, span))
    }

    fn value_block_parts(&mut self) -> Parsed<(Block, Option<ExprId>)> {
        self.enter()?;
        let result = self.value_block_inner();
        self.depth -= 1;
        result
    }

    fn value_block_inner(&mut self) -> Parsed<(Block, Option<ExprId>)> {
        let start = self.expect(T::LeftBrace)?.span;
        let mut statements = Vec::new();
        let mut tail = None;
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            if self.value_statement_start() {
                statements.push(self.statement()?);
                continue;
            }
            let value = if self.kw(K::If) {
                let value = self.if_expression(IfPosition::Statement)?;
                self.remaining_expression(value, 0, Mode::NORMAL)?
            } else {
                self.expression()?
            };
            let kind = &self.ast.expr(value).kind;
            let missing_else = matches!(kind, ExprKind::If { no: None, .. });
            let structured = matches!(kind, ExprKind::If { .. } | ExprKind::Block { .. });
            if self.at(T::RightBrace) && !missing_else {
                tail = Some(value);
                break;
            }
            let statement = self.assignment_statement(value)?;
            if !structured || !matches!(statement, StmtKind::Expression(_)) {
                self.expect(T::Semicolon)?;
            } else {
                self.eat(T::Semicolon);
            }
            let span = self.ast.expr(value).span.join(self.previous);
            statements.push(self.ast.add_stmt(statement, span));
        }
        self.expect(T::RightBrace)?;
        let span = self.span_from(start);
        let body = Block { statements, span };
        Ok((body, tail))
    }

    fn value_statement_start(&self) -> bool {
        self.looks_like_variable()
            || matches!(
                self.current().kind,
                T::Semicolon
                    | T::Keyword(
                        K::Return
                            | K::While
                            | K::For
                            | K::Scope
                            | K::Contract
                            | K::Defer
                            | K::Assume
                            | K::Break
                            | K::Continue
                            | K::StaticAssert
                    )
            )
    }

    fn if_expression(&mut self, position: IfPosition) -> Parsed<ExprId> {
        let mut arms = Vec::new();
        let mut no = loop {
            let start = self.expect(T::Keyword(K::If))?.span;
            if self.kw(K::Let) {
                break Some(self.if_let_value(start, position)?);
            }
            let condition = self.condition()?;
            let yes = self.value_block()?;
            arms.push((start, condition, yes));
            if !self.eat_kw(K::Else) {
                if position == IfPosition::Value {
                    self.error(
                        "E-IF-ELSE",
                        "a value-producing if expression requires an else branch",
                    );
                    return Err(());
                }
                break None;
            }
            if self.kw(K::If) {
                continue;
            }
            break Some(self.value_block()?);
        };
        let end = self.previous;
        for (start, condition, yes) in arms.into_iter().rev() {
            no = Some(
                self.ast
                    .add_expr(ExprKind::If { condition, yes, no }, start.join(end)),
            );
        }
        let Some(expr) = no else {
            self.error("E-PARSE-001", "incomplete if expression");
            return Err(());
        };
        Ok(expr)
    }

    fn type_member(
        &mut self,
        owner: ExprId,
        arguments: Vec<GenericArg>,
        start: Span,
    ) -> Parsed<ExprId> {
        let owner = self.instantiated_owner(owner, arguments, start)?;
        let name = self.name()?;
        Ok(self
            .ast
            .add_expr(ExprKind::TypeMember { owner, name }, self.span_from(start)))
    }

    fn instantiated_owner(
        &mut self,
        owner: ExprId,
        arguments: Vec<GenericArg>,
        start: Span,
    ) -> Parsed<TypeId> {
        let ExprKind::Path(path) = &self.ast.expr(owner).kind else {
            self.error(
                "E-PARSE-TYPE-PATH",
                "generic owner arguments require a nominal type path",
            );
            return Err(());
        };
        let path = path.clone();
        Ok(self
            .ast
            .add_type(TypeKind::Path { path, arguments }, self.span_from(start)))
    }
    fn reject_spawn_operand(&mut self, spawn: Span, operand: ExprId) {
        let original = self.ast.expr(operand).span;
        let operand = self.ast.ungrouped_expr(operand);
        let mut diagnostic = Diagnostic::error(
            "E-PARSE-SPAWN",
            "spawn requires a call expression",
            operand.span,
        )
        .primary_label("expected a call as the operand of `spawn`");
        if let ExprKind::Try {
            value,
            question: Some(question),
        } = operand.kind
        {
            let call = self.ast.ungrouped_expr(value);
            if matches!(call.kind, ExprKind::Call { .. }) {
                diagnostic = Diagnostic::error(
                    "E-PARSE-SPAWN",
                    "spawn cannot take a propagation expression as its operand",
                    question,
                )
                .primary_label("this propagates the call's error inside the spawn operand")
                .advise(
                    spawn.join(original),
                    Some(call.span),
                    "(spawn ",
                    ")?",
                    "propagate the task creation error",
                );
            }
        }
        report(self.diagnostics, diagnostic);
    }

    fn prefix(&mut self, mode: Mode) -> Parsed<ExprId> {
        let token = self.current();
        let literal = match token.kind {
            T::Integer => Some(LiteralKind::Integer),
            T::Float => Some(LiteralKind::Float),
            T::String => Some(LiteralKind::String),
            T::Char => Some(LiteralKind::Char),
            T::Keyword(K::True) => Some(LiteralKind::Bool(true)),
            T::Keyword(K::False) => Some(LiteralKind::Bool(false)),
            T::Keyword(K::Null) => Some(LiteralKind::Null),
            _ => None,
        };
        if let Some(literal) = literal {
            self.bump();
            return Ok(self.ast.add_expr(ExprKind::Literal(literal), token.span));
        }
        let unary = match token.kind {
            T::Minus => Some(UnaryOp::Negate),
            T::Plus => Some(UnaryOp::Positive),
            T::Bang => Some(UnaryOp::Not),
            T::Tilde => Some(UnaryOp::BitNot),
            T::Star => Some(UnaryOp::Dereference),
            T::Amp | T::AmpAmp => Some(UnaryOp::Borrow),
            T::Keyword(K::Move) => Some(UnaryOp::Move),
            T::Keyword(K::Spawn) => Some(UnaryOp::Spawn),
            _ => None,
        };
        if let Some(mut op) = unary {
            if op == UnaryOp::Borrow {
                self.eat_reference();
            } else {
                self.bump();
            }
            if op == UnaryOp::Borrow && self.eat_kw(K::Mut) {
                op = UnaryOp::BorrowMut;
            }
            let operand = self.expression_bp(
                21,
                Mode {
                    stop_try: op == UnaryOp::Spawn || mode.stop_try,
                    ..mode
                },
            )?;
            if op == UnaryOp::Spawn && !matches!(self.ast.expr(operand).kind, ExprKind::Call { .. })
            {
                self.reject_spawn_operand(token.span, operand);
                return Err(());
            }
            return Ok(self
                .ast
                .add_expr(ExprKind::Unary { op, operand }, self.span_from(token.span)));
        }
        match token.kind {
            T::Ident(_) => {
                let path = self.path()?;
                if mode.record && self.at(T::LeftBrace) {
                    self.record_initializer(RecordTarget::Path(path), token.span, mode)
                } else {
                    Ok(self
                        .ast
                        .add_expr(ExprKind::Path(path), self.span_from(token.span)))
                }
            }
            T::LeftParen => self.group_or_unit(),
            T::FormatStart => self.format_expression(mode),
            T::LeftBrace => self.value_block(),
            T::Keyword(K::Try) => {
                let start = self.bump().span;
                let body = self.value_block()?;
                Ok(self
                    .ast
                    .add_expr(ExprKind::TryBlock(body), self.span_from(start)))
            }
            T::Keyword(K::If) => self.if_expression(IfPosition::Value),
            T::LeftBracket => self.array_or_closure(mode),
            T::Keyword(K::Match) => self.match_expression(mode),
            _ => {
                self.error("E-PARSE-001", "expected an expression");
                Err(())
            }
        }
    }
    fn arguments(&mut self) -> Parsed<Vec<ExprId>> {
        self.expect(T::LeftParen)?;
        let mut arguments = Vec::new();
        while !matches!(
            self.current().kind,
            T::RightParen | T::Semicolon | T::RightBrace | T::Eof
        ) {
            arguments.push(self.expression()?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        if self.expect(T::RightParen).is_err()
            && !matches!(self.current().kind, T::Semicolon | T::RightBrace | T::Eof)
        {
            return Err(());
        }
        Ok(arguments)
    }
    fn array_or_closure(&mut self, mode: Mode) -> Parsed<ExprId> {
        let start = self.current().span;
        let closure = self
            .skip_delimited(0, T::LeftBracket, T::RightBracket)
            .is_some_and(|end| self.peek(end) == T::LeftParen);
        self.bump();
        if closure {
            return self.closure_expression(start);
        }
        let mut elements = Vec::new();
        while !self.at(T::RightBracket) && !self.at(T::Eof) {
            elements.push(self.expression_mode(mode)?);
            if elements.len() == 1 && self.eat(T::Semicolon) {
                let count = self.expression_mode(mode)?;
                self.expect(T::RightBracket)?;
                return Ok(self.ast.add_expr(
                    ExprKind::Repeat {
                        value: elements[0],
                        count,
                    },
                    self.span_from(start),
                ));
            }
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBracket)?;
        Ok(self
            .ast
            .add_expr(ExprKind::Array(elements), self.span_from(start)))
    }
    fn match_expression(&mut self, mode: Mode) -> Parsed<ExprId> {
        let start = self.bump().span;
        let value = self.required_parentheses(ParenthesisSite::MatchSubject)?;
        self.expect(T::LeftBrace)?;
        let mut arms = Vec::new();
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            let pattern = self.pattern()?;
            let guard = if self.eat_kw(K::If) {
                Some(self.required_parentheses(ParenthesisSite::MatchGuard)?)
            } else {
                None
            };
            self.expect(T::FatArrow)?;
            let value = self.expression_mode(mode)?;
            arms.push(MatchArm {
                pattern,
                guard,
                value,
            });
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBrace)?;
        Ok(self
            .ast
            .add_expr(ExprKind::Match { value, arms }, self.span_from(start)))
    }
    fn pattern(&mut self) -> Parsed<Pattern> {
        self.enter()?;
        let result = self.pattern_inner();
        self.depth -= 1;
        result
    }
    fn pattern_inner(&mut self) -> Parsed<Pattern> {
        let first = self.range_pattern()?;
        if !self.eat(T::Pipe) {
            return Ok(first);
        }
        let start = first.span;
        let mut alternatives = vec![first];
        loop {
            alternatives.push(self.range_pattern()?);
            if !self.eat(T::Pipe) {
                break;
            }
        }
        Ok(Pattern {
            kind: PatternKind::Or(alternatives),
            span: self.span_from(start),
        })
    }
    fn atomic_pattern(&mut self) -> Parsed<Pattern> {
        let start = self.current().span;
        let kind = if self.eat_kw(K::Ref) {
            let mutable = self.eat_kw(K::Mut);
            PatternKind::Ref {
                name: self.name()?,
                mutable,
            }
        } else if self.eat(T::Minus) {
            PatternKind::Negative(self.expect(T::Integer)?.span)
        } else if self.eat(T::Underscore) {
            PatternKind::Wildcard
        } else if matches!(self.current().kind, T::Ident(_)) {
            let path = self.path()?;
            if self.at(T::LeftBrace) {
                return self.named_pattern(path, start);
            }
            let mut fields = Vec::new();
            if self.eat(T::LeftParen) {
                while !self.at(T::RightParen) && !self.at(T::Eof) {
                    fields.push(self.pattern()?);
                    if !self.eat(T::Comma) {
                        break;
                    }
                }
                self.expect(T::RightParen)?;
            }
            PatternKind::Path { path, fields }
        } else {
            let kind = match self.current().kind {
                T::Integer => LiteralKind::Integer,
                T::Char => LiteralKind::Char,
                T::Keyword(K::True) => LiteralKind::Bool(true),
                T::Keyword(K::False) => LiteralKind::Bool(false),
                _ => {
                    self.error("E-PARSE-001", "expected a pattern");
                    return Err(());
                }
            };
            self.bump();
            PatternKind::Literal(kind)
        };
        Ok(Pattern {
            kind,
            span: self.span_from(start),
        })
    }
}

fn comparison(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Less
            | BinaryOp::LessEqual
            | BinaryOp::Greater
            | BinaryOp::GreaterEqual
            | BinaryOp::Equal
            | BinaryOp::NotEqual
    )
}
fn binary(token: T) -> Option<(u8, BinaryOp)> {
    use BinaryOp as B;
    Some(match token {
        T::PipePipe => (1, B::Or),
        T::AmpAmp => (3, B::And),
        T::Pipe => (5, B::BitOr),
        T::Caret => (7, B::BitXor),
        T::Amp => (9, B::BitAnd),
        T::EqualEqual => (11, B::Equal),
        T::BangEqual => (11, B::NotEqual),
        T::Less => (13, B::Less),
        T::LessEqual => (13, B::LessEqual),
        T::Greater => (13, B::Greater),
        T::GreaterEqual => (13, B::GreaterEqual),
        T::ShiftLeft => (15, B::ShiftLeft),
        T::ShiftRight => (15, B::ShiftRight),
        T::Plus => (17, B::Add),
        T::Minus => (17, B::Subtract),
        T::Star => (19, B::Multiply),
        T::Slash => (19, B::Divide),
        T::Percent => (19, B::Remainder),
        _ => return None,
    })
}
