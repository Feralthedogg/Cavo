//! Append a single-file parse with local arena and symbol IDs. The parser
//! produces only local syntax references, even for names resolved across files.
use super::*;
use crate::syntax::{format::Spec, token::TokenKind};

struct Placement<'a> {
    file: FileId,
    symbols: &'a [Symbol],
    item: u32,
    expression: u32,
    statement: u32,
    ty: u32,
}

impl Ast {
    pub(crate) fn append_parsed_file(
        &mut self,
        parsed: &Self,
        file: FileId,
        symbols: &[Symbol],
    ) -> ExprId {
        debug_assert_eq!(parsed.modules.len(), 1);
        let placement = Placement {
            file,
            symbols,
            item: arena_base(self.items.len(), parsed.items.len()),
            expression: arena_base(self.expressions.len(), parsed.expressions.len()),
            statement: arena_base(self.statements.len(), parsed.statements.len()),
            ty: arena_base(self.types.len(), parsed.types.len()),
        };
        append(&mut self.modules, &parsed.modules, &placement);
        append(&mut self.items, &parsed.items, &placement);
        append(&mut self.expressions, &parsed.expressions, &placement);
        append(&mut self.statements, &parsed.statements, &placement);
        append(&mut self.types, &parsed.types, &placement);
        ExprId(placement.expression)
    }
}

fn arena_base(length: usize, additional: usize) -> u32 {
    let last = length.saturating_add(additional.saturating_sub(1));
    assert!(last <= u32::MAX as usize, "AST arena limit");
    length as u32
}

fn append<T: Relocate>(output: &mut Vec<T>, source: &[T], placement: &Placement<'_>) {
    output.extend(source.iter().map(|value| value.relocated(placement)));
}

trait Relocate: Sized {
    fn relocated(&self, placement: &Placement<'_>) -> Self;
}

impl<T: Relocate> Relocate for Vec<T> {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        self.iter()
            .map(|value| value.relocated(placement))
            .collect()
    }
}

impl<T: Relocate> Relocate for Option<T> {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        self.as_ref().map(|value| value.relocated(placement))
    }
}

impl<T: Relocate> Relocate for Box<T> {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        Box::new(self.as_ref().relocated(placement))
    }
}

impl<A: Relocate, B: Relocate> Relocate for (A, B) {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        (self.0.relocated(placement), self.1.relocated(placement))
    }
}

macro_rules! arena_ids {
    ($($id:ident => $base:ident),* $(,)?) => {
        $(impl Relocate for $id {
            fn relocated(&self, placement: &Placement<'_>) -> Self {
                Self(self.0 + placement.$base)
            }
        })*
    };
}

arena_ids!(ItemId => item, ExprId => expression, StmtId => statement, TypeId => ty);

impl Relocate for FileId {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        debug_assert_eq!(*self, FileId(0));
        placement.file
    }
}

impl Relocate for Symbol {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        placement.symbols[self.0 as usize]
    }
}

impl Relocate for TokenKind {
    fn relocated(&self, placement: &Placement<'_>) -> Self {
        match self {
            Self::Ident(name) => Self::Ident(name.relocated(placement)),
            Self::Lifetime(name) => Self::Lifetime(name.relocated(placement)),
            kind => *kind,
        }
    }
}

impl Relocate for String {
    fn relocated(&self, _: &Placement<'_>) -> Self {
        self.clone()
    }
}

macro_rules! copied {
    ($($node:ty),* $(,)?) => {
        $(impl Relocate for $node {
            fn relocated(&self, _: &Placement<'_>) -> Self {
                *self
            }
        })*
    };
}

copied!(
    bool,
    u32,
    u64,
    Visibility,
    ClauseKind,
    LiteralKind,
    UnaryOp,
    BinaryOp,
    CaptureMode,
    DeferWhen,
    Spec,
);

// Destructure every field so syntax additions must opt in to relocation.
macro_rules! records {
    ($($node:ident { $($field:ident),* $(,)? })*) => {
        $(impl Relocate for $node {
            fn relocated(&self, placement: &Placement<'_>) -> Self {
                let Self { $($field),* } = self;
                Self { $($field: $field.relocated(placement)),* }
            }
        })*
    };
}

records! {
    Span { file, start, end }
    Name { symbol, span }
    Token { kind, span }
    Module { file, name, declaration, imports, items }
    Import { path, span }
    Attribute { expression, name, arguments, drop_types, span }
    Item { name, visibility, attributes, where_clause, kind, span }
    WherePredicate { subject, bounds, span }
    EffectTokens { tokens, drop_types }
    Function { constant, generics, parameters, result, clauses, body, variadic }
    EffectSyntax { kind, span }
    StaticAssert { condition, message, span }
    Parameter { name, ty, moved }
    Field { attributes, name, ty, visibility }
    Variant { name, fields, named_fields, discriminant }
    Clause { kind, predicate }
    Type { kind, span }
    Expr { kind, span }
    Capture { name, mode }
    MatchArm { pattern, guard, value, binding_span }
    Pattern { kind, span }
    Block { statements, span }
    Stmt { kind, span }
    Variable { constant, name, ty, initializer }
}

macro_rules! variants {
    ($($node:ident {
        $($variant:ident $(($($value:ident),*))? $({$($field:ident),*})?),* $(,)?
    })*) => {
        $(impl Relocate for $node {
            fn relocated(&self, placement: &Placement<'_>) -> Self {
                match self {
                    $(Self::$variant $(($($value),*))? $({$($field),*})? =>
                        Self::$variant $(($($value.relocated(placement)),*))?
                            $({$($field: $field.relocated(placement)),*})?,)*
                }
            }
        })*
    };
}

variants! {
    WhereSubject { Type(ty), Lifetime(name) }
    WhereBound { Type(ty), Lifetime(name), Effects(effects) }
    ItemKind {
        Function(function),
        TypeAlias { generics, target },
        EffectAlias(names),
        Record { union, generics, fields, assertions },
        Enum { generics, variants },
        Trait { generics, bounds, methods },
        AssociatedType(ty),
        Impl { negative, generics, trait_type, target, methods, trusted_reason },
        Contract { generics, parameters, requirements },
        Extern { abi, items },
        Global(variable),
        StaticAssert(assertion),
    }
    GenericParam {
        Type { name, bounds },
        Const { name, ty },
        Lifetime(name),
        Effect(name),
    }
    GenericArg { Type(ty), Const(value), Path(path), Lifetime(name), Effect(effect) }
    EffectSyntaxKind { Top, Union(atoms) }
    EffectAtom { Path(path), Drop { ty, span } }
    TypeKind {
        CallableBound { name, signature },
        Path { path, arguments },
        Reference { lifetime, mutable, inner },
        Const(ty),
        Slice(ty),
        Array { inner, length },
        Function { lifetimes, parameters, result, attributes },
        Dynamic(types),
        Lifetime(name),
        Infer,
        Error,
    }
    ExprKind {
        FunctionValue { callee, arguments },
        GeneratedString(text),
        GeneratedInteger(value),
        Format(value),
        FormatPiece { value, spec },
        FormatSpec(spec),
        Cast { value, target },
        Literal(kind),
        Path(path),
        TypeMember { owner, name },
        Group(value),
        Block { body, value },
        If { condition, yes, no },
        Unary { op, operand },
        Binary { op, left, right },
        Call { callee, type_arguments, arguments },
        Field { base, name },
        Index { base, index },
        Try { value, question },
        TryBlock(value),
        Array(values),
        Repeat { value, count },
        Record { target, fields },
        Match { value, arms },
        Closure { captures, parameters, result, attributes, body },
        Error,
    }
    RecordTarget { Path(path), Type(ty), Variant { owner, name } }
    PatternKind {
        Or(patterns),
        Range { start, end, inclusive },
        Ref { name, mutable },
        Negative(span),
        Record { path, contextual, fields, rest },
        Wildcard,
        Binding(name),
        Path { path, fields },
        Literal(kind),
        Error,
    }
    StmtKind {
        Variable(variable),
        StaticAssert(assertion),
        Expression(value),
        Discard(value),
        Assign { target, op, value },
        Return(value),
        Block(body),
        If { condition, then_block, otherwise },
        While { condition, body },
        For { initialize, condition, update, body },
        ForIn { variable, iterable, body },
        Scope { name, body },
        Contract(body),
        Defer { when, body },
        Assume { predicate, reason },
        Break,
        Continue,
        Empty,
        Error,
    }
}
