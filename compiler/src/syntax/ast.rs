use super::token::Token;
use crate::{
    source::{FileId, Span},
    symbol::Symbol,
};

mod relocate;

macro_rules! ids {
    ($($name:ident),+ $(,)?) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub struct $name(pub u32);
    )+};
}
ids!(ExprId, StmtId, TypeId, ItemId);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    pub symbol: Symbol,
    pub span: Span,
}

#[derive(Debug, Default)]
pub struct Ast {
    pub modules: Vec<Module>,
    pub items: Vec<Item>,
    pub expressions: Vec<Expr>,
    pub statements: Vec<Stmt>,
    pub types: Vec<Type>,
}

impl Ast {
    pub(crate) fn ungrouped_expr(&self, mut id: ExprId) -> &Expr {
        while let ExprKind::Group(inner) = self.expr(id).kind {
            id = inner;
        }
        self.expr(id)
    }

    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.expressions[id.0 as usize]
    }
    pub fn stmt(&self, id: StmtId) -> &Stmt {
        &self.statements[id.0 as usize]
    }
    pub fn ty(&self, id: TypeId) -> &Type {
        &self.types[id.0 as usize]
    }
    pub fn item(&self, id: ItemId) -> &Item {
        &self.items[id.0 as usize]
    }
    pub(crate) fn add_expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        let id = ExprId(
            self.expressions
                .len()
                .try_into()
                .expect("AST expression limit"),
        );
        self.expressions.push(Expr { kind, span });
        id
    }
    pub(crate) fn add_stmt(&mut self, kind: StmtKind, span: Span) -> StmtId {
        let id = StmtId(
            self.statements
                .len()
                .try_into()
                .expect("AST statement limit"),
        );
        self.statements.push(Stmt { kind, span });
        id
    }
    pub(crate) fn add_type(&mut self, kind: TypeKind, span: Span) -> TypeId {
        let id = TypeId(self.types.len().try_into().expect("AST type limit"));
        self.types.push(Type { kind, span });
        id
    }
    pub(crate) fn add_item(&mut self, item: Item) -> ItemId {
        let id = ItemId(self.items.len().try_into().expect("AST item limit"));
        self.items.push(item);
        id
    }
}

#[derive(Debug)]
pub struct Module {
    pub file: FileId,
    pub name: Vec<Name>,
    pub(crate) declaration: Option<Span>,
    pub imports: Vec<Import>,
    pub items: Vec<ItemId>,
}
#[derive(Debug)]
pub struct Import {
    pub path: Vec<Name>,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Package,
    Public,
}
#[derive(Clone, Debug)]
pub struct Attribute {
    pub expression: Option<ExprId>,
    pub name: Name,
    pub arguments: Vec<Token>,
    pub drop_types: Vec<(Span, TypeId)>,
    pub span: Span,
}
#[derive(Debug)]
pub struct Item {
    pub name: Option<Name>,
    pub visibility: Visibility,
    pub attributes: Vec<Attribute>,
    pub where_clause: Vec<WherePredicate>,
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct WherePredicate {
    pub subject: WhereSubject,
    pub bounds: Vec<WhereBound>,
    pub span: Span,
}
#[derive(Clone, Debug)]
pub enum WhereSubject {
    Type(TypeId),
    Lifetime(Name),
}
#[derive(Clone, Debug)]
pub enum WhereBound {
    Type(TypeId),
    Lifetime(Name),
    Effects(EffectTokens),
}
#[derive(Clone, Debug)]
pub struct EffectTokens {
    pub tokens: Vec<Token>,
    pub drop_types: Vec<(Span, TypeId)>,
}
#[derive(Debug)]
pub enum ItemKind {
    Function(Function),
    TypeAlias {
        generics: Vec<GenericParam>,
        target: TypeId,
    },
    EffectAlias(Vec<Vec<Name>>),
    Record {
        union: bool,
        generics: Vec<GenericParam>,
        fields: Vec<Field>,
        assertions: Vec<StaticAssert>,
    },
    Enum {
        generics: Vec<GenericParam>,
        variants: Vec<Variant>,
    },
    Trait {
        generics: Vec<GenericParam>,
        bounds: Vec<TypeId>,
        methods: Vec<ItemId>,
    },
    AssociatedType(Option<TypeId>),
    Impl {
        negative: bool,
        generics: Vec<GenericParam>,
        trait_type: Option<TypeId>,
        target: TypeId,
        methods: Vec<ItemId>,
        trusted_reason: Option<ExprId>,
    },
    Contract {
        generics: Vec<GenericParam>,
        parameters: Vec<Parameter>,
        requirements: Vec<ExprId>,
    },
    Extern {
        abi: ExprId,
        items: Vec<ItemId>,
    },
    Global(Variable),
    StaticAssert(StaticAssert),
}
#[derive(Debug)]
pub struct Function {
    pub constant: bool,
    pub generics: Vec<GenericParam>,
    pub parameters: Vec<Parameter>,
    pub result: TypeId,
    pub clauses: Vec<Clause>,
    pub body: Option<Block>,
    pub variadic: bool,
}
#[derive(Clone, Debug)]
pub enum GenericParam {
    Type { name: Name, bounds: Vec<TypeId> },
    Const { name: Name, ty: TypeId },
    Lifetime(Name),
    Effect(Name),
}
#[derive(Clone, Debug)]
pub enum GenericArg {
    Type(TypeId),
    Const(ExprId),
    /// A simple path is resolved according to the declaration's parameter kind.
    Path(Vec<Name>),
    Lifetime(Name),
    Effect(EffectSyntax),
}

#[derive(Clone, Debug)]
pub struct EffectSyntax {
    pub kind: EffectSyntaxKind,
    pub span: Span,
}
#[derive(Clone, Debug)]
pub enum EffectSyntaxKind {
    Top,
    Union(Vec<EffectAtom>),
}
#[derive(Clone, Debug)]
pub enum EffectAtom {
    Path(Vec<Name>),
    Drop { ty: TypeId, span: Span },
}
#[derive(Debug)]
pub struct StaticAssert {
    pub condition: ExprId,
    pub message: Option<ExprId>,
    pub span: Span,
}
#[derive(Clone, Debug)]
pub struct Parameter {
    pub name: Name,
    pub ty: TypeId,
    pub moved: bool,
}
#[derive(Debug)]
pub struct Field {
    pub attributes: Vec<Attribute>,
    pub name: Name,
    pub ty: TypeId,
    pub visibility: Visibility,
}
#[derive(Debug)]
pub struct Variant {
    pub name: Name,
    pub fields: Vec<TypeId>,
    pub named_fields: Option<Vec<Field>>,
    pub discriminant: Option<ExprId>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    Requires,
    Ensures,
}
#[derive(Debug)]
pub struct Clause {
    pub kind: ClauseKind,
    pub predicate: ExprId,
}
#[derive(Debug)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}
#[derive(Debug)]
pub enum TypeKind {
    CallableBound {
        name: Name,
        signature: TypeId,
    },
    Path {
        path: Vec<Name>,
        arguments: Vec<GenericArg>,
    },
    Reference {
        lifetime: Option<Name>,
        mutable: bool,
        inner: TypeId,
    },
    Const(TypeId),
    Slice(TypeId),
    Array {
        inner: TypeId,
        length: ExprId,
    },
    Function {
        lifetimes: Vec<Name>,
        parameters: Vec<TypeId>,
        result: TypeId,
        attributes: Vec<Attribute>,
    },
    Dynamic(Vec<TypeId>),
    Lifetime(Name),
    Infer,
    Error,
}
#[derive(Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
#[derive(Debug)]
pub enum ExprKind {
    FunctionValue {
        callee: ExprId,
        arguments: Vec<GenericArg>,
    },
    /// Compiler-owned text with an original-source diagnostic location.
    GeneratedString(String),
    GeneratedInteger(u64),
    Format(ExprId),
    FormatPiece {
        value: ExprId,
        spec: super::format::Spec,
    },
    FormatSpec(super::format::Spec),
    Cast {
        value: ExprId,
        target: TypeId,
    },
    Literal(LiteralKind),
    Path(Vec<Name>),
    TypeMember {
        owner: TypeId,
        name: Name,
    },
    Group(ExprId),
    Block {
        body: Block,
        value: Option<ExprId>,
    },
    If {
        condition: ExprId,
        yes: ExprId,
        no: Option<ExprId>,
    },
    Unary {
        op: UnaryOp,
        operand: ExprId,
    },
    Binary {
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
    },
    Call {
        callee: ExprId,
        type_arguments: Vec<GenericArg>,
        arguments: Vec<ExprId>,
    },
    Field {
        base: ExprId,
        name: Name,
    },
    Index {
        base: ExprId,
        index: ExprId,
    },
    Try {
        value: ExprId,
        question: Option<Span>,
    },
    TryBlock(ExprId),
    Array(Vec<ExprId>),
    Repeat {
        value: ExprId,
        count: ExprId,
    },
    Record {
        target: RecordTarget,
        fields: Vec<(Name, ExprId)>,
    },
    Match {
        value: ExprId,
        arms: Vec<MatchArm>,
    },
    Closure {
        captures: Vec<Capture>,
        parameters: Vec<Parameter>,
        result: TypeId,
        attributes: Vec<Attribute>,
        body: Block,
    },
    Error,
}

#[derive(Debug)]
pub enum RecordTarget {
    Path(Vec<Name>),
    Type(TypeId),
    Variant { owner: TypeId, name: Name },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiteralKind {
    Integer,
    Float,
    String,
    ByteString,
    Byte(u8),
    FormatText,
    LinkedText(u32),
    Char,
    Bool(bool),
    Null,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Negate,
    Positive,
    Not,
    BitNot,
    Dereference,
    Borrow,
    BorrowMut,
    Move,
    Spawn,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    ShiftLeft,
    ShiftRight,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
    BitAnd,
    BitXor,
    BitOr,
    And,
    Or,
}
#[derive(Debug)]
pub struct Capture {
    pub name: Name,
    pub mode: CaptureMode,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureMode {
    Move,
    Shared,
    Mutable,
}
#[derive(Debug)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<ExprId>,
    pub value: ExprId,
    /// Source region where the arm's pattern bindings are in scope.
    pub binding_span: Span,
}
#[derive(Debug)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}
#[derive(Debug)]
pub enum PatternKind {
    Or(Vec<Pattern>),
    Range {
        start: Box<Pattern>,
        end: Box<Pattern>,
        inclusive: bool,
    },
    Ref {
        name: Name,
        mutable: bool,
    },
    Negative(Span),
    Record {
        path: Vec<Name>,
        contextual: bool,
        fields: Vec<(Name, Pattern)>,
        rest: bool,
    },
    Wildcard,
    Binding(Name),
    Path {
        path: Vec<Name>,
        fields: Option<Vec<Pattern>>,
    },
    Literal(LiteralKind),
    Error,
}
#[derive(Debug)]
pub struct Block {
    pub statements: Vec<StmtId>,
    pub span: Span,
}
#[derive(Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Debug)]
pub enum StmtKind {
    Variable(Variable),
    StaticAssert(StaticAssert),
    Expression(ExprId),
    Discard(ExprId),
    Assign {
        target: ExprId,
        op: Option<BinaryOp>,
        value: ExprId,
    },
    Return(Option<ExprId>),
    Block(Block),
    If {
        condition: ExprId,
        then_block: Block,
        otherwise: Option<StmtId>,
    },
    While {
        condition: ExprId,
        body: Block,
    },
    For {
        initialize: Option<StmtId>,
        condition: Option<ExprId>,
        update: Option<StmtId>,
        body: Block,
    },
    ForIn {
        variable: Variable,
        iterable: ExprId,
        body: Block,
    },
    Scope {
        name: Option<Name>,
        body: Block,
    },
    Contract(Block),
    Defer {
        when: DeferWhen,
        body: Block,
    },
    Assume {
        predicate: ExprId,
        reason: ExprId,
    },
    Break,
    Continue,
    Empty,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeferWhen {
    Always,
    Success,
    Error,
    Cancel,
    Panic,
}
#[derive(Debug)]
pub struct Variable {
    pub constant: bool,
    pub name: Name,
    pub ty: TypeId,
    pub initializer: Option<ExprId>,
}
