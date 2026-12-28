use crate::NumberLiteral;
use memobits_diagnostics::{Diagnostic, Span};

#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Node<T> {
    pub span: Span,
    pub kind: T,
}
pub type Expr = Node<ExprKind>;

impl ExprKind {
    pub fn is_range(&self) -> bool {
        matches!(self, Self::Binary { operator, .. } if matches!(operator.as_str(), ".." | "..="))
    }
}
pub type Statement = Node<StatementKind>;
pub type Item = Node<ItemKind>;
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Module {
    pub items: Vec<Item>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum ItemKind {
    Function {
        public: bool,
        constant: bool,
        external: bool,
        /// A source-level `test fn`: never public, no parameters, Unit result.
        test: bool,
        name: String,
        generic_parameters: Vec<GenericParameter>,
        bounds: Vec<WhereBound>,
        parameters: Vec<Parameter>,
        result: Option<Type>,
        /// Explicit source parameter for a borrowed result, written `from name`.
        return_source: Option<String>,
        /// Lazy result used by a bare return or valueless completion.
        default_result: Option<Expr>,
        body: Block,
    },
    Use {
        public: bool,
        path: Vec<String>,
        alias: Option<String>,
        group: Vec<UseMember>,
    },
    Type {
        public: bool,
        name: String,
        generic_parameters: Vec<GenericParameter>,
        bounds: Vec<WhereBound>,
        definition: TypeDefinition,
        base: Option<Type>,
    },
    Interface {
        public: bool,
        name: String,
        generic_parameters: Vec<GenericParameter>,
        associated_types: Vec<String>,
        methods: Vec<InterfaceMethod>,
    },
    Extension {
        public: bool,
        target: Type,
        interface: Type,
        associated_types: Vec<AssociatedTypeBinding>,
        methods: Vec<InterfaceMethod>,
    },
    InherentExtension {
        public: bool,
        target: Type,
        generic_parameters: Vec<GenericParameter>,
        methods: Vec<InterfaceMethod>,
    },
    /// `const NAME: T = expr;` at module level. The resolver evaluates it at
    /// compile time and inlines its value at every use; later passes never
    /// see this item.
    Const {
        public: bool,
        name: String,
        ty: Type,
        value: Expr,
    },
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct UseMember {
    pub name: String,
    pub alias: Option<String>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct GenericParameter {
    pub span: Span,
    pub name: String,
    pub kind: GenericParameterKind,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum GenericParameterKind {
    Type,
    Const(Type),
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct WhereBound {
    pub span: Span,
    pub parameter: String,
    pub interface: Type,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct InterfaceMethod {
    pub span: Span,
    pub public: bool,
    pub name: String,
    pub receiver: Access,
    /// Written without `self`: an associated function, called as `Type::name(...)`.
    /// Only inherent `extend` blocks accept it; the `associated` pass rewrites it
    /// into a module function named `Type::name` right after parsing.
    pub associated: bool,
    /// A surface constant stores its annotation in result and initializer in default_result.
    pub constant: bool,
    /// The method's own type and const parameters, for inherent and interface methods.
    pub generic_parameters: Vec<GenericParameter>,
    /// `where` bounds on the method's own type parameters.
    pub bounds: Vec<WhereBound>,
    pub parameters: Vec<Parameter>,
    pub result: Option<Type>,
    pub default_result: Option<Expr>,
    pub body: Option<Block>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct AssociatedTypeBinding {
    pub span: Span,
    pub name: String,
    pub ty: Option<Type>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Type {
    pub span: Span,
    pub path: Vec<String>,
    pub arguments: Vec<TypeArgument>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum TypeArgument {
    Type(Type),
    TupleField {
        label: Option<String>,
        ty: Box<Type>,
    },
    Const(String),
    Reference {
        span: Span,
        access: Access,
        referent: Type,
    },
    Integer(IntegerLiteral),
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct IntegerLiteral {
    pub span: Span,
    pub raw: String,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum TypeDefinition {
    Alias(Type),
    Bodyless,
    Struct(Vec<Field>),
    Enum(Vec<Variant>),
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Field {
    pub span: Span,
    pub public: bool,
    pub name: String,
    pub ty: Type,
    pub default: Option<Expr>,
    /// Resolver-generated initializer for literals whose type is learned later.
    pub default_helper: Option<String>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Variant {
    pub span: Span,
    pub name: String,
    pub payload: Vec<Type>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Access {
    Owned,
    Borrow,
    Share,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Parameter {
    pub span: Span,
    pub mutable: bool,
    pub name: String,
    pub access: Access,
    pub ty: Type,
    pub default: Option<Expr>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Block {
    pub span: Span,
    pub statements: Vec<Statement>,
    pub tail: Option<Box<Expr>>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum StatementKind {
    /// `let Type { field, field: alias } := value;` (or `var`). Every field is
    /// named; the parser does not check them against the declaration.
    Destructure {
        mutable: bool,
        path: Vec<String>,
        fields: Vec<FieldPattern>,
        value: Expr,
    },
    /// `let (first, second) := value;`. Every tuple slot is bound by name.
    TupleDestructure {
        mutable: bool,
        elements: Vec<TupleBinding>,
        value: Expr,
    },
    Binding {
        mutable: bool,
        name: String,
        annotation: Option<Type>,
        value: Expr,
    },
    Assign {
        target: Expr,
        operator: String,
        value: Expr,
    },
    /// Plain assignments paired by position. All values precede all writes.
    MultipleAssign(Block),
    Expression(Expr),
    Return(Option<Expr>),
    Loop(Block),
    LoopIf {
        condition: Expr,
        body: Block,
    },
    ForEach {
        index: Option<(String, Span)>,
        binding: String,
        items: Expr,
        step: Option<Box<Expr>>,
        reversed: bool,
        body: Block,
    },
    /// `loop name in start..end { ... }` (half-open) or
    /// `loop name in start..=end { ... }` (inclusive), optionally followed
    /// by a positive step and reverse traversal before the body.
    RangeLoop {
        binding: String,
        start: Expr,
        end: Expr,
        inclusive: bool,
        step: Option<Box<Expr>>,
        reversed: bool,
        body: Block,
    },
    /// Number of inner loops skipped by the jump. Zero is the nearest loop.
    Break(usize),
    Continue(usize),
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum ExprKind {
    Array(Vec<Expr>),
    Tuple(Vec<TupleElement>),
    RepeatArray {
        value: Box<Expr>,
        count: IntegerLiteral,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Number(NumberLiteral),
    /// A numeric value with a fixed type, produced when a module `const` is
    /// inlined. `raw` is a decimal integer (possibly negative) or a float in
    /// Rust `Debug` form (`1.5`, `1e300`, `inf`, `NaN`, `-0.0`); `ty` is the
    /// primitive type name. Only the resolver creates it.
    TypedNumber {
        raw: String,
        ty: Type,
    },
    /// A fixed-array value produced when a module `const` array is inlined.
    /// Wraps an `Array` or `RepeatArray` expression; only the resolver creates
    /// it, so user-written array literals keep their existing place gates.
    ConstArray(Box<Expr>),
    StringLiteral(String),
    /// Compiler-expanded immutable project resource.
    EmbeddedBytes(
        #[cfg_attr(feature = "syntax-cache", serde(with = "expanded_resource"))]
        std::sync::Arc<[u8]>,
    ),
    CharLiteral(char),
    Bool(bool),
    /// A string literal with at least one `{name}` placeholder. Parts keep
    /// source order; adjacent text is merged and `{{` / `}}` are already
    /// unescaped. Each value part is a single-identifier `Path` expression.
    Interpolation(Vec<InterpolationPart>),
    Path(Vec<String>),
    Unary {
        operator: String,
        operand: Box<Expr>,
    },
    Cast {
        value: Box<Expr>,
        target: Type,
    },
    Propagate(Box<Expr>),
    Binary {
        operator: String,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        /// Explicit generic arguments in `function<T>(...)`; empty when the
        /// compiler should infer them.
        type_arguments: Vec<TypeArgument>,
        arguments: Vec<Expr>,
        /// Optional argument names (`f(a: 1, b: 2)`). Empty when all arguments
        /// are positional; otherwise has the same length as `arguments`.
        argument_names: Vec<Option<String>>,
        /// Parameter indices in source evaluation order after call resolution.
        argument_order: Vec<usize>,
        interface: Option<Type>,
    },
    Field {
        base: Box<Expr>,
        name: String,
    },
    OptionalField {
        base: Box<Expr>,
        name: String,
    },
    /// `Name { field: value, ... }`. Field initialisers keep source order; the
    /// parser does not check that they match the type's declaration.
    Struct {
        path: Vec<String>,
        type_arguments: Vec<TypeArgument>,
        fields: Vec<FieldInit>,
    },
    Block(Block),
    If {
        condition: Box<Expr>,
        then_branch: Block,
        else_branch: Option<Box<Expr>>,
    },
    /// `match scrutinee { Pattern => expr, ... }`. Arms keep source order.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    /// `fn(x: i32) -> i32 => expr` or `fn(x: i32) -> i32 { ... }`: an
    /// anonymous function. An expression body is a block with only a tail.
    Function(Box<AnonymousFunction>),
}
// Expanded data is never a parser result. Reject its payload explicitly:
// skipping a variant would change enum indexes in the binary decoder.
#[cfg(feature = "syntax-cache")]
mod expanded_resource {
    use std::sync::Arc;

    pub fn serialize<S: serde::Serializer>(_: &Arc<[u8]>, _: S) -> Result<S::Ok, S::Error> {
        Err(serde::ser::Error::custom(
            "expanded resource in syntax tree",
        ))
    }

    pub fn deserialize<'de, D: serde::Deserializer<'de>>(_: D) -> Result<Arc<[u8]>, D::Error> {
        Err(serde::de::Error::custom("expanded resource in syntax tree"))
    }
}

/// An anonymous function expression. Parameter and result types may be
/// omitted where an expected function type supplies them.
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct AnonymousFunction {
    pub parameters: Vec<AnonymousParameter>,
    pub result: Option<Type>,
    pub default_result: Option<Expr>,
    pub body: Block,
    /// Written `=> expr`: the result type may be inferred from the expression.
    pub expression: bool,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct AnonymousParameter {
    pub span: Span,
    pub mutable: bool,
    pub name: String,
    pub access: Access,
    pub ty: Option<Type>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum InterpolationPart {
    /// Literal text, never empty.
    Text(String),
    /// An expression evaluated at this position.
    Value(Expr),
    /// An expression with a format specifier.
    FormattedValue(Expr, InterpolationFormat),
}

impl InterpolationPart {
    pub fn value(&self) -> Option<&Expr> {
        match self {
            Self::Text(_) => None,
            Self::Value(v) | Self::FormattedValue(v, _) => Some(v),
        }
    }
    pub fn value_mut(&mut self) -> Option<&mut Expr> {
        match self {
            Self::Text(_) => None,
            Self::Value(v) | Self::FormattedValue(v, _) => Some(v),
        }
    }
}

#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InterpolationAlignment {
    Left,
    Center,
    Right,
}

/// Fixed-width byte padding for an interpolated value. The supported fill is
/// space or ASCII zero, so width is exact in UTF-8 bytes for every value type.
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterpolationFormat {
    pub width: u16,
    pub fill: u8,
    pub alignment: InterpolationAlignment,
    pub radix: InterpolationRadix,
    pub prefix: bool,
    pub precision: Option<u16>,
}

#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InterpolationRadix {
    Decimal,
    Binary,
    Octal,
    HexLower,
    HexUpper,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct MatchArm {
    /// The failure arm of a binding with `else` must leave the scope.
    pub must_diverge: bool,
    /// A conditional `var` lends no extra access to borrowed payloads.
    pub mutable: bool,
    pub span: Span,
    pub pattern: Pattern,
    /// `pattern if guard =>`: a `bool` expression that sees the pattern's
    /// bindings.
    pub guard: Option<Expr>,
    pub body: Expr,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct Pattern {
    pub span: Span,
    pub kind: PatternKind,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub enum PatternKind {
    /// `_`: matches any value.
    Wildcard,
    /// A lone identifier. It names a unit variant of the matched enum when one
    /// is in context (`None`, a bare inline-enum variant) and binds the matched
    /// value otherwise; the parser cannot tell the two apart.
    Binding(String),
    /// `name @ pattern`: binds the value at this position as well as matching
    /// the nested pattern against that same value.
    At {
        binding: String,
        pattern: Box<Pattern>,
    },
    /// `Type::Variant` or `Type::Variant(p, q)`; a unit variant has no slots.
    /// Each slot is a pattern of any depth. The parser does not check the path
    /// against any declaration.
    Variant {
        path: Vec<String>,
        slots: Vec<Pattern>,
    },
    /// `Type { field, field: pattern, .. }`: names selected struct fields and
    /// matches each field recursively. Without `..`, every field is required.
    Struct {
        ty: Type,
        fields: Vec<StructPatternField>,
        rest: bool,
    },
    /// `(p, q)`: matches a tuple element by element.
    Tuple(Vec<Pattern>),
    /// A literal: an integer (`7`, `-7`), `true`/`false`, a character or a
    /// string. The expression is a `Number`, a `-` applied to a `Number`, a
    /// `TypedNumber` (an inlined constant), `Bool`, `CharLiteral` or
    /// `StringLiteral`.
    Literal(Box<Expr>),
    /// A module `const` named in a pattern, replaced by the resolver. A lone
    /// name that is a variant of the matched enum is still that variant, so
    /// the checker decides between the two; `value` is the constant's value
    /// as a literal or a checked structural expression.
    Constant { path: Vec<String>, value: Box<Expr> },
    /// An integer interval. Both bounds are integer literals; bounds are
    /// checked in the scrutinee type, and `inclusive` selects `..=` over `..`.
    Range {
        start: Box<Expr>,
        end: Box<Expr>,
        inclusive: bool,
    },
    /// `p | q`: matches when any alternative matches. Every alternative binds
    /// the same names.
    Or(Vec<Pattern>),
}
/// One `field` or `field: alias` entry of a destructuring pattern.
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct FieldPattern {
    pub span: Span,
    pub field: String,
    pub binding: String,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct StructPatternField {
    pub span: Span,
    pub field: String,
    pub pattern: Pattern,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct TupleBinding {
    pub span: Span,
    pub binding: String,
    pub nested: Option<Vec<TupleBinding>>,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct FieldInit {
    pub span: Span,
    pub name: String,
    pub value: Expr,
}
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Hash)]
pub struct TupleElement {
    pub span: Span,
    pub label: Option<String>,
    pub value: Expr,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Word(String),
    Number(NumberLiteral),
    StringLiteral(String),
    RawStringLiteral(String),
    CharLiteral(char),
    Symbol(String),
    Eof,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub span: Span,
    pub kind: TokenKind,
}
pub struct LexResult {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diagnostic>,
}
#[derive(Clone)]
pub struct ParseResult {
    /// Source occurrence and declaration of each label, including declarations
    /// themselves. Unknown jump targets have no declaration.
    pub loop_labels: Vec<(Span, Option<Span>)>,
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
    /// Non-failing warnings; they never make a parse fail. Currently unused.
    pub warnings: Vec<Diagnostic>,
}
