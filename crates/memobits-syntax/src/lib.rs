//! Source-spanned syntax for the initial Memobits language subset.
//! Parsing does not perform name, type, ownership, or control-flow checks.
pub mod format;
mod items;
mod literals;
pub use literals::NumberLiteral;
/// Associated functions of built-in types, called `Type::name(...)`. A built-in
/// type has no declaration to extend, so the compiler provides these itself;
/// resolution accepts the path and the type checker types the call.
pub const BUILTIN_ASSOCIATED_FUNCTIONS: &[(&str, &str)] = &[("char", "from_u32")];

mod associated;
pub mod numeric;
mod self_type;
pub mod templates;

use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, SourceId, Span};

#[derive(Clone, Debug, PartialEq)]
pub struct Node<T> {
    pub span: Span,
    pub kind: T,
}
pub type Expr = Node<ExprKind>;
pub type Statement = Node<StatementKind>;
pub type Item = Node<ItemKind>;
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub items: Vec<Item>,
}
#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Function {
        public: bool,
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
#[derive(Clone, Debug, PartialEq)]
pub struct UseMember {
    pub name: String,
    pub alias: Option<String>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct GenericParameter {
    pub span: Span,
    pub name: String,
    pub kind: GenericParameterKind,
}
#[derive(Clone, Debug, PartialEq)]
pub enum GenericParameterKind {
    Type,
    Const(Type),
}
#[derive(Clone, Debug, PartialEq)]
pub struct WhereBound {
    pub span: Span,
    pub parameter: String,
    pub interface: Type,
}
#[derive(Clone, Debug, PartialEq)]
pub struct InterfaceMethod {
    pub span: Span,
    pub public: bool,
    pub name: String,
    pub receiver: Access,
    /// Written without `self`: an associated function, called as `Type::name(...)`.
    /// Only inherent `extend` blocks accept it; the `associated` pass rewrites it
    /// into a module function named `Type::name` right after parsing.
    pub associated: bool,
    /// The method's own type and const parameters, for inherent and interface methods.
    pub generic_parameters: Vec<GenericParameter>,
    /// `where` bounds on the method's own type parameters.
    pub bounds: Vec<WhereBound>,
    pub parameters: Vec<Parameter>,
    pub result: Option<Type>,
    pub body: Option<Block>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct AssociatedTypeBinding {
    pub span: Span,
    pub name: String,
    pub ty: Option<Type>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    pub span: Span,
    pub path: Vec<String>,
    pub arguments: Vec<TypeArgument>,
}
#[derive(Clone, Debug, PartialEq)]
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
#[derive(Clone, Debug, PartialEq)]
pub struct IntegerLiteral {
    pub span: Span,
    pub raw: String,
}
#[derive(Clone, Debug, PartialEq)]
pub enum TypeDefinition {
    Alias(Type),
    Bodyless,
    Struct(Vec<Field>),
    Enum(Vec<Variant>),
}
#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub span: Span,
    pub public: bool,
    pub name: String,
    pub ty: Type,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub span: Span,
    pub name: String,
    pub payload: Vec<Type>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Owned,
    Borrow,
    Share,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Parameter {
    pub span: Span,
    pub mutable: bool,
    pub name: String,
    pub access: Access,
    pub ty: Type,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub span: Span,
    pub statements: Vec<Statement>,
    pub tail: Option<Box<Expr>>,
}
#[derive(Clone, Debug, PartialEq)]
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
    Expression(Expr),
    Return(Option<Expr>),
    Loop(Block),
    LoopIf {
        condition: Expr,
        body: Block,
    },
    ForEach {
        binding: String,
        items: Expr,
        body: Block,
    },
    /// `loop name in start..end { ... }` (half-open) or
    /// `loop name in start..=end { ... }` (inclusive). Ranges are not values;
    /// they exist only in this header.
    RangeLoop {
        binding: String,
        start: Expr,
        end: Expr,
        inclusive: bool,
        body: Block,
    },
    Break,
    Continue,
}
#[derive(Clone, Debug, PartialEq)]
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
        interface: Option<Type>,
    },
    Field {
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
/// An anonymous function expression. Parameter and result types may be
/// omitted where an expected function type supplies them.
#[derive(Clone, Debug, PartialEq)]
pub struct AnonymousFunction {
    pub parameters: Vec<AnonymousParameter>,
    pub result: Option<Type>,
    pub body: Block,
    /// Written `=> expr`: the result type may be inferred from the expression.
    pub expression: bool,
}
#[derive(Clone, Debug, PartialEq)]
pub struct AnonymousParameter {
    pub span: Span,
    pub mutable: bool,
    pub name: String,
    pub access: Access,
    pub ty: Option<Type>,
}
#[derive(Clone, Debug, PartialEq)]
pub enum InterpolationPart {
    /// Literal text, never empty.
    Text(String),
    /// An identifier read (a `Path` expression with one segment).
    Value(Expr),
    /// An identifier with byte-width padding.
    FormattedValue(Expr, InterpolationFormat),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterpolationAlignment {
    Left,
    Center,
    Right,
}

/// Fixed-width byte padding for an interpolated value. The supported fill is
/// space or ASCII zero, so width is exact in UTF-8 bytes for every value type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterpolationFormat {
    pub width: u16,
    pub fill: u8,
    pub alignment: InterpolationAlignment,
    pub radix: InterpolationRadix,
    pub prefix: bool,
    pub precision: Option<u16>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterpolationRadix {
    Decimal,
    Binary,
    Octal,
    HexLower,
    HexUpper,
}
#[derive(Clone, Debug, PartialEq)]
pub struct MatchArm {
    pub span: Span,
    pub pattern: Pattern,
    /// `pattern if guard =>`: a `bool` expression that sees the pattern's
    /// bindings.
    pub guard: Option<Expr>,
    pub body: Expr,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Pattern {
    pub span: Span,
    pub kind: PatternKind,
}
#[derive(Clone, Debug, PartialEq)]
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
    /// as a literal expression.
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
#[derive(Clone, Debug, PartialEq)]
pub struct FieldPattern {
    pub span: Span,
    pub field: String,
    pub binding: String,
}
#[derive(Clone, Debug, PartialEq)]
pub struct StructPatternField {
    pub span: Span,
    pub field: String,
    pub pattern: Pattern,
}
#[derive(Clone, Debug, PartialEq)]
pub struct TupleBinding {
    pub span: Span,
    pub binding: String,
    pub nested: Option<Vec<TupleBinding>>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct FieldInit {
    pub span: Span,
    pub name: String,
    pub value: Expr,
}
#[derive(Clone, Debug, PartialEq)]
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
pub struct ParseResult {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
    /// Non-failing warnings; they never make a parse fail. Currently unused.
    pub warnings: Vec<Diagnostic>,
}
fn diagnostic(number: u16, span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Syntax, number).unwrap(),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}
/// Lex UTF-8 text; all locations are byte offsets on scalar boundaries.
/// SE001 denotes a lexical error.
pub fn lex(source: SourceId, text: &str) -> LexResult {
    let mut tokens = Vec::new();
    let mut diagnostics = Vec::new();
    let mut i = 0;
    while i < text.len() {
        let start = i;
        let c = text[i..].chars().next().unwrap();
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        if text[i..].starts_with("//") {
            i = text[i..].find('\n').map_or(text.len(), |n| i + n);
            continue;
        }
        if text[i..].starts_with("/*") {
            i += 2;
            let mut depth = 1;
            while i < text.len() && depth > 0 {
                if text[i..].starts_with("/*") {
                    depth += 1;
                    i += 2;
                } else if text[i..].starts_with("*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += text[i..].chars().next().unwrap().len_utf8();
                }
            }
            if depth > 0 {
                diagnostics.push(diagnostic(
                    1,
                    Span {
                        source,
                        start,
                        end: i,
                    },
                    "unterminated block comment",
                ));
            }
            continue;
        }
        let kind = if c == '`' {
            let (end, token) = lex_raw_string(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '"' {
            let (end, token) = lex_string(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '\'' {
            let (end, token) = lex_char(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '_' || c.is_alphabetic() {
            i += c.len_utf8();
            while let Some(c) = text[i..].chars().next() {
                if c == '_' || c.is_alphanumeric() {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            TokenKind::Word(text[start..i].into())
        } else if c.is_ascii_digit() {
            let (end, number) = literals::lex_number(source, text, start, &mut diagnostics);
            i = end;
            TokenKind::Number(number)
        } else if let Some(op) = [
            "..=", "..", "::", ":=", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=",
            "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ]
        .into_iter()
        .find(|op| text[i..].starts_with(op))
        {
            i += op.len();
            TokenKind::Symbol(op.into())
        } else if "(){}[],:;=+-*/%!<>&|^.?~@".contains(c) {
            i += 1;
            TokenKind::Symbol(c.to_string())
        } else {
            i += c.len_utf8();
            diagnostics.push(diagnostic(
                1,
                Span {
                    source,
                    start,
                    end: i,
                },
                format!("unrecognized character {c:?}"),
            ));
            continue;
        };
        tokens.push(Token {
            span: Span {
                source,
                start,
                end: i,
            },
            kind,
        });
    }
    tokens.push(Token {
        span: Span {
            source,
            start: i,
            end: i,
        },
        kind: TokenKind::Eof,
    });
    LexResult {
        tokens,
        diagnostics,
    }
}

fn lex_char(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let mut cursor = start + 1;
    let mut value = None;
    if cursor < text.len() && text.as_bytes()[cursor] == b'\\' {
        cursor += 1;
        if cursor >= text.len() {
            value = None;
        } else {
            let escaped = text[cursor..].chars().next().unwrap();
            cursor += escaped.len_utf8();
            value = Some(match escaped {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '0' => '\0',
                '\\' => '\\',
                '\'' => '\'',
                _ => '\u{fffd}',
            });
            if !matches!(escaped, 'n' | 'r' | 't' | '0' | '\\' | '\'') {
                diagnostics.push(diagnostic(
                    1,
                    Span {
                        source,
                        start,
                        end: cursor,
                    },
                    "unsupported escape in character literal",
                ));
            }
        }
    } else if cursor < text.len() {
        let scalar = text[cursor..].chars().next().unwrap();
        if !matches!(scalar, '\n' | '\r' | '\'') {
            value = Some(scalar);
            cursor += scalar.len_utf8();
        }
    }
    if cursor < text.len() && text.as_bytes()[cursor] == b'\'' {
        cursor += 1;
        if let Some(value) = value {
            return (cursor, TokenKind::CharLiteral(value));
        }
    }
    while cursor < text.len() && !matches!(text.as_bytes()[cursor], b'\'' | b'\n' | b'\r') {
        cursor += text[cursor..].chars().next().unwrap().len_utf8();
    }
    if cursor < text.len() && text.as_bytes()[cursor] == b'\'' {
        cursor += 1;
    }
    diagnostics.push(diagnostic(
        1,
        Span {
            source,
            start,
            end: cursor,
        },
        "character literal must contain exactly one Unicode scalar value",
    ));
    (cursor, TokenKind::CharLiteral('\u{fffd}'))
}

/// One piece of a string literal body after brace handling.
#[derive(Debug, PartialEq)]
enum RawPart {
    Text(String),
    /// An identifier with its byte range inside the literal body.
    Name(String, usize, usize, Option<InterpolationFormat>),
}

struct InterpolationError {
    start: usize,
    end: usize,
    message: &'static str,
}

/// Split a literal body into text and `{identifier[:width]}` placeholders.
/// `{{` and `}}` are literal braces. Unsupported brace contents, a lone `}`
/// and an unterminated `{` are errors.
fn split_interpolation(body: &str) -> Result<Vec<RawPart>, InterpolationError> {
    let mut parts = Vec::new();
    let mut text = String::new();
    let mut chars = body.char_indices().peekable();
    while let Some((offset, c)) = chars.next() {
        match c {
            '{' if matches!(chars.peek(), Some((_, '{'))) => {
                chars.next();
                text.push('{');
            }
            '}' if matches!(chars.peek(), Some((_, '}'))) => {
                chars.next();
                text.push('}');
            }
            '}' => {
                return Err(InterpolationError {
                    start: offset,
                    end: offset + 1,
                    message: "unmatched `}` in string literal; write `}}` for a literal brace",
                });
            }
            '{' => {
                let start = offset + 1;
                let Some(close) = body[start..].find('}').map(|index| start + index) else {
                    return Err(InterpolationError {
                        start: offset,
                        end: body.len().min(offset + 1),
                        message:
                            "unterminated `{` in string literal; write `{{` for a literal brace",
                    });
                };
                let placeholder = &body[start..close];
                let (name, specifier) = placeholder
                    .split_once(':')
                    .map_or((placeholder, None), |(name, specifier)| {
                        (name, Some(specifier))
                    });
                let mut name_chars = name.chars();
                let valid = name_chars
                    .next()
                    .is_some_and(|first| first == '_' || first.is_alphabetic())
                    && name_chars.all(|c| c == '_' || c.is_alphanumeric());
                if name.is_empty() {
                    return Err(InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "empty `{}` in string literal; name a value inside the braces or write `{{` for a literal brace",
                    });
                }
                if !valid {
                    return Err(InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "only a plain identifier and supported width specifier are allowed inside `{}` in a string literal; write `{{` for a literal brace",
                    });
                }
                let format = specifier
                    .map(parse_interpolation_format)
                    .transpose()
                    .map_err(|()| InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "format specifier accepts alignment and width, `.PRECISION` from 0 to 1024, integer radix `b`, `o`, `x`, or `X`, and `#` radix prefixes",
                    })?;
                if !text.is_empty() {
                    parts.push(RawPart::Text(std::mem::take(&mut text)));
                }
                parts.push(RawPart::Name(
                    name.into(),
                    start,
                    start + name.len(),
                    format,
                ));
                while chars.peek().is_some_and(|(next, _)| *next <= close) {
                    chars.next();
                }
            }
            _ => text.push(c),
        }
    }
    if !text.is_empty() {
        parts.push(RawPart::Text(text));
    }
    Ok(parts)
}

fn parse_interpolation_format(specifier: &str) -> Result<InterpolationFormat, ()> {
    use InterpolationAlignment::{Center, Left, Right};

    let (specifier, radix) = match specifier.as_bytes().last().copied() {
        Some(b'b') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::Binary,
        ),
        Some(b'o') => (&specifier[..specifier.len() - 1], InterpolationRadix::Octal),
        Some(b'x') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::HexLower,
        ),
        Some(b'X') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::HexUpper,
        ),
        _ => (specifier, InterpolationRadix::Decimal),
    };

    let (alignment, rest) = match specifier.as_bytes().first().copied() {
        Some(b'<') => (Left, &specifier[1..]),
        Some(b'^') => (Center, &specifier[1..]),
        Some(b'>') => (Right, &specifier[1..]),
        _ => (Right, specifier),
    };
    let (prefix, rest) = match rest.strip_prefix('#') {
        Some(rest) => (true, rest),
        None => (false, rest),
    };
    if prefix && radix == InterpolationRadix::Decimal {
        return Err(());
    }
    let (width_text, precision) = match rest.split_once('.') {
        Some((width, precision))
            if !precision.is_empty()
                && precision.bytes().all(|byte| byte.is_ascii_digit())
                && !precision.contains('.') =>
        {
            (width, Some(precision.parse::<u16>().map_err(|_| ())?))
        }
        Some(_) => return Err(()),
        None => (rest, None),
    };
    if precision.is_some_and(|precision| precision > 1024) {
        return Err(());
    }
    let (fill, digits) = if let Some(digits) = width_text.strip_prefix('0') {
        (b'0', digits)
    } else {
        (b' ', width_text)
    };
    if (digits.is_empty() && precision.is_none() && radix == InterpolationRadix::Decimal)
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(());
    }
    let width = if digits.is_empty() {
        1
    } else {
        digits.parse::<u16>().map_err(|_| ())?
    };
    if !(1..=1024).contains(&width) {
        return Err(());
    }
    Ok(InterpolationFormat {
        width,
        fill,
        alignment,
        radix,
        prefix,
        precision,
    })
}

fn lex_string(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let body = start + 1;
    let mut characters = text[body..].char_indices().peekable();
    while let Some((offset, character)) = characters.next() {
        let end = body + offset;
        match character {
            '\n' | '\r' => {
                diagnostics.push(diagnostic(
                    1,
                    Span { source, start, end },
                    "newline in string literal",
                ));
                return (end, TokenKind::StringLiteral(text[body..end].into()));
            }
            '"' => {
                let raw = &text[body..end];
                if let Err(error) = split_interpolation(raw) {
                    diagnostics.push(diagnostic(
                        1,
                        Span {
                            source,
                            start: body + error.start,
                            end: body + error.end,
                        },
                        error.message,
                    ));
                }
                return (end + 1, TokenKind::StringLiteral(raw.into()));
            }
            '\\' => {
                // Leave physical newlines for the normal recovery path.
                if let Some((escaped_offset, escaped)) =
                    characters.next_if(|(_, escaped)| !matches!(escaped, '\n' | '\r'))
                {
                    if string_escape(escaped).is_none() {
                        diagnostics.push(diagnostic(
                            1,
                            Span {
                                source,
                                start: end,
                                end: body + escaped_offset + escaped.len_utf8(),
                            },
                            r#"invalid string escape; expected \n, \r, \t, \\ or \""#,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    let end = text.len();
    diagnostics.push(diagnostic(
        1,
        Span { source, start, end },
        "unterminated string literal",
    ));
    (end, TokenKind::StringLiteral(text[body..end].into()))
}

fn string_escape(character: char) -> Option<char> {
    match character {
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '\\' | '"' => Some(character),
        _ => None,
    }
}

fn lex_raw_string(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let mut body = String::new();
    let mut cursor = start + 1;
    while cursor < text.len() {
        if text[cursor..].starts_with("``") {
            body.push('`');
            cursor += 2;
        } else if text.as_bytes()[cursor] == b'`' {
            return (cursor + 1, TokenKind::RawStringLiteral(body));
        } else {
            let c = text[cursor..].chars().next().unwrap();
            body.push(c);
            cursor += c.len_utf8();
        }
    }
    diagnostics.push(diagnostic(
        1,
        Span {
            source,
            start,
            end: text.len(),
        },
        "unterminated raw string literal",
    ));
    (text.len(), TokenKind::RawStringLiteral(body))
}

/// Build the expression for a string literal token. A literal without
/// placeholders stays a plain literal (with `{{`/`}}` unescaped); an invalid
/// body was already reported by the lexer and keeps its raw text.
fn string_expression(literal: Span, text: String) -> ExprKind {
    let Ok(parts) = split_interpolation(&text) else {
        return ExprKind::StringLiteral(text);
    };
    if !parts.iter().any(|part| matches!(part, RawPart::Name(..))) {
        return ExprKind::StringLiteral(match parts.into_iter().next() {
            Some(RawPart::Text(text)) => decode_string_escapes(&text),
            _ => String::new(),
        });
    }
    ExprKind::Interpolation(
        parts
            .into_iter()
            .map(|part| match part {
                RawPart::Text(text) => InterpolationPart::Text(decode_string_escapes(&text)),
                RawPart::Name(name, start, end, format) => {
                    let value = Expr {
                        span: Span {
                            source: literal.source,
                            start: literal.start + 1 + start,
                            end: literal.start + 1 + end,
                        },
                        kind: ExprKind::Path(vec![name]),
                    };
                    format.map_or(InterpolationPart::Value(value.clone()), |format| {
                        InterpolationPart::FormattedValue(value, format)
                    })
                }
            })
            .collect(),
    )
}

fn decode_string_escapes(text: &str) -> String {
    let mut decoded = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some(escaped) => {
                    if let Some(character) = string_escape(escaped) {
                        decoded.push(character);
                    } else {
                        decoded.push('\\');
                        decoded.push(escaped);
                    }
                }
                None => decoded.push('\\'),
            }
        } else {
            decoded.push(c);
        }
    }
    decoded
}

/// Parse declarations, recovering at declaration and statement boundaries.
/// SE002 denotes an unexpected token or a missing required token.
pub fn parse(source: SourceId, text: &str) -> ParseResult {
    parse_with(source, text, true)
}

/// The tree as written, without rewriting associated functions into module
/// functions; the formatter needs the source layout.
pub(crate) fn parse_surface(source: SourceId, text: &str) -> ParseResult {
    parse_with(source, text, false)
}

fn parse_with(source: SourceId, text: &str, rewrite: bool) -> ParseResult {
    let lexed = lex(source, text);
    let mut p = Parser {
        tokens: lexed.tokens,
        pos: 0,
        no_struct: false,
        range_bound: None,
        diagnostics: lexed.diagnostics,
        warnings: Vec::new(),
        pending: Vec::new(),
    };
    let mut items = Vec::new();
    while !p.eof() {
        let before = p.pos;
        match p.item() {
            Ok(item) => match &item.kind {
                ItemKind::Use {
                    public,
                    path,
                    group,
                    ..
                } if !group.is_empty() => {
                    for member in group {
                        let mut qualified = path.clone();
                        qualified.push(member.name.clone());
                        items.push(Node {
                            span: item.span,
                            kind: ItemKind::Use {
                                public: *public,
                                path: qualified,
                                alias: member.alias.clone(),
                                group: Vec::new(),
                            },
                        });
                    }
                }
                _ => items.push(item),
            },
            Err(()) => {
                if p.pos == before {
                    p.bump();
                }
                while !p.eof()
                    && !["pub", "fn", "use", "type", "interface", "extend"]
                        .iter()
                        .any(|s| p.at(s))
                    && !(p.at("test") && p.next_at("fn"))
                {
                    p.bump();
                }
            }
        }
        items.append(&mut p.pending);
    }
    let mut module = Module { items };
    self_type::resolve(&mut module, &mut p.diagnostics);
    if rewrite {
        associated::resolve(&mut module, &mut p.diagnostics);
    }
    ParseResult {
        module,
        diagnostics: p.diagnostics,
        warnings: p.warnings,
    }
}
struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// A following brace starts a control-flow block. Struct literals need parentheses.
    no_struct: bool,
    /// Set while a `loop ... in` header's first bound is parsed (outside any
    /// brackets): the only place a `..` may follow an expression.
    range_bound: Option<usize>,
    diagnostics: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    pending: Vec<Item>,
}
type PResult<T> = Result<T, ()>;
/// How a parsed `try` is lowered to match arms.
enum TryArms {
    /// `try e else [name] { handler }`.
    Handler((Option<String>, Block)),
    /// `try e;` discards a failure and the success value.
    Discard,
    /// `target = try e;` assigns the success value and leaves the target alone
    /// on failure.
    Assign(Expr),
}
impl Parser {
    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }
    fn eof(&self) -> bool {
        self.current().kind == TokenKind::Eof
    }
    fn at(&self, value: &str) -> bool {
        match &self.current().kind {
            TokenKind::Word(s) | TokenKind::Symbol(s) => s == value,
            _ => false,
        }
    }
    /// Whether a word is a plain identifier, not a reserved word.
    fn is_identifier(&self, word: &str) -> bool {
        ![
            "pub", "fn", "use", "as", "type", "let", "var", "borrow", "share", "return", "loop",
            "break", "continue", "if", "else", "true", "false", "while", "struct", "enum",
            "import", "export", "match", "try", "const",
        ]
        .contains(&word)
    }
    fn next_kind(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos + 1).map(|token| &token.kind)
    }
    fn next_at(&self, value: &str) -> bool {
        self.tokens
            .get(self.pos + 1)
            .is_some_and(|token| match &token.kind {
                TokenKind::Word(s) | TokenKind::Symbol(s) => s == value,
                _ => false,
            })
    }
    fn bump(&mut self) -> Token {
        let t = self.current().clone();
        if !self.eof() {
            self.pos += 1;
        }
        t
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn fail<T>(&mut self, message: impl Into<String>) -> PResult<T> {
        self.diagnostics
            .push(diagnostic(2, self.current().span, message));
        Err(())
    }
    fn expect(&mut self, s: &str) -> PResult<()> {
        if self.eat(s) {
            Ok(())
        } else {
            self.fail(format!("expected '{s}'"))
        }
    }
    fn span(&self, start: usize) -> Span {
        Span {
            source: self.current().span.source,
            start,
            end: self.tokens[self.pos.saturating_sub(1)].span.end.max(start),
        }
    }
    fn name(&mut self) -> PResult<String> {
        match &self.current().kind {
            TokenKind::Word(s) if self.is_identifier(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            _ => self.fail("expected identifier"),
        }
    }
    fn member_name(&mut self) -> PResult<String> {
        if let TokenKind::Number(raw) = &self.current().kind {
            if raw.suffix.is_none()
                && raw
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || byte == b'_')
            {
                let member = raw.replace('_', "");
                self.bump();
                return Ok(member);
            }
        }
        if self.at("borrow") || self.at("share") {
            let name = match &self.current().kind {
                TokenKind::Word(name) => name.clone(),
                _ => unreachable!("keyword token must be a word"),
            };
            self.bump();
            Ok(name)
        } else {
            self.name()
        }
    }
    fn tuple_label_ahead(&self) -> bool {
        matches!(self.current().kind, TokenKind::Word(_)) && self.next_at(":")
    }
    fn path(&mut self) -> PResult<Vec<String>> {
        let mut p = vec![self.name()?];
        while self.eat("::") {
            p.push(self.name()?);
        }
        Ok(p)
    }
    pub(crate) fn import_path(&mut self) -> PResult<Vec<String>> {
        let mut path = vec![self.name()?];
        while self.at("::") && !self.next_at("{") {
            self.bump();
            path.push(self.name()?);
        }
        Ok(path)
    }
    /// A type including the `T ! E` fallible operator (`Result<T, E>`).
    /// `?` binds tighter than `!`; the error side is a single postfix type.
    fn ty(&mut self) -> PResult<Type> {
        let start = self.current().span.start;
        let value = self.ty_postfix()?;
        if !self.eat("!") {
            return Ok(value);
        }
        let error = self.error_operand()?;
        Ok(Type {
            span: self.span(start),
            path: vec!["!".into()],
            arguments: vec![TypeArgument::Type(value), error],
        })
    }
    /// The error side of `T ! E`: a postfix type, or a parenthesized reference
    /// such as `(borrow E)`. Grouping is syntax only; transport gates still apply.
    fn error_operand(&mut self) -> PResult<TypeArgument> {
        if self.at("(") && (self.next_at("borrow") || self.next_at("share")) {
            let saved = (self.pos, self.diagnostics.len());
            self.bump();
            let start = self.current().span.start;
            let access = self.access();
            let referent = self.ty()?;
            let span = self.span(start);
            self.expect(")")?;
            if !self.at("?") {
                return Ok(TypeArgument::Reference {
                    span,
                    access,
                    referent,
                });
            }
            // `(borrow E)?` is an optional reference: parse it as a postfix type.
            self.pos = saved.0;
            self.diagnostics.truncate(saved.1);
        }
        Ok(TypeArgument::Type(self.ty_postfix()?))
    }
    /// A type without the `!` operator: optional suffixes bind here.
    fn ty_postfix(&mut self) -> PResult<Type> {
        let start = self.current().span.start;
        if self.at("fn") && self.next_at("(") {
            self.bump();
            return self.function_type(start);
        }
        if self.at("var") && self.next_at("fn") {
            // `var fn(...) -> R`: an owned function value whose environment
            // may change when it is called. The path is `\0fn`, `var`.
            self.bump();
            self.bump();
            if !self.at("(") {
                return self.fail("expected `(` after `var fn`");
            }
            let mut ty = self.function_type(start)?;
            ty.path.push("var".into());
            return Ok(ty);
        }
        if self.at("{") {
            self.expect("{")?;
            if self.at("}") {
                return self.fail("an anonymous record type needs at least one named field");
            }
            let mut fields = Vec::new();
            while !self.at("}") && !self.eof() {
                let label = self.name()?;
                self.expect(":")?;
                let ty = self.ty()?;
                fields.push(TypeArgument::TupleField {
                    label: Some(label),
                    ty: Box::new(ty),
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("}")?;
            return Ok(Type {
                span: self.span(start),
                path: vec!["\0record".into()],
                arguments: fields,
            });
        }
        if self.eat("enum") {
            self.expect("[")?;
            let mut path = vec!["\0enum".into()];
            let mut arguments = Vec::new();
            while !self.at("]") && !self.eof() {
                let variant = self.name()?;
                path.push(variant.clone());
                if self.at("(") {
                    self.expect("(")?;
                    let mut payload = Vec::new();
                    while !self.at(")") && !self.eof() {
                        payload.push(TypeArgument::Type(self.ty()?));
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                    if !payload.is_empty() {
                        arguments.push(TypeArgument::TupleField {
                            label: Some(variant),
                            ty: Box::new(Type {
                                span: self.span(start),
                                path: vec!["\0tuple".into()],
                                arguments: payload,
                            }),
                        });
                    }
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("]")?;
            if path.len() == 1 {
                return self.fail("an anonymous enum type needs at least one variant");
            }
            return Ok(Type {
                span: self.span(start),
                path,
                arguments,
            });
        }
        if self.eat("(") {
            if self.eat(")") {
                return Ok(Type {
                    span: self.span(start),
                    path: vec!["\0tuple".into()],
                    arguments: Vec::new(),
                });
            }
            let first_label = if self.tuple_label_ahead() {
                let name = self.name()?;
                self.expect(":")?;
                Some(name)
            } else {
                None
            };
            let access_start = self.current().span.start;
            let access = self.access();
            let referent = self.ty()?;
            let reference_span = self.span(access_start);
            if access == Access::Owned && self.eat(",") {
                let mut elements = vec![TypeArgument::TupleField {
                    label: first_label,
                    ty: Box::new(referent),
                }];
                while !self.at(")") && !self.eof() {
                    let label = if self.tuple_label_ahead() {
                        let name = self.name()?;
                        self.expect(":")?;
                        Some(name)
                    } else {
                        None
                    };
                    elements.push(TypeArgument::TupleField {
                        label,
                        ty: Box::new(self.ty()?),
                    });
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
                let mut ty = Type {
                    span: self.span(start),
                    path: vec!["\0tuple".into()],
                    arguments: elements,
                };
                // Optional suffixes bind to a tuple type like any other type.
                while self.eat("?") {
                    ty = Type {
                        span: self.span(start),
                        path: vec!["?".into()],
                        arguments: vec![TypeArgument::Type(ty)],
                    };
                }
                return Ok(ty);
            }
            if first_label.is_some() {
                return self.fail("a labeled tuple type needs tuple delimiters");
            }
            self.expect(")")?;
            if access != Access::Owned {
                if !self.eat("?") {
                    return self.fail("parenthesized reference types require an optional suffix");
                }
                return Ok(Type {
                    span: self.span(start),
                    path: vec!["?".into()],
                    arguments: vec![TypeArgument::Reference {
                        span: reference_span,
                        access,
                        referent,
                    }],
                });
            }
            let mut ty = referent;
            while self.eat("?") {
                ty = Type {
                    span: self.span(start),
                    path: vec!["?".into()],
                    arguments: vec![TypeArgument::Type(ty)],
                };
            }
            return Ok(ty);
        }
        let path = self.path()?;
        let mut arguments = Vec::new();
        if self.eat("<") {
            let template = templates::lookup_applied(&path);
            let mut index = 0;
            while !self.at(">") && !self.eof() {
                if index > 0 {
                    self.expect(",")?;
                }
                let parameter = template.and_then(|t| t.parameters.get(index));
                arguments.push(match parameter {
                    Some(templates::ParameterKind::Integer) => {
                        if matches!(self.current().kind, TokenKind::Number(_)) {
                            TypeArgument::Integer(self.integer_literal()?)
                        } else {
                            let name = self.name()?;
                            if !name.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
                                return self.fail(
                                    "expected nonnegative integer literal or const parameter",
                                );
                            }
                            TypeArgument::Const(name)
                        }
                    }
                    None if matches!(self.current().kind, TokenKind::Number(_)) => {
                        TypeArgument::Integer(self.integer_literal()?)
                    }
                    _ => {
                        let start = self.current().span.start;
                        let access = self.access();
                        let referent = self.ty()?;
                        match access {
                            Access::Owned => TypeArgument::Type(referent),
                            Access::Borrow | Access::Share => TypeArgument::Reference {
                                span: self.span(start),
                                access,
                                referent,
                            },
                        }
                    }
                });
                index += 1;
                if !self.at(",") {
                    break;
                }
            }
            self.expect(">")?;
            if let Some(template) = template {
                if arguments.len() != template.parameters.len() {
                    return self.fail(template.argument_error);
                }
            }
            if path.len() == 1
                && matches!(
                    path[0].as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "f32"
                        | "f64"
                        | "bool"
                        | "string"
                        | "char"
                )
            {
                return self.fail("primitive types do not accept generic arguments");
            }
        } else if path == ["array"] {
            return self.fail("expected array<element type, length>");
        }
        let mut ty = Type {
            span: self.span(start),
            path,
            arguments,
        };
        while self.eat("?") {
            ty = Type {
                span: self.span(start),
                path: vec!["?".into()],
                arguments: vec![TypeArgument::Type(ty)],
            };
        }
        Ok(ty)
    }
    /// `fn(T1, borrow T2) -> R` after the `fn` keyword. Parameters are
    /// `Type` (owned) or `Reference` arguments; the result is always the last
    /// argument (`Unit` when omitted). The path is `\0fn` (`\0fn`, `var` for
    /// `var fn`).
    fn function_type(&mut self, start: usize) -> PResult<Type> {
        self.expect("(")?;
        let mut arguments = Vec::new();
        while !self.at(")") && !self.eof() {
            let parameter_start = self.current().span.start;
            let access = self.access();
            let ty = self.ty()?;
            arguments.push(match access {
                Access::Owned => TypeArgument::Type(ty),
                Access::Borrow | Access::Share => TypeArgument::Reference {
                    span: self.span(parameter_start),
                    access,
                    referent: ty,
                },
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let result = if self.eat("->") {
            self.ty()?
        } else {
            Type {
                span: self.span(start),
                path: vec!["\0unit".into()],
                arguments: Vec::new(),
            }
        };
        arguments.push(TypeArgument::Type(result));
        Ok(Type {
            span: self.span(start),
            path: vec!["\0fn".into()],
            arguments,
        })
    }
    /// `=> expr` after a function head: a block that is only its tail value.
    /// `=> place = expr` (or any compound assignment, `=> total += x`) is a
    /// block that is only that assignment statement, so its value is Unit.
    fn expression_body(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        let tail = self.nested(|p| p.expr(0))?;
        if [
            "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ]
        .iter()
        .any(|symbol| self.at(symbol))
        {
            let operator = match self.bump().kind {
                TokenKind::Symbol(symbol) => symbol,
                _ => unreachable!(),
            };
            let value = self.nested(|p| p.expr(0))?;
            let span = self.span(start);
            return Ok(Block {
                span,
                statements: vec![Node {
                    span,
                    kind: StatementKind::Assign {
                        target: tail,
                        operator,
                        value,
                    },
                }],
                tail: None,
            });
        }
        Ok(Block {
            span: self.span(start),
            statements: Vec::new(),
            tail: Some(Box::new(tail)),
        })
    }
    /// An anonymous function after the `fn` keyword.
    fn anonymous_function(&mut self, start: usize) -> PResult<Expr> {
        self.expect("(")?;
        let mut parameters = Vec::new();
        while !self.at(")") && !self.eof() {
            let parameter_start = self.current().span.start;
            let mutable = self.eat("var");
            let name = self.name()?;
            let (access, ty) = if self.eat(":") {
                let access = self.access();
                (access, Some(self.ty()?))
            } else {
                (Access::Owned, None)
            };
            parameters.push(AnonymousParameter {
                span: self.span(parameter_start),
                mutable,
                name,
                access,
                ty,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let result = if self.eat("->") {
            Some(self.ty()?)
        } else {
            None
        };
        let expression = self.at("=>");
        let body = if self.eat("=>") {
            self.expression_body()?
        } else if self.at("{") {
            self.block()?
        } else {
            return self.fail("expected `=>` or a block as the body of an anonymous function");
        };
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::Function(Box::new(AnonymousFunction {
                parameters,
                result,
                body,
                expression,
            })),
        })
    }
    /// Report a non-failing warning. The channel (`ParseResult::warnings`, then
    /// `Resolution::warnings`, then the CLI) currently has no producer: the
    /// migration warnings MW001 to MW003 were removed with the old type spellings.
    #[allow(dead_code)]
    fn warn(&mut self, code: DiagnosticCode, start: usize, message: String) {
        let mut warning = Diagnostic::new(code, Severity::Warning, message);
        warning.span = Some(self.span(start));
        self.warnings.push(warning);
    }
    fn access(&mut self) -> Access {
        if self.eat("borrow") {
            Access::Borrow
        } else if self.eat("share") {
            Access::Share
        } else {
            Access::Owned
        }
    }
    fn integer_literal(&mut self) -> PResult<IntegerLiteral> {
        match self.current().kind.clone() {
            TokenKind::Number(raw)
                if raw.suffix.is_none() && raw.bytes().all(|b| b.is_ascii_digit() || b == b'_') =>
            {
                let span = self.bump().span;
                Ok(IntegerLiteral {
                    span,
                    raw: raw.canonical,
                })
            }
            _ => self.fail("expected nonnegative integer literal"),
        }
    }
    fn block(&mut self) -> PResult<Block> {
        let saved = std::mem::replace(&mut self.no_struct, false);
        let block = self.block_inner();
        self.no_struct = saved;
        block
    }
    fn block_inner(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        self.expect("{")?;
        let mut statements = Vec::new();
        let mut tail = None;
        while !self.at("}") && !self.eof() {
            let before = self.pos;
            match self.statement() {
                Ok((Some(s), _)) => statements.push(s),
                Ok((None, Some(e))) => {
                    tail = Some(Box::new(e));
                    break;
                }
                Ok(_) => {}
                Err(()) => {
                    if self.pos == before {
                        self.bump();
                    }
                    let mut depth = 0;
                    while !self.eof() {
                        if self.at("}") && depth == 0 {
                            break;
                        }
                        if self.at("{") {
                            depth += 1;
                        }
                        if self.at("}") {
                            depth -= 1;
                        }
                        if self.eat(";") && depth == 0 {
                            break;
                        }
                        self.bump();
                    }
                }
            }
        }
        self.expect("}")?;
        Ok(Block {
            span: self.span(start),
            statements,
            tail,
        })
    }
    /// A binding head `Name {` or `a::Name {` marks a destructuring pattern.
    fn at_destructure(&self) -> bool {
        let mut at = self.pos;
        loop {
            if !matches!(
                self.tokens.get(at),
                Some(Token {
                    kind: TokenKind::Word(_),
                    ..
                })
            ) {
                return false;
            }
            match self.tokens.get(at + 1) {
                Some(Token {
                    kind: TokenKind::Symbol(s),
                    ..
                }) if s == "{" => return true,
                Some(Token {
                    kind: TokenKind::Symbol(s),
                    ..
                }) if s == "::" => at += 2,
                _ => return false,
            }
        }
    }
    /// `{ field, field: alias, ... }`. Nested patterns and `..` are gated.
    fn field_patterns(&mut self) -> PResult<Vec<FieldPattern>> {
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            if self.at("..") {
                return self
                    .fail("`..` in a destructuring pattern is not supported; name every field");
            }
            let field = self.name()?;
            let binding = if self.eat(":") {
                let alias = self.name()?;
                if self.at("{") || self.at("::") {
                    return self.fail(
                        "nested destructuring patterns are not supported yet; bind the field to a name",
                    );
                }
                alias
            } else {
                if self.at("{") {
                    return self.fail(
                        "nested destructuring patterns are not supported yet; bind the field to a name",
                    );
                }
                field.clone()
            };
            fields.push(FieldPattern {
                span: self.span(start),
                field,
                binding,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok(fields)
    }
    /// Positional tuple bindings. Nested patterns and discard bindings retain
    /// their tuple position so lowering can consume every slot exactly once.
    fn tuple_bindings(&mut self) -> PResult<Vec<TupleBinding>> {
        self.expect("(")?;
        let mut elements = Vec::new();
        while !self.at(")") && !self.eof() {
            let start = self.current().span.start;
            let (binding, nested) = if self.at("(") {
                (String::new(), Some(self.tuple_bindings()?))
            } else {
                let binding = self.name()?;
                if self.at("(") || self.at("{") || self.at("::") {
                    return self
                        .fail("expected a tuple binding, wildcard, or nested tuple pattern");
                }
                if self.at(":") {
                    return self.fail(
                        "tuple destructuring aliases are not supported yet; use positional bindings",
                    );
                }
                (binding, None)
            };
            elements.push(TupleBinding {
                span: self.span(start),
                binding,
                nested,
            });
            if !self.eat(",") {
                if !self.at(")") {
                    return self.fail("expected `,` or `)` in tuple destructuring pattern");
                }
                if elements.len() == 1 {
                    return self
                        .fail("a one-element tuple destructuring pattern needs a trailing comma");
                }
                break;
            }
        }
        self.expect(")")?;
        Ok(elements)
    }
    fn statement(&mut self) -> PResult<(Option<Statement>, Option<Expr>)> {
        let start = self.current().span.start;
        let kind = if self.at("let") || self.at("var") {
            let mutable = self.eat("var");
            if !mutable {
                self.expect("let")?;
            }
            if self.at("(") {
                let elements = self.tuple_bindings()?;
                self.expect(":=")?;
                let value = self.expr(0)?;
                self.expect(";")?;
                return Ok((
                    Some(Statement {
                        span: self.span(start),
                        kind: StatementKind::TupleDestructure {
                            mutable,
                            elements,
                            value,
                        },
                    }),
                    None,
                ));
            }
            if self.at_destructure() {
                let path = self.path()?;
                let fields = self.field_patterns()?;
                self.expect(":=")?;
                let value = self.expr(0)?;
                self.expect(";")?;
                return Ok((
                    Some(Statement {
                        span: self.span(start),
                        kind: StatementKind::Destructure {
                            mutable,
                            path,
                            fields,
                            value,
                        },
                    }),
                    None,
                ));
            }
            let name = self.name()?;
            let annotation = if self.eat(":=") {
                None
            } else {
                self.expect(":")?;
                let ty = self.ty()?;
                self.expect("=")?;
                Some(ty)
            };
            let value = self.expr(0)?;
            self.expect(";")?;
            StatementKind::Binding {
                mutable,
                name,
                annotation,
                value,
            }
        } else if self.eat("return") {
            let value = if self.at(";") {
                None
            } else {
                Some(self.expr(0)?)
            };
            self.expect(";")?;
            StatementKind::Return(value)
        } else if self.eat("loop") {
            if self.at("{") {
                StatementKind::Loop(self.block()?)
            } else if self.eat("if") {
                let saved = std::mem::replace(&mut self.no_struct, true);
                let condition = self.expr(0);
                self.no_struct = saved;
                StatementKind::LoopIf {
                    condition: condition?,
                    body: self.block()?,
                }
            } else {
                let binding = self.name()?;
                self.expect("in")?;
                let saved = std::mem::replace(&mut self.no_struct, true);
                self.range_bound = Some(self.pos);
                let items = self.expr(0);
                self.range_bound = None;
                match items {
                    Ok(start) if self.at("..") || self.at("..=") => {
                        let inclusive = self.at("..=");
                        self.bump();
                        let end = self.expr(0);
                        self.no_struct = saved;
                        StatementKind::RangeLoop {
                            binding,
                            start,
                            end: end?,
                            inclusive,
                            body: self.block()?,
                        }
                    }
                    other => {
                        self.no_struct = saved;
                        StatementKind::ForEach {
                            binding,
                            items: other?,
                            body: self.block()?,
                        }
                    }
                }
            }
        } else if self.eat("break") {
            self.expect(";")?;
            StatementKind::Break
        } else if self.eat("continue") {
            self.expect(";")?;
            StatementKind::Continue
        } else if self.at("try") {
            let (try_span, operand, handler) = self.try_parts()?;
            let arms = match handler {
                Some(handler) => {
                    // `try e else { ... }` ends at its closing brace. Without a
                    // `;` and directly before the block's `}`, it is the
                    // block's tail value.
                    if !self.eat(";") && self.at("}") {
                        return Ok((
                            None,
                            Some(Self::try_match(
                                try_span,
                                operand,
                                TryArms::Handler(handler),
                            )),
                        ));
                    }
                    TryArms::Handler(handler)
                }
                None => {
                    if !self.at(";") {
                        return self.try_needs_else(try_span);
                    }
                    self.expect(";")?;
                    TryArms::Discard
                }
            };
            StatementKind::Expression(Self::try_match(try_span, operand, arms))
        } else {
            // A block-like expression at the start of a statement ends at its
            // closing brace: no postfix or binary continuation.
            let block_start = self.at("{") || self.at("if") || self.at("match");
            let e = if block_start {
                self.block_like(true)?
            } else {
                self.expr(0)?
            };
            if [
                "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
            ]
            .iter()
            .any(|s| self.at(s))
            {
                let operator = match self.bump().kind {
                    TokenKind::Symbol(s) => s,
                    _ => unreachable!(),
                };
                if self.at("try") {
                    let saved = self.pos;
                    let (try_span, operand, handler) = self.try_parts()?;
                    if handler.is_none() {
                        if operator != "=" {
                            self.diagnostics.push(diagnostic(
                                2,
                                try_span,
                                format!(
                                    "`try` without `else` supports only plain `=` assignment, not `{operator}`; write `try expr else name {{ ... }}`"
                                ),
                            ));
                            return Err(());
                        }
                        self.expect(";")?;
                        let kind = StatementKind::Expression(Self::try_match(
                            try_span,
                            operand,
                            TryArms::Assign(e),
                        ));
                        return Ok((
                            Some(Node {
                                span: self.span(start),
                                kind,
                            }),
                            None,
                        ));
                    }
                    self.pos = saved;
                }
                let value = self.expr(0)?;
                self.expect(";")?;
                StatementKind::Assign {
                    target: e,
                    operator,
                    value,
                }
            } else if self.eat(";") {
                StatementKind::Expression(e)
            } else if self.at("}") {
                return Ok((None, Some(e)));
            } else if block_start {
                StatementKind::Expression(e)
            } else {
                return self.fail("expected ';' or block end after expression");
            }
        };
        Ok((
            Some(Node {
                span: self.span(start),
                kind,
            }),
            None,
        ))
    }
    /// Parses a bare block or an `if`/`else` chain, starting at `{` or `if`.
    /// In statement position (`statement == true`) the `else` chain is also
    /// parsed block-only, so the statement ends at its final `}`. Elsewhere the
    /// `else` operand keeps its original full-expression parsing.
    fn block_like(&mut self, statement: bool) -> PResult<Expr> {
        let start = self.current().span.start;
        if self.at("{") {
            let b = self.block()?;
            return Ok(Node {
                span: b.span,
                kind: ExprKind::Block(b),
            });
        }
        if self.at("match") {
            return self.match_expr();
        }
        self.expect("if")?;
        let condition = Box::new(self.before_block()?);
        let then_branch = self.block()?;
        let else_branch = if self.eat("else") {
            if !self.at("if") && !self.at("{") {
                return self.fail("expected 'if' or block after 'else'");
            }
            Some(Box::new(if statement {
                self.block_like(true)?
            } else {
                self.expr(0)?
            }))
        } else {
            None
        };
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::If {
                condition,
                then_branch,
                else_branch,
            },
        })
    }
    /// `match scrutinee { pattern => body, ... }`, starting at `match`. An arm
    /// whose body is block-like (`{`, `if`, `match`) may omit its comma.
    fn match_expr(&mut self) -> PResult<Expr> {
        let start = self.current().span.start;
        self.expect("match")?;
        let scrutinee = Box::new(self.before_block()?);
        self.expect("{")?;
        let mut arms = Vec::new();
        self.nested(|p| {
            while !p.at("}") && !p.eof() {
                let arm_start = p.current().span.start;
                let pattern = p.pattern()?;
                let guard = if p.eat("if") { Some(p.expr(0)?) } else { None };
                p.expect("=>")?;
                let block_start = p.at("{") || p.at("if") || p.at("match");
                let body = if block_start {
                    p.block_like(true)?
                } else if p.at("return") || p.at("break") || p.at("continue") {
                    p.divergent_arm()?
                } else {
                    p.expr(0)?
                };
                arms.push(MatchArm {
                    span: p.span(arm_start),
                    pattern,
                    guard,
                    body,
                });
                if !p.eat(",") && !block_start && !p.at("}") {
                    return p.fail("expected ',' or '}' after match arm");
                }
            }
            Ok(())
        })?;
        self.expect("}")?;
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::Match { scrutinee, arms },
        })
    }
    fn try_needs_else<T>(&mut self, span: Span) -> PResult<T> {
        self.diagnostics.push(diagnostic(
            2,
            span,
            "`try` needs `else`; write `try expr else name { ... }`, or use it without `else` only as `target = try expr;` or as a statement `try expr;`",
        ));
        Err(())
    }
    /// `try operand [else [name] { handler }]`, starting at `try`. The operand
    /// is a unary-level expression, so `try a.b(c) else e { ... }` reads
    /// `try (a.b(c))`; a following `else` belongs to this (nearest) `try`.
    #[allow(clippy::type_complexity)]
    fn try_parts(&mut self) -> PResult<(Span, Expr, Option<(Option<String>, Block)>)> {
        let start = self.current().span.start;
        self.expect("try")?;
        let operand = self.expr(13)?;
        let handler = if self.eat("else") {
            let name = if self.at("{") {
                None
            } else {
                Some(self.name()?)
            };
            Some((name, self.block()?))
        } else {
            None
        };
        Ok((self.span(start), operand, handler))
    }
    /// `try` is matching sugar. The built-in variant markers `$try_ok` and
    /// `$try_err` resolve to `Ok`/`Err` on a `T ! E` value and to
    /// `Some`/`None` on a `T?` value when the match is checked.
    fn try_match(span: Span, operand: Expr, arms: TryArms) -> Expr {
        const VALUE: &str = "$try_value";
        let marker = |name: &str, slots: Vec<Pattern>| Pattern {
            span,
            kind: PatternKind::Variant {
                path: vec![name.to_string()],
                slots,
            },
        };
        let binding = |name: &str| Pattern {
            span,
            kind: PatternKind::Binding(name.to_string()),
        };
        let empty_block = || Node {
            span,
            kind: ExprKind::Block(Block {
                span,
                statements: Vec::new(),
                tail: None,
            }),
        };
        let value_path = || Node {
            span,
            kind: ExprKind::Path(vec![VALUE.to_string()]),
        };
        let (ok, err) = match arms {
            TryArms::Handler((name, handler)) => (
                MatchArm {
                    span,
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: value_path(),
                },
                MatchArm {
                    span: handler.span,
                    pattern: marker("$try_err", name.iter().map(|n| binding(n)).collect()),
                    guard: None,
                    body: Node {
                        span: handler.span,
                        kind: ExprKind::Block(handler),
                    },
                },
            ),
            TryArms::Discard => (
                MatchArm {
                    span,
                    // Bound (not `_`) so an owned success value is moved into
                    // the arm and released there.
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: empty_block(),
                },
                MatchArm {
                    span,
                    pattern: marker("$try_err", Vec::new()),
                    guard: None,
                    body: empty_block(),
                },
            ),
            TryArms::Assign(target) => {
                let assign = Node {
                    span,
                    kind: StatementKind::Assign {
                        target,
                        operator: "=".to_string(),
                        value: value_path(),
                    },
                };
                (
                    MatchArm {
                        span,
                        pattern: marker("$try_ok", vec![binding(VALUE)]),
                        guard: None,
                        body: Node {
                            span,
                            kind: ExprKind::Block(Block {
                                span,
                                statements: vec![assign],
                                tail: None,
                            }),
                        },
                    },
                    MatchArm {
                        span,
                        pattern: marker("$try_err", Vec::new()),
                        guard: None,
                        body: empty_block(),
                    },
                )
            }
        };
        Node {
            span,
            kind: ExprKind::Match {
                scrutinee: Box::new(operand),
                arms: vec![ok, err],
            },
        }
    }
    /// `return [expr]`, `break` or `continue` written directly as an arm body.
    /// It is parsed as a one-statement block, which never falls through.
    fn divergent_arm(&mut self) -> PResult<Expr> {
        let start = self.current().span.start;
        let kind = if self.eat("return") {
            let value = if self.at(",") || self.at("}") {
                None
            } else {
                Some(self.expr(0)?)
            };
            StatementKind::Return(value)
        } else if self.eat("break") {
            StatementKind::Break
        } else {
            self.expect("continue")?;
            StatementKind::Continue
        };
        let span = self.span(start);
        Ok(Node {
            span,
            kind: ExprKind::Block(Block {
                span,
                statements: vec![Node { span, kind }],
                tail: None,
            }),
        })
    }
    /// One pattern at any nesting depth, with `|` alternatives.
    fn pattern(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        let first = self.pattern_alternative()?;
        if !self.at("|") {
            return Ok(first);
        }
        let mut alternatives = vec![first];
        while self.eat("|") {
            alternatives.push(self.pattern_alternative()?);
        }
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Or(alternatives),
        })
    }
    /// One alternative: `_`, a literal, a binding name, a variant path with
    /// optional parenthesized sub-patterns, a binding-at pattern, or a tuple.
    fn pattern_alternative(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        if let Some(literal) = self.literal_pattern()? {
            let inclusive = if self.eat("..=") {
                Some(true)
            } else if self.eat("..") {
                Some(false)
            } else {
                None
            };
            if let Some(inclusive) = inclusive {
                let Some(end) = self.literal_pattern()? else {
                    return self
                        .fail("an integer range pattern needs an integer literal end bound");
                };
                return Ok(Pattern {
                    span: self.span(start),
                    kind: PatternKind::Range {
                        start: Box::new(literal),
                        end: Box::new(end),
                        inclusive,
                    },
                });
            }
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Literal(Box::new(literal)),
            });
        }
        if self.at("(") {
            return self.tuple_pattern();
        }
        let type_start = self.pos;
        let ty = self.ty()?;
        if self.at("{") {
            let (fields, rest) = self.struct_match_pattern()?;
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Struct { ty, fields, rest },
            });
        }
        self.pos = type_start;
        let path = self.path()?;
        if self.eat("@") {
            if path.len() != 1 || path[0] == "_" {
                return self.fail("the left side of `@` must be a binding name");
            }
            let nested = self.pattern_alternative()?;
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::At {
                    binding: path.into_iter().next().unwrap(),
                    pattern: Box::new(nested),
                },
            });
        }
        if path == ["_"] {
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Wildcard,
            });
        }
        if !self.at("(") {
            let kind = if path.len() == 1 {
                PatternKind::Binding(path.into_iter().next().unwrap())
            } else {
                PatternKind::Variant {
                    path,
                    slots: Vec::new(),
                }
            };
            return Ok(Pattern {
                span: self.span(start),
                kind,
            });
        }
        self.expect("(")?;
        let mut slots = Vec::new();
        while !self.at(")") && !self.eof() {
            slots.push(self.pattern()?);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Variant { path, slots },
        })
    }
    fn struct_match_pattern(&mut self) -> PResult<(Vec<StructPatternField>, bool)> {
        self.expect("{")?;
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at("}") && !self.eof() {
            if self.eat("..") {
                rest = true;
                if self.eat(",") && !self.at("}") {
                    return self.fail("`..` must be the final entry in a struct pattern");
                }
                break;
            }
            let start = self.current().span.start;
            let field = self.name()?;
            let pattern = if self.eat(":") {
                self.pattern()?
            } else {
                Pattern {
                    span: self.span(start),
                    kind: PatternKind::Binding(field.clone()),
                }
            };
            fields.push(StructPatternField {
                span: self.span(start),
                field,
                pattern,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok((fields, rest))
    }
    /// A number (optionally negative), boolean, character or string literal
    /// used as a pattern.
    fn literal_pattern(&mut self) -> PResult<Option<Expr>> {
        let start = self.current().span.start;
        let negative = self.at("-") && matches!(self.next_kind(), Some(TokenKind::Number(_)));
        if negative {
            self.bump();
        }
        let mut number_span = None;
        let kind = match self.current().kind.clone() {
            TokenKind::Number(raw) => {
                number_span = Some(self.current().span);
                self.bump();
                ExprKind::Number(raw)
            }
            _ if negative => unreachable!("a `-` is consumed only before a number"),
            TokenKind::CharLiteral(value) => {
                self.bump();
                ExprKind::CharLiteral(value)
            }
            TokenKind::StringLiteral(text) => {
                let literal = self.current().span;
                self.bump();
                match string_expression(literal, text) {
                    ExprKind::Interpolation(_) => {
                        return self.fail("a string pattern cannot contain `{name}` placeholders; write `{{` and `}}` for literal braces");
                    }
                    kind => kind,
                }
            }
            TokenKind::RawStringLiteral(text) => {
                self.bump();
                ExprKind::StringLiteral(text)
            }
            TokenKind::Word(word) if word == "true" || word == "false" => {
                self.bump();
                ExprKind::Bool(word == "true")
            }
            _ => return Ok(None),
        };
        let span = self.span(start);
        let literal = Node { span, kind };
        Ok(Some(if negative {
            let operand = Node {
                span: number_span.unwrap_or(span),
                kind: literal.kind,
            };
            Node {
                span,
                kind: ExprKind::Unary {
                    operator: "-".into(),
                    operand: Box::new(operand),
                },
            }
        } else {
            literal
        }))
    }
    /// `(p)` groups one pattern; `(p, q)` and `(p,)` are tuple patterns.
    fn tuple_pattern(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        self.expect("(")?;
        let mut elements = Vec::new();
        let mut trailing_comma = false;
        while !self.at(")") && !self.eof() {
            elements.push(self.pattern()?);
            trailing_comma = self.eat(",");
            if !trailing_comma {
                break;
            }
        }
        self.expect(")")?;
        if elements.is_empty() {
            return self.fail("an empty tuple pattern is not supported");
        }
        if elements.len() == 1 && !trailing_comma {
            return Ok(elements.pop().unwrap());
        }
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Tuple(elements),
        })
    }
    fn before_block(&mut self) -> PResult<Expr> {
        let saved = std::mem::replace(&mut self.no_struct, true);
        let result = self.expr(0);
        self.no_struct = saved;
        result
    }

    /// Parse inside delimiters, where a brace can start a struct literal.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        let saved = std::mem::replace(&mut self.no_struct, false);
        let saved_range = self.range_bound.take();
        let result = parse(self);
        self.range_bound = saved_range;
        self.no_struct = saved;
        result
    }
    /// At `{`: whether `word :` follows, which no block statement can start with.
    fn looks_like_struct_fields(&self) -> bool {
        matches!(
            (self.tokens.get(self.pos + 1), self.tokens.get(self.pos + 2)),
            (
                Some(Token { kind: TokenKind::Word(_), .. }),
                Some(Token { kind: TokenKind::Symbol(colon), .. })
            ) if colon == ":"
        )
    }
    fn generic_struct_literal_ahead(&self) -> bool {
        if !matches!(self.current().kind, TokenKind::Word(_)) || !self.next_at("<") {
            return false;
        }
        let mut depth = 0usize;
        for token in self.tokens.iter().skip(self.pos + 1) {
            match &token.kind {
                TokenKind::Symbol(symbol) if symbol == "<" => depth += 1,
                TokenKind::Symbol(symbol) if symbol == ">" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.tokens.iter().find(|next| next.span.start >= token.span.end)
                            .is_some_and(|next| matches!(&next.kind, TokenKind::Symbol(symbol) if symbol == "{"));
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }
    /// An expression-level `<...>` is a generic call only when it follows a
    /// path/member and the matching `>` is immediately followed by `(`.
    fn generic_call_ahead(&self, callee: &Expr) -> bool {
        if !matches!(&callee.kind, ExprKind::Path(_) | ExprKind::Field { .. })
            || !self.at("<")
            || callee.span.end != self.current().span.start
        {
            return false;
        }
        let mut depth = 0usize;
        for (offset, token) in self.tokens.iter().enumerate().skip(self.pos) {
            match &token.kind {
                TokenKind::Symbol(symbol) if symbol == "<" => depth += 1,
                TokenKind::Symbol(symbol) if symbol == ">" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.tokens.get(offset + 1).is_some_and(
                            |next| matches!(&next.kind, TokenKind::Symbol(symbol) if symbol == "("),
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }
    fn call_type_arguments(&mut self) -> PResult<Vec<TypeArgument>> {
        self.expect("<")?;
        let mut arguments = Vec::new();
        while !self.at(">") && !self.eof() {
            if !arguments.is_empty() {
                self.expect(",")?;
            }
            arguments.push(if matches!(self.current().kind, TokenKind::Number(_)) {
                TypeArgument::Integer(self.integer_literal()?)
            } else {
                let start = self.current().span.start;
                let access = self.access();
                let referent = self.ty()?;
                match access {
                    Access::Owned => TypeArgument::Type(referent),
                    Access::Borrow | Access::Share => TypeArgument::Reference {
                        span: self.span(start),
                        access,
                        referent,
                    },
                }
            });
            if !self.at(",") {
                break;
            }
        }
        self.expect(">")?;
        Ok(arguments)
    }
    fn call_arguments(&mut self) -> PResult<Vec<Expr>> {
        let arguments = self.nested(|p| {
            let mut arguments = Vec::new();
            while !p.at(")") && !p.eof() {
                arguments.push(p.expr(0)?);
                if !p.eat(",") {
                    break;
                }
            }
            Ok(arguments)
        })?;
        self.expect(")")?;
        Ok(arguments)
    }
    fn array_literal_rest(&mut self) -> PResult<ExprKind> {
        if self.eat("]") {
            return Ok(ExprKind::Array(Vec::new()));
        }
        let first = self.expr(0)?;
        if self.eat(";") {
            // A module `const` name is kept in `raw` and replaced by the
            // resolver; an unresolved name is reported there.
            // After `;` only an integer literal or a name can follow, so any
            // identifier is a constant name.
            let count = match self.current().kind.clone() {
                TokenKind::Word(name) if self.is_identifier(&name) => {
                    let span = self.bump().span;
                    IntegerLiteral { span, raw: name }
                }
                _ => self.integer_literal()?,
            };
            self.expect("]")?;
            Ok(ExprKind::RepeatArray {
                value: Box::new(first),
                count,
            })
        } else {
            let mut elements = vec![first];
            while self.eat(",") && !self.at("]") {
                elements.push(self.expr(0)?);
            }
            self.expect("]")?;
            Ok(ExprKind::Array(elements))
        }
    }
    /// `{ name: expression, ... }` after a struct literal's path.
    fn struct_fields(&mut self) -> PResult<Vec<FieldInit>> {
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            let name = self.name()?;
            if self.at(",") || self.at("}") {
                return self.fail(format!(
                    "struct literal field '{name}' needs a value: write '{name}: expression' (shorthand is not supported)"
                ));
            }
            self.expect(":")?;
            let value = self.expr(0)?;
            fields.push(FieldInit {
                span: self.span(start),
                name,
                value,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok(fields)
    }
    fn range_outside_header<T>(&mut self) -> PResult<T> {
        self.fail(
            "a range `a..b` or `a..=b` is not a value; it is only allowed as the iterable of `loop name in a..b { ... }`",
        )
    }
    fn expr(&mut self, minimum: u8) -> PResult<Expr> {
        let start = self.current().span.start;
        if self.at("..") || self.at("..=") {
            return self.range_outside_header();
        }
        let mut left = if self.at("-") || self.at("!") || self.at("+") || self.at("~") {
            let operator = match self.bump().kind {
                TokenKind::Symbol(s) => s,
                _ => unreachable!(),
            };
            let operand = Box::new(self.expr(13)?);
            Node {
                span: self.span(start),
                kind: ExprKind::Unary { operator, operand },
            }
        } else if self.at("try") {
            let (try_span, operand, handler) = self.try_parts()?;
            let Some(handler) = handler else {
                return self.try_needs_else(try_span);
            };
            Self::try_match(try_span, operand, TryArms::Handler(handler))
        } else if self.at("fn") && self.next_at("(") {
            self.bump();
            self.anonymous_function(start)?
        } else if self.eat("[") {
            let kind = self.nested(Self::array_literal_rest)?;
            Node {
                span: self.span(start),
                kind,
            }
        } else if self.at("{") && self.looks_like_struct_fields() && self.no_struct {
            return self.fail(
                "an anonymous record literal is not allowed directly in an `if` condition, `match` scrutinee, or loop iterable; wrap it in parentheses",
            );
        } else if self.at("{") && self.looks_like_struct_fields() {
            let fields = self.nested(Self::struct_fields)?;
            Node {
                span: self.span(start),
                kind: ExprKind::Struct {
                    path: Vec::new(),
                    type_arguments: Vec::new(),
                    fields,
                },
            }
        } else if self.at("{") || self.at("if") || self.at("match") {
            self.block_like(false)?
        } else if self.eat("(") {
            if self.eat(")") {
                Node {
                    span: self.span(start),
                    kind: ExprKind::Tuple(Vec::new()),
                }
            } else {
                let first_label = if self.tuple_label_ahead() {
                    let name = self.name()?;
                    self.expect(":")?;
                    Some(name)
                } else {
                    None
                };
                let first = self.nested(|p| p.expr(0))?;
                if self.eat(",") {
                    let mut values = vec![TupleElement {
                        span: first.span,
                        label: first_label,
                        value: first,
                    }];
                    while !self.at(")") && !self.eof() {
                        let label = if self.tuple_label_ahead() {
                            let name = self.name()?;
                            self.expect(":")?;
                            Some(name)
                        } else {
                            None
                        };
                        let value = self.expr(0)?;
                        values.push(TupleElement {
                            span: value.span,
                            label,
                            value,
                        });
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                    Node {
                        span: self.span(start),
                        kind: ExprKind::Tuple(values),
                    }
                } else {
                    if first_label.is_some() {
                        return self.fail("a labeled tuple value needs tuple delimiters");
                    }
                    self.expect(")")?;
                    Node {
                        span: self.span(start),
                        kind: first.kind,
                    }
                }
            }
        } else {
            let kind = match self.current().kind.clone() {
                TokenKind::Number(n) => {
                    self.bump();
                    ExprKind::Number(n)
                }
                TokenKind::StringLiteral(text) => {
                    let literal = self.current().span;
                    self.bump();
                    string_expression(literal, text)
                }
                TokenKind::RawStringLiteral(text) => {
                    self.bump();
                    ExprKind::StringLiteral(text)
                }
                TokenKind::CharLiteral(value) => {
                    self.bump();
                    ExprKind::CharLiteral(value)
                }
                TokenKind::Word(s) if s == "true" || s == "false" => {
                    self.bump();
                    ExprKind::Bool(s == "true")
                }
                TokenKind::Word(_) => {
                    let (path, type_arguments) = if self.generic_struct_literal_ahead() {
                        let ty = self.ty()?;
                        (ty.path, ty.arguments)
                    } else {
                        (self.path()?, Vec::new())
                    };
                    if self.at("{") && self.no_struct && self.looks_like_struct_fields() {
                        return self.fail(
                            "a struct literal is not allowed directly in an `if` condition, `match` scrutinee, or loop iterable; wrap it in parentheses",
                        );
                    }
                    if self.at("{") && !self.no_struct {
                        let fields = self.nested(Self::struct_fields)?;
                        ExprKind::Struct {
                            path,
                            type_arguments,
                            fields,
                        }
                    } else {
                        ExprKind::Path(path)
                    }
                }
                _ => return self.fail("expected expression"),
            };
            Node {
                span: self.span(start),
                kind,
            }
        };
        loop {
            if minimum <= 15 && self.generic_call_ahead(&left) {
                let type_arguments = self.call_type_arguments()?;
                self.expect("(")?;
                let arguments = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments,
                        arguments,
                        interface: None,
                    },
                };
                continue;
            }
            if minimum <= 12 && self.eat("as") {
                let target = self.ty_postfix()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Cast {
                        value: Box::new(left),
                        target,
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat("?") {
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Propagate(Box::new(left)),
                };
                continue;
            }
            if minimum <= 15 && self.eat("[") {
                let index = Box::new(self.nested(|p| p.expr(0))?);
                self.expect("]")?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Index {
                        base: Box::new(left),
                        index,
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat("(") {
                let arguments = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments: Vec::new(),
                        arguments,
                        interface: None,
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat("of") {
                let interface = self.ty()?;
                let ExprKind::Call {
                    interface: selected,
                    ..
                } = &mut left.kind
                else {
                    return self.fail("interface selection applies to a method call");
                };
                if selected.is_some() {
                    return self.fail("a call can select only one interface");
                }
                *selected = Some(interface);
                left.span = self.span(start);
                continue;
            }
            if minimum <= 15 && self.eat(".") {
                let name = self.member_name()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Field {
                        base: Box::new(left),
                        name,
                    },
                };
                continue;
            }
            let shift_right = self.at(">")
                && self.tokens.get(self.pos + 1).is_some_and(
                    |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == ">"),
                );
            let shift_left = self.at("<")
                && self.tokens.get(self.pos + 1).is_some_and(
                    |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "<"),
                );
            let (operator, power) = match &self.current().kind {
                TokenKind::Symbol(s) => {
                    let operator = if shift_right {
                        ">>"
                    } else if shift_left {
                        "<<"
                    } else {
                        s.as_str()
                    };
                    let power = match operator {
                        "||" => 1,
                        "&&" => 2,
                        "==" | "!=" => 3,
                        "<" | "<=" | ">" | ">=" => 4,
                        "|" => 5,
                        "^" => 6,
                        "&" => 7,
                        "<<" | ">>" => 8,
                        "+" | "-" => 9,
                        "*" | "/" | "%" => 11,
                        ".." | "..=" => {
                            if self.range_bound.is_some() {
                                break;
                            }
                            return self.range_outside_header();
                        }
                        _ => break,
                    };
                    (operator.to_owned(), power)
                }
                _ => break,
            };
            if power < minimum {
                break;
            }
            self.bump();
            if matches!(operator.as_str(), "<<" | ">>") {
                self.bump();
            }
            let right = Box::new(self.expr(power + 1)?);
            left = Node {
                span: self.span(start),
                kind: ExprKind::Binary {
                    operator,
                    left: Box::new(left),
                    right,
                },
            };
        }
        Ok(left)
    }
}

#[cfg(test)]
mod warning_channel_tests {
    use super::*;

    #[test]
    fn warning_channel_reaches_the_parse_result_without_failing() {
        let lexed = lex(SourceId(0), "fn main() {}");
        let mut parser = Parser {
            tokens: lexed.tokens,
            pos: 0,
            no_struct: false,
            range_bound: None,
            diagnostics: lexed.diagnostics,
            warnings: Vec::new(),
            pending: Vec::new(),
        };
        parser.warn(
            DiagnosticCode::new(Category::Migration, 1).unwrap(),
            0,
            "test warning".into(),
        );
        assert_eq!(parser.warnings.len(), 1);
        assert_eq!(parser.warnings[0].severity, Severity::Warning);
        assert!(parser.diagnostics.is_empty());
    }
}
