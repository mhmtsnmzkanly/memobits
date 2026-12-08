use crate::ids::{FunctionId, LocalId, ValueId};
use memobits_diagnostics::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseMode {
    Read,
    Consume,
    Borrow,
    Share,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Local(LocalId),
    Value(ValueId),
    Function(FunctionId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operand {
    pub source: Source,
    pub mode: UseMode,
    /// The original source use, if one exists.
    pub span: Option<Span>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Constant {
    String(String),
    Integer(String),
    Float(String),
    Bool(bool),
    Unit,
    /// A function value: the function's slot in the function table. It has
    /// no environment.
    Function(FunctionId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Plus,
    Negate,
    Not,
    /// Bitwise complement of an integer (`~x`).
    Complement,
    /// Absolute value of a signed integer, trapping for the minimum value.
    Absolute,
    CountOnes,
    CountZeros,
    LeadingZeros,
    TrailingZeros,
    LeadingOnes,
    TrailingOnes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    WrappingAdd,
    WrappingMultiply,
    /// Modular subtraction at the operand width.
    WrappingSubtract,
    /// Left shift with the count masked to the operand width.
    WrappingShiftLeft,
    /// Right shift with the count masked to the operand width.
    WrappingShiftRight,
    /// Addition that clamps to the operand type's minimum or maximum.
    SaturatingAdd,
    SaturatingSubtract,
    SaturatingMultiply,
    /// Checked operations produce the scalar option `T?` (`None` on overflow,
    /// division by zero, or a shift count at or above the width).
    CheckedAdd,
    CheckedSubtract,
    CheckedMultiply,
    CheckedDivide,
    CheckedRemainder,
    CheckedShiftLeft,
    CheckedShiftRight,
    /// Whether a wrapping integer multiplication overflows its operand type.
    MultiplyOverflowed,
    /// Integer exponentiation by a `u32` exponent, trapping on overflow.
    Power,
    /// Rotate an integer left or right by a `u32` count modulo its width.
    RotateLeft,
    RotateRight,
    BitwiseAnd,
    BitwiseXor,
    BitwiseOr,
    ShiftLeft,
    ShiftRight,
    Divide,
    Remainder,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
    And,
    Or,
}

/// One piece of an `InitInterpolatedString`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterpolationPart {
    /// Static UTF-8 text.
    Text(String),
    /// A read-only String borrow, or an integer, `Bool` or `Char` value that
    /// is formatted as decimal digits, `true`/`false` or its UTF-8 bytes.
    Value(Operand),
    /// A value padded to a minimum UTF-8 byte width with space or ASCII zero.
    FormattedValue(Operand, InterpolationFormat),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterpolationAlignment {
    Left,
    Center,
    Right,
}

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

/// Initialisation of a freshly created array. Elements are never observably
/// uninitialised.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArrayInit {
    /// One consumed operand per element, in element order.
    Elements(Vec<Operand>),
    /// All elements zero. Reserved for repeat lowering.
    Zeroed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringSearchMode {
    Prefix,
    Suffix,
    Find,
    SplitNext,
}
