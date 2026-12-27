use crate::ids::{FunctionId, LocalId, ValueId};
use memobits_core::CoreOperation;
use memobits_diagnostics::Span;

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UseMode {
    Read,
    Consume,
    Borrow,
    Share,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    Local(LocalId),
    Value(ValueId),
    Function(FunctionId),
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Operand {
    pub source: Source,
    pub mode: UseMode,
    /// The original source use, if one exists.
    pub span: Option<Span>,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Constant {
    String(String),
    /// Immutable static project resource.
    Bytes(std::sync::Arc<[u8]>),
    Integer(String),
    Float(String),
    Bool(bool),
    Unit,
    /// A function value: the function's slot in the function table. It has
    /// no environment.
    Function(FunctionId),
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Plus,
    Negate,
    Not,
    /// Bitwise complement of an integer (`~x`).
    Complement,
    /// Absolute value of a signed integer, trapping for the minimum value.
    Absolute,
    Core(CoreOperation),
    Float(memobits_core::float::FloatOperation),
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    /// Addition that clamps to the operand type's minimum or maximum.
    Saturating(memobits_core::Math),
    /// Produce a scalar option, including None on invalid shifts or overflow.
    Checked(memobits_core::CheckedOp),
    /// Whether a wrapping integer multiplication overflows its operand type.
    MultiplyOverflowed,
    /// Integer exponentiation by a `u32` exponent, trapping on overflow.
    Power,
    Core(CoreOperation),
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
#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InterpolationPart {
    /// Static UTF-8 text.
    Text(String),
    /// A read-only String borrow, or an integer, `Bool` or `Char` value that
    /// is formatted as decimal digits, `true`/`false` or its UTF-8 bytes.
    Value(Operand),
    /// A value padded to a minimum UTF-8 byte width with space or ASCII zero.
    FormattedValue(Operand, InterpolationFormat),
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InterpolationAlignment {
    Left,
    Center,
    Right,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterpolationFormat {
    pub width: u16,
    pub fill: u8,
    pub alignment: InterpolationAlignment,
    pub radix: InterpolationRadix,
    pub prefix: bool,
    pub precision: Option<u16>,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InterpolationRadix {
    Decimal,
    Binary,
    Octal,
    HexLower,
    HexUpper,
}

/// Initialisation of a freshly created array. Elements are never observably
/// uninitialised.
#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ArrayInit {
    /// One consumed operand per element, in element order.
    Elements(Vec<Operand>),
    /// All elements zero. Reserved for repeat lowering.
    Zeroed,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StringSearchMode {
    Prefix,
    Suffix,
    Find,
    SplitNext,
}
