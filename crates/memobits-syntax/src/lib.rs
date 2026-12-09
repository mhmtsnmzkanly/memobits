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
mod ast;
mod interpolation;
mod lexer;
pub mod numeric;
mod parser;
mod self_type;
pub mod templates;

pub use ast::{
    Access, AnonymousFunction, AnonymousParameter, AssociatedTypeBinding, Block, Expr, ExprKind,
    Field, FieldInit, FieldPattern, GenericParameter, GenericParameterKind, IntegerLiteral,
    InterfaceMethod, InterpolationAlignment, InterpolationFormat, InterpolationPart,
    InterpolationRadix, Item, ItemKind, LexResult, MatchArm, Module, Node, Parameter, ParseResult,
    Pattern, PatternKind, Statement, StatementKind, StructPatternField, Token, TokenKind,
    TupleBinding, TupleElement, Type, TypeArgument, TypeDefinition, UseMember, Variant, WhereBound,
};
use lexer::diagnostic;
pub use lexer::lex;
use memobits_diagnostics::{Diagnostic, SourceId, Span};
pub use parser::parse;
pub(crate) use parser::parse_surface;
use parser::{PResult, Parser};
