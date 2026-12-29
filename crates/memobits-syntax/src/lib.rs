//! Source-spanned syntax for the initial Memobits language subset.
//! Parsing does not perform name, type, ownership, or control-flow checks.
pub mod format;
mod items;
mod literals;
pub use literals::NumberLiteral;
/// Associated functions of built-in types, called `Type::name(...)`. A built-in
/// type has no declaration to extend, so the compiler provides these itself;
/// resolution accepts the path and the type checker types the call.
pub use memobits_core::intrinsics::BUILTIN_ASSOCIATED_FUNCTIONS;

mod associated;
mod ast;
mod core_library;
pub use core_library::{core_body, core_module};
/// Internal callee path prefix preserving type-directed Self() lookup.
pub const SELF_CONSTRUCTOR: &str = "\0self-constructor";
/// Only generated task polling can invoke this private replacement operation.
pub const TASK_REPLACE: &str = "\0__taskReplace";
/// An unspellable binding for a contextual List construction block.
pub const LIST_BUILDER: &str = "\0list-builder";
/// Unspellable field name for a final record update operand. Keeping it in
/// source order lets ordinary expression walks visit it exactly once.
pub const RECORD_BASE: &str = "\0record-base";
/// Private accessor used only when the implementation is selected by a generic bound.
pub fn interface_constant_accessor(start: usize, member: &str) -> String {
    format!("\0interface-constant-{start}-{member}")
}
/// A reference to an interface constant awaiting generic specialization.
pub const BOUND_CONSTANT: &str = "\0bound-constant";
/// Unspellable path prefix for a record constructed in a constant's defining module.
pub const CONST_RECORD: &str = "\0const-record";
mod interpolation;
mod lexer;
pub mod numeric;
mod parser;
mod rebase;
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
pub(crate) use parser::parse_surface;
#[cfg(feature = "editor-timings")]
pub use parser::take_parse_timings;
pub use parser::{parse, parse_with_tokens, ParsedSource, MAX_NESTING};
use parser::{PResult, Parser};
