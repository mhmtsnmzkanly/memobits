//! Structural control-flow checks over a parsed syntax module.
//!
//! This pass validates loop control placement only. It does not check return
//! completeness, types, ownership, or whether paths resolve.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_syntax::{Block, Expr, ExprKind, ItemKind, Module, StatementKind};

/// Find `break` and `continue` statements outside a loop in function bodies.
///
/// TE020 marks an invalid `break`; TE021 marks an invalid `continue`.
/// Diagnostics follow source traversal order and carry the statement's span.
/// The caller should parse the source first and handle syntax diagnostics.
pub fn check_control_flow(module: &Module) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for item in &module.items {
        if let ItemKind::Function {
            body,
            default_result,
            ..
        } = &item.kind
        {
            if let Some(default) = default_result {
                check_expr(default, 0, &mut diagnostics);
            }
            check_block(body, 0, &mut diagnostics);
        }
    }
    diagnostics
}

fn invalid_control(number: u16, keyword: &str, span: Span) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(
        DiagnosticCode::new(Category::Type, number).expect("static TE code"),
        Severity::Error,
        format!("'{keyword}' is only allowed inside a loop"),
    );
    diagnostic.span = Some(span);
    diagnostic
}

fn check_block(block: &Block, loop_depth: usize, diagnostics: &mut Vec<Diagnostic>) {
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::Binding { value, .. }
            | StatementKind::Destructure { value, .. }
            | StatementKind::TupleDestructure { value, .. } => {
                check_expr(value, loop_depth, diagnostics)
            }
            StatementKind::Assign { target, value, .. } => {
                check_expr(target, loop_depth, diagnostics);
                check_expr(value, loop_depth, diagnostics);
            }
            StatementKind::Expression(expr) => check_expr(expr, loop_depth, diagnostics),
            StatementKind::Return(Some(expr)) => check_expr(expr, loop_depth, diagnostics),
            StatementKind::Return(None) => {}
            StatementKind::MultipleAssign(body) => check_block(body, loop_depth, diagnostics),
            StatementKind::Loop(body) => check_block(body, loop_depth + 1, diagnostics),
            StatementKind::LoopIf { condition, body } => {
                check_expr(condition, loop_depth, diagnostics);
                check_block(body, loop_depth + 1, diagnostics);
            }
            StatementKind::ForEach {
                items, step, body, ..
            } => {
                check_expr(items, loop_depth, diagnostics);
                if let Some(step) = step {
                    check_expr(step, loop_depth, diagnostics);
                }
                check_block(body, loop_depth + 1, diagnostics);
            }
            StatementKind::RangeLoop {
                start,
                end,
                step,
                body,
                ..
            } => {
                check_expr(start, loop_depth, diagnostics);
                check_expr(end, loop_depth, diagnostics);
                if let Some(step) = step {
                    check_expr(step, loop_depth, diagnostics);
                }
                check_block(body, loop_depth + 1, diagnostics);
            }
            StatementKind::Break(depth) if *depth >= loop_depth => {
                diagnostics.push(invalid_control(20, "break", statement.span));
            }
            StatementKind::Continue(depth) if *depth >= loop_depth => {
                diagnostics.push(invalid_control(21, "continue", statement.span));
            }
            StatementKind::Break(_) | StatementKind::Continue(_) => {}
        }
    }
    if let Some(tail) = &block.tail {
        check_expr(tail, loop_depth, diagnostics);
    }
}

fn check_expr(expr: &Expr, loop_depth: usize, diagnostics: &mut Vec<Diagnostic>) {
    match &expr.kind {
        ExprKind::Number(_)
        | ExprKind::TypedNumber { .. }
        | ExprKind::EmbeddedBytes(_)
        | ExprKind::StringLiteral(_)
        | ExprKind::CharLiteral(_)
        | ExprKind::Bool(_)
        | ExprKind::Path(_) => {}
        ExprKind::Interpolation(parts) => {
            for value in parts.iter().filter_map(|part| part.value()) {
                check_expr(value, loop_depth, diagnostics);
            }
        }
        ExprKind::Array(elements) => {
            for element in elements {
                check_expr(element, loop_depth, diagnostics);
            }
        }
        ExprKind::Tuple(elements) => {
            for element in elements {
                check_expr(&element.value, loop_depth, diagnostics);
            }
        }
        ExprKind::RepeatArray { value, .. } | ExprKind::ConstArray(value) => {
            check_expr(value, loop_depth, diagnostics)
        }
        ExprKind::Index { base, index } => {
            check_expr(base, loop_depth, diagnostics);
            check_expr(index, loop_depth, diagnostics);
        }
        ExprKind::Unary { operand, .. } => check_expr(operand, loop_depth, diagnostics),
        ExprKind::Cast { value, .. } | ExprKind::Propagate(value) => {
            check_expr(value, loop_depth, diagnostics)
        }
        ExprKind::Binary { left, right, .. } => {
            check_expr(left, loop_depth, diagnostics);
            check_expr(right, loop_depth, diagnostics);
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            check_expr(callee, loop_depth, diagnostics);
            for argument in arguments {
                check_expr(argument, loop_depth, diagnostics);
            }
        }
        ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => {
            check_expr(base, loop_depth, diagnostics)
        }
        ExprKind::Struct { fields, .. } => {
            for field in fields {
                check_expr(&field.value, loop_depth, diagnostics);
            }
        }
        ExprKind::Block(block) => check_block(block, loop_depth, diagnostics),
        // `break` and `continue` never cross a function boundary.
        ExprKind::Function(function) => {
            if let Some(default) = &function.default_result {
                check_expr(default, 0, diagnostics);
            }
            check_block(&function.body, 0, diagnostics);
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            check_expr(condition, loop_depth, diagnostics);
            check_block(then_branch, loop_depth, diagnostics);
            if let Some(else_branch) = else_branch {
                check_expr(else_branch, loop_depth, diagnostics);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_expr(scrutinee, loop_depth, diagnostics);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    check_expr(guard, loop_depth, diagnostics);
                }
                check_expr(&arm.body, loop_depth, diagnostics);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    #[test]
    fn empty_module_has_no_diagnostics() {
        assert!(check_control_flow(&Module { items: vec![] }).is_empty());
    }

    #[test]
    fn skips_non_function_items() {
        let parsed = memobits_syntax::parse(SourceId(0), "type Number = i32; use self::math::add;");
        assert!(parsed.diagnostics.is_empty());
        assert!(check_control_flow(&parsed.module).is_empty());
    }
}

mod constants;
mod types;
pub use types::{
    check_resolved_types, check_typed_module, check_types, ExprId, ExpressionFact, FieldFact,
    FunctionFacts, LocalFact, MatchArmFact, MatchFact, MatchPattern, PathTarget, PathUse, TypeFact,
    TypedModule, VariantFact, VariantUse,
};

mod lower;
pub use lower::{
    check_body_edits, independent_registrations, lower_module, lower_resolved,
    lower_resolved_for_check, relower_body_edits, relower_independent_bodies,
    relower_independent_edits, relower_local_changes, relower_shifted_local,
    relower_trusted_bodies, relower_trusted_owned_bodies, shifted_local_eligible, BodyCache,
    BodyEdit, TypeOrigins,
};
