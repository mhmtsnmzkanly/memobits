//! Static checks for integer operations whose operands are numeric literals.
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_ir::{Primitive, Type};
use memobits_syntax::numeric::{self, Arith, IntKind};
use memobits_syntax::{Block, Expr, ExprKind, ItemKind, Module, StatementKind};
use std::collections::HashMap;

use crate::types::FunctionFacts;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Value {
    Integer(i128),
    Float(f64),
    Overflow,
    DivisionByZero,
    ShiftCountOutOfRange(IntKind),
    Unknown,
}

fn integer_type(ty: &Type) -> Option<(i128, i128)> {
    let kind = int_kind(ty)?;
    Some((kind.min(), kind.max()))
}

pub(crate) fn int_kind(ty: &Type) -> Option<IntKind> {
    let Type::Primitive(primitive) = ty else {
        return None;
    };
    primitive.integer_kind()
}

struct StaticFact {
    ty: Option<Type>,
    method: Option<memobits_core::Method>,
}

#[cfg(test)]
thread_local! {
    static EVALUATION_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn evaluate(expr: &Expr, types: &HashMap<usize, StaticFact>) -> Value {
    evaluate_cached(expr, types, &mut HashMap::new())
}

fn evaluate_cached(
    expr: &Expr,
    types: &HashMap<usize, StaticFact>,
    cache: &mut HashMap<usize, Value>,
) -> Value {
    let address = expr as *const Expr as usize;
    if let Some(value) = cache.get(&address) {
        return *value;
    }
    #[cfg(test)]
    EVALUATION_COUNT.with(|count| count.set(count.get() + 1));
    let value = evaluate_uncached(expr, types, cache);
    cache.insert(address, value);
    value
}

fn evaluate_uncached(
    expr: &Expr,
    types: &HashMap<usize, StaticFact>,
    cache: &mut HashMap<usize, Value>,
) -> Value {
    let ty = types
        .get(&(expr as *const Expr as usize))
        .and_then(|fact| fact.ty.as_ref());
    let is_f32 = matches!(ty, Some(Type::Primitive(Primitive::F32)));
    if matches!(ty, Some(Type::Primitive(Primitive::F32 | Primitive::F64))) {
        let raw = match &expr.kind {
            ExprKind::Number(raw) => Some(raw.as_str()),
            ExprKind::TypedNumber { raw, .. } => Some(raw.as_str()),
            _ => None,
        };
        if let Some(raw) = raw {
            // Integer-looking float literals also round at their declared width.
            let raw = raw.replace('_', "");
            return if is_f32 {
                raw.parse::<f32>().map(f64::from)
            } else {
                raw.parse::<f64>()
            }
            .map(Value::Float)
            .unwrap_or(Value::Unknown);
        }
    }
    let value = evaluate_inner(expr, types, cache);
    if let Value::Float(number) = value {
        if is_f32 {
            return Value::Float((number as f32) as f64);
        }
    }
    value
}

// Compute at the operand width before widening for storage. Float division
// follows IEEE 754 even for a zero divisor, until an explicit integer cast.
fn float_binary<T>(operator: &str, left: T, right: T) -> Value
where
    T: std::ops::Add<Output = T>
        + std::ops::Sub<Output = T>
        + std::ops::Mul<Output = T>
        + std::ops::Div<Output = T>
        + Into<f64>,
{
    let result = match operator {
        "+" => left + right,
        "-" => left - right,
        "*" => left * right,
        "/" => left / right,
        _ => return Value::Unknown,
    };
    Value::Float(result.into())
}

fn evaluate_inner(
    expr: &Expr,
    types: &HashMap<usize, StaticFact>,
    cache: &mut HashMap<usize, Value>,
) -> Value {
    match &expr.kind {
        ExprKind::Number(raw) if !raw.is_float() => raw
            .replace('_', "")
            .parse::<i128>()
            .map(Value::Integer)
            .unwrap_or(Value::Unknown),
        ExprKind::TypedNumber { raw, .. } if !raw.contains(['.', 'e', 'E', 'N', 'i']) => raw
            .parse::<i128>()
            .map(Value::Integer)
            .unwrap_or(Value::Unknown),
        ExprKind::TypedNumber { raw, .. } => raw
            .parse::<f64>()
            .map(Value::Float)
            .unwrap_or(Value::Unknown),
        ExprKind::CharLiteral(_) => Value::Unknown,
        ExprKind::Number(raw) => raw
            .replace('_', "")
            .parse::<f64>()
            .map(Value::Float)
            .unwrap_or(Value::Unknown),
        ExprKind::Unary { operator, operand } if operator == "+" || operator == "-" => {
            let Some(ty) = types
                .get(&(expr as *const Expr as usize))
                .and_then(|fact| fact.ty.as_ref())
            else {
                return Value::Unknown;
            };
            let evaluated = evaluate_cached(operand, types, cache);
            if matches!(ty, Type::Primitive(Primitive::F32 | Primitive::F64)) {
                return match evaluated {
                    Value::Float(value) => {
                        Value::Float(if operator == "-" { -value } else { value })
                    }
                    Value::Integer(value) => Value::Float(if operator == "-" {
                        -(value as f64)
                    } else {
                        value as f64
                    }),
                    _ => Value::Unknown,
                };
            }
            let Some((min, max)) = integer_type(ty) else {
                return Value::Unknown;
            };
            let Value::Integer(value) = evaluated else {
                return Value::Unknown;
            };
            let value = if operator == "-" {
                let Some(value) = value.checked_neg() else {
                    return Value::Overflow;
                };
                value
            } else {
                value
            };
            if !(min..=max).contains(&value) {
                Value::Overflow
            } else {
                Value::Integer(value)
            }
        }
        ExprKind::Unary { operator, operand } if operator == "~" => {
            let Some(kind) = types
                .get(&(expr as *const Expr as usize))
                .and_then(|fact| fact.ty.as_ref())
                .and_then(int_kind)
            else {
                return Value::Unknown;
            };
            match evaluate_cached(operand, types, cache) {
                Value::Integer(value) if kind.contains(value) => {
                    Value::Integer(numeric::complement(kind, value))
                }
                _ => Value::Unknown,
            }
        }
        ExprKind::Cast {
            value: source_expr,
            target,
        } => {
            let integer_cast = |value: i128, name: &str| -> Option<i128> {
                let (bits, signed) = match name {
                    "i8" => (8, true),
                    "i16" => (16, true),
                    "i32" => (32, true),
                    "i64" => (64, true),
                    "u8" => (8, false),
                    "u16" => (16, false),
                    "u32" => (32, false),
                    "u64" => (64, false),
                    _ => return None,
                };
                let mask = if bits == 64 {
                    u64::MAX as u128
                } else {
                    (1u128 << bits) - 1
                };
                let wrapped = (value as u128) & mask;
                if signed && wrapped & (1u128 << (bits - 1)) != 0 {
                    Some((wrapped as i128) - (1i128 << bits))
                } else {
                    Some(wrapped as i128)
                }
            };
            let Some(target_name) = target.path.last().map(String::as_str) else {
                return Value::Unknown;
            };
            if target_name == "u32" {
                if let ExprKind::CharLiteral(ch) = &source_expr.kind {
                    return Value::Integer(i128::from(*ch as u32));
                }
            }
            match evaluate_cached(source_expr, types, cache) {
                Value::Integer(value) => {
                    if matches!(target_name, "f32" | "f64") {
                        // Convert directly to f32 to avoid double rounding through f64.
                        if target_name == "f32" {
                            let number = match types
                                .get(&(source_expr.as_ref() as *const Expr as usize))
                                .and_then(|fact| fact.ty.as_ref())
                            {
                                Some(Type::Primitive(Primitive::I8)) => (value as i8) as f32,
                                Some(Type::Primitive(Primitive::I16)) => (value as i16) as f32,
                                Some(Type::Primitive(Primitive::I32)) => (value as i32) as f32,
                                Some(Type::Primitive(Primitive::I64)) => (value as i64) as f32,
                                Some(Type::Primitive(Primitive::U8)) => (value as u8) as f32,
                                Some(Type::Primitive(Primitive::U16)) => (value as u16) as f32,
                                Some(Type::Primitive(Primitive::U32)) => (value as u32) as f32,
                                Some(Type::Primitive(Primitive::U64)) => (value as u64) as f32,
                                _ => value as f32,
                            };
                            return Value::Float(number as f64);
                        }
                        let number = match types
                            .get(&(source_expr.as_ref() as *const Expr as usize))
                            .and_then(|fact| fact.ty.as_ref())
                        {
                            Some(Type::Primitive(Primitive::I8)) => (value as i8) as f64,
                            Some(Type::Primitive(Primitive::I16)) => (value as i16) as f64,
                            Some(Type::Primitive(Primitive::I32)) => (value as i32) as f64,
                            Some(Type::Primitive(Primitive::I64)) => (value as i64) as f64,
                            Some(Type::Primitive(Primitive::U8)) => (value as u8) as f64,
                            Some(Type::Primitive(Primitive::U16)) => (value as u16) as f64,
                            Some(Type::Primitive(Primitive::U32)) => (value as u32) as f64,
                            Some(Type::Primitive(Primitive::U64)) => (value as u64) as f64,
                            _ => value as f64,
                        };
                        Value::Float(number)
                    } else {
                        integer_cast(value, target_name)
                            .map(Value::Integer)
                            .unwrap_or(Value::Unknown)
                    }
                }
                Value::Float(value) => match target_name {
                    "f32" => Value::Float((value as f32) as f64),
                    "f64" => Value::Float(value),
                    "i8" => Value::Integer(value as i8 as i128),
                    "i16" => Value::Integer(value as i16 as i128),
                    "i32" => Value::Integer(value as i32 as i128),
                    "i64" => Value::Integer(value as i64 as i128),
                    "u8" => Value::Integer(value as u8 as i128),
                    "u16" => Value::Integer(value as u16 as i128),
                    "u32" => Value::Integer(value as u32 as i128),
                    "u64" => Value::Integer(value as u64 as i128),
                    _ => Value::Unknown,
                },
                _ => Value::Unknown,
            }
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            let ExprKind::Field { base, .. } = &callee.kind else {
                return Value::Unknown;
            };
            if let Some(op) = types
                .get(&(expr as *const Expr as usize))
                .and_then(|fact| fact.method)
            {
                if arguments.len() != op.signature().arity() {
                    return Value::Unknown;
                }
                let Some(receiver) = types
                    .get(&(base.as_ref() as *const Expr as usize))
                    .and_then(|fact| fact.ty.as_ref())
                    .and_then(int_kind)
                else {
                    return Value::Unknown;
                };
                let Value::Integer(value) = evaluate_cached(base, types, cache) else {
                    return Value::Unknown;
                };
                let arg = if let Some(arg) = arguments.first() {
                    let Value::Integer(n) = evaluate_cached(arg, types, cache) else {
                        return Value::Unknown;
                    };
                    Some(n)
                } else {
                    None
                };
                return match op.fold(receiver, value, arg) {
                    memobits_core::Fold::Integer(n) => Value::Integer(n),
                    memobits_core::Fold::Overflow => Value::Overflow,
                    memobits_core::Fold::Unknown => Value::Unknown,
                };
            }
            Value::Unknown
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } if matches!(
            operator.as_str(),
            "+" | "-" | "*" | "/" | "%" | "&" | "^" | "|" | "<<" | ">>"
        ) =>
        {
            let type_of = |node: &Expr| {
                types
                    .get(&(node as *const Expr as usize))
                    .and_then(|fact| fact.ty.as_ref())
            };
            let Some(ty) = type_of(expr) else {
                return Value::Unknown;
            };
            if matches!(ty, Type::Primitive(Primitive::F32 | Primitive::F64)) {
                // An overloaded operator can return a primitive float.
                if type_of(left) != Some(ty) || type_of(right) != Some(ty) {
                    return Value::Unknown;
                }
                let (Value::Float(a), Value::Float(b)) = (
                    evaluate_cached(left, types, cache),
                    evaluate_cached(right, types, cache),
                ) else {
                    return Value::Unknown;
                };
                return if matches!(ty, Type::Primitive(Primitive::F32)) {
                    float_binary(operator, a as f32, b as f32)
                } else {
                    float_binary(operator, a, b)
                };
            }
            let Some(kind) = int_kind(ty) else {
                return Value::Unknown;
            };
            // A nominal receiver may define division by zero or large shifts
            // even when its Output is an integer.
            if type_of(left).is_some_and(|lhs| lhs != ty) {
                return Value::Unknown;
            }
            let right_value = evaluate_cached(right, types, cache);
            // A zero divisor is invalid even when the numerator is dynamic.
            if matches!(operator.as_str(), "/" | "%") && right_value == Value::Integer(0) {
                return Value::DivisionByZero;
            }
            let shifting = matches!(operator.as_str(), "<<" | ">>");
            if shifting {
                if let Value::Integer(count) = right_value {
                    if !(0..i128::from(kind.bits)).contains(&count) {
                        return Value::ShiftCountOutOfRange(kind);
                    }
                }
            }
            let (Value::Integer(left), Value::Integer(right)) =
                (evaluate_cached(left, types, cache), right_value)
            else {
                return Value::Unknown;
            };
            let result = match operator.as_str() {
                "+" => numeric::checked(kind, Arith::Add, left, right),
                "-" => numeric::checked(kind, Arith::Sub, left, right),
                "*" => numeric::checked(kind, Arith::Mul, left, right),
                "/" if right == 0 => return Value::DivisionByZero,
                "%" if right == 0 => return Value::DivisionByZero,
                "/" => numeric::checked(kind, Arith::Div, left, right),
                "%" => numeric::checked(kind, Arith::Rem, left, right),
                "<<" | ">>" => numeric::shift(kind, operator == "<<", left, right as u128),
                op => Some(numeric::bitwise(
                    op.chars().next().expect("operator"),
                    left,
                    right,
                )),
            };
            match result {
                Some(result) if kind.contains(result) => Value::Integer(result),
                _ => Value::Overflow,
            }
        }
        _ => Value::Unknown,
    }
}

/// Return the checked compile-time integer value of an expression when it is
/// known to fit `u32`. This shares the same typed constant evaluator as the
/// static integer diagnostics used during module checking.
pub(crate) fn known_u32_expression(expr: &Expr, facts: &FunctionFacts) -> Option<u32> {
    let types = facts
        .expressions
        .iter()
        .map(|fact| {
            (
                fact.node_addr,
                StaticFact {
                    ty: fact.ty.clone(),
                    method: fact.core_method,
                },
            )
        })
        .collect();
    match evaluate(expr, &types) {
        Value::Integer(value) => u32::try_from(value).ok(),
        _ => None,
    }
}

fn check_expr(
    expr: &Expr,
    types: &HashMap<usize, StaticFact>,
    cache: &mut HashMap<usize, Value>,
    diagnostics: &mut Vec<Diagnostic>,
) {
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
                check_expr(value, types, cache, diagnostics);
            }
        }
        ExprKind::Array(elements) => {
            for element in elements {
                check_expr(element, types, cache, diagnostics);
            }
        }
        ExprKind::Tuple(elements) => {
            for element in elements {
                check_expr(&element.value, types, cache, diagnostics);
            }
        }
        ExprKind::RepeatArray { value, .. } | ExprKind::ConstArray(value) => {
            check_expr(value, types, cache, diagnostics)
        }
        ExprKind::Index { base, index } => {
            check_expr(base, types, cache, diagnostics);
            check_expr(index, types, cache, diagnostics);
        }
        ExprKind::Unary { operand, .. } => check_expr(operand, types, cache, diagnostics),
        ExprKind::Cast { value, .. } | ExprKind::Propagate(value) => {
            check_expr(value, types, cache, diagnostics)
        }
        ExprKind::Binary { left, right, .. } => {
            check_expr(left, types, cache, diagnostics);
            check_expr(right, types, cache, diagnostics);
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            check_expr(callee, types, cache, diagnostics);
            for argument in arguments {
                check_expr(argument, types, cache, diagnostics);
            }
        }
        ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => {
            check_expr(base, types, cache, diagnostics)
        }
        ExprKind::Struct { fields, .. } => {
            for field in fields {
                check_expr(&field.value, types, cache, diagnostics);
            }
        }
        ExprKind::Block(block) => check_block(block, types, cache, diagnostics),
        ExprKind::Function(function) => {
            if let Some(default) = &function.default_result {
                check_expr(default, types, cache, diagnostics);
            }
            check_block(&function.body, types, cache, diagnostics);
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            check_expr(condition, types, cache, diagnostics);
            check_block(then_branch, types, cache, diagnostics);
            if let Some(other) = else_branch {
                check_expr(other, types, cache, diagnostics);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            check_expr(scrutinee, types, cache, diagnostics);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    check_expr(guard, types, cache, diagnostics);
                }
                check_expr(&arm.body, types, cache, diagnostics);
            }
        }
    }
    match evaluate_cached(expr, types, cache) {
        Value::Overflow => diagnostics.push(diagnostic(
            1,
            expr.span,
            "integer overflow in statically known expression",
        )),
        Value::DivisionByZero => diagnostics.push(diagnostic(
            2,
            expr.span,
            "division or remainder by zero in statically known expression",
        )),
        Value::ShiftCountOutOfRange(kind) => {
            diagnostics.push(diagnostic(3, expr.span, &shift_message(kind)))
        }
        Value::Integer(_) | Value::Float(_) | Value::Unknown => {}
    }
}

fn check_block(
    block: &Block,
    types: &HashMap<usize, StaticFact>,
    cache: &mut HashMap<usize, Value>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::Binding { value, .. }
            | StatementKind::Destructure { value, .. }
            | StatementKind::TupleDestructure { value, .. }
            | StatementKind::Expression(value) => check_expr(value, types, cache, diagnostics),
            StatementKind::Assign {
                target,
                value,
                operator,
            } => {
                check_expr(target, types, cache, diagnostics);
                check_expr(value, types, cache, diagnostics);
                if matches!(operator.as_str(), "<<=" | ">>=") {
                    let kind = types
                        .get(&(target as *const Expr as usize))
                        .and_then(|fact| fact.ty.as_ref())
                        .and_then(|ty| match ty {
                            Type::Reference { inner, .. } => int_kind(inner),
                            _ => int_kind(ty),
                        });
                    if let (Some(kind), Value::Integer(count)) =
                        (kind, evaluate_cached(value, types, cache))
                    {
                        if !(0..i128::from(kind.bits)).contains(&count) {
                            diagnostics.push(shift_assignment_count_error(value.span, kind));
                        }
                    }
                }
            }
            StatementKind::Return(Some(value)) => check_expr(value, types, cache, diagnostics),
            StatementKind::Return(None) | StatementKind::Break(_) | StatementKind::Continue(_) => {}
            StatementKind::MultipleAssign(body) | StatementKind::Loop(body) => {
                check_block(body, types, cache, diagnostics)
            }
            StatementKind::LoopIf { condition, body } => {
                check_expr(condition, types, cache, diagnostics);
                check_block(body, types, cache, diagnostics);
            }
            StatementKind::ForEach {
                items, step, body, ..
            } => {
                check_expr(items, types, cache, diagnostics);
                if let Some(step) = step {
                    check_expr(step, types, cache, diagnostics);
                }
                check_block(body, types, cache, diagnostics);
            }
            StatementKind::RangeLoop {
                start,
                end,
                step,
                body,
                ..
            } => {
                check_expr(start, types, cache, diagnostics);
                check_expr(end, types, cache, diagnostics);
                if let Some(step) = step {
                    check_expr(step, types, cache, diagnostics);
                }
                check_block(body, types, cache, diagnostics);
            }
        }
    }
    if let Some(tail) = &block.tail {
        check_expr(tail, types, cache, diagnostics);
    }
}

fn diagnostic(number: u16, span: memobits_diagnostics::Span, message: &str) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(
        DiagnosticCode::new(Category::StaticOperation, number).expect("static LE code"),
        Severity::Error,
        message,
    );
    diagnostic.span = Some(span);
    diagnostic
}

fn shift_message(kind: IntKind) -> String {
    format!(
        "{} shift count must be less than {}",
        kind.name(),
        kind.bits
    )
}

pub(crate) fn shift_assignment_count_error(
    span: memobits_diagnostics::Span,
    kind: IntKind,
) -> Diagnostic {
    diagnostic(3, span, &shift_message(kind))
}

pub(crate) fn shift_assignment_count_out_of_range(expr: &Expr, bits: u32) -> bool {
    fn integer(expr: &Expr) -> Option<i128> {
        match &expr.kind {
            ExprKind::Number(raw)
                if !raw.is_float()
                    && raw
                        .bytes()
                        .all(|byte| byte.is_ascii_digit() || byte == b'_') =>
            {
                raw.replace('_', "").parse().ok()
            }
            ExprKind::TypedNumber { raw, ty } if !ty.path.iter().any(|p| p.starts_with('f')) => {
                raw.parse().ok()
            }
            ExprKind::Unary { operator, operand } if operator == "+" || operator == "-" => {
                let value = integer(operand)?;
                if operator == "-" {
                    value.checked_neg()
                } else {
                    Some(value)
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let left = integer(left)?;
                let right = integer(right)?;
                match operator.as_str() {
                    "+" => left.checked_add(right),
                    "-" => left.checked_sub(right),
                    "*" => left.checked_mul(right),
                    "/" => left.checked_div(right),
                    "%" => left.checked_rem(right),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    integer(expr).is_some_and(|count| count >= i128::from(bits))
}

/// Check one syntax module against facts already captured by its type pass.
pub(crate) fn check_module<'a>(
    module: &Module,
    facts: impl IntoIterator<Item = &'a FunctionFacts>,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut children = HashMap::<_, Vec<&FunctionFacts>>::new();
    let mut declarations = HashMap::<_, Vec<&FunctionFacts>>::new();
    for function in facts {
        declarations
            .entry((function.span, function.source_name.as_str()))
            .or_default()
            .push(function);
        if let Some(anonymous) = &function.anonymous {
            children.entry(anonymous.parent).or_default().push(function);
        }
    }
    for item in &module.items {
        let mut check_function = |span, name: &str, default: Option<&Expr>, body: &Block| {
            for facts in declarations
                .get(&(span, name))
                .into_iter()
                .flatten()
                .copied()
            {
                let mut types = HashMap::new();
                let mut pending = vec![facts];
                while let Some(function) = pending.pop() {
                    for fact in &function.expressions {
                        types.insert(
                            fact.node_addr,
                            StaticFact {
                                ty: fact.ty.clone(),
                                method: fact.core_method,
                            },
                        );
                    }
                    if let Some(nested) = children.get(&function.id) {
                        pending.extend(nested.iter().copied());
                    }
                }
                let mut cache = HashMap::new();
                if let Some(default) = default {
                    check_expr(default, &types, &mut cache, &mut diagnostics);
                }
                check_block(body, &types, &mut cache, &mut diagnostics);
            }
        };
        match &item.kind {
            ItemKind::Function {
                name,
                body,
                default_result,
                ..
            } => {
                check_function(item.span, name, default_result.as_ref(), body);
            }
            ItemKind::Extension { methods, .. } | ItemKind::InherentExtension { methods, .. } => {
                for method in methods {
                    if let Some(body) = &method.body {
                        check_function(
                            method.span,
                            &method.name,
                            method.default_result.as_ref(),
                            body,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    diagnostics
}

#[cfg(test)]
mod tests {
    use super::{evaluate, Value};
    use memobits_diagnostics::{SourceId, Span};
    use memobits_ir::{Primitive, Type as IrType};
    use memobits_syntax::{Expr, ExprKind, Type as SyntaxType};
    use std::collections::HashMap;

    fn span() -> Span {
        Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        }
    }

    fn widened_sum(right: &str) -> (Box<Expr>, HashMap<usize, super::StaticFact>) {
        let cast = Expr {
            span: span(),
            kind: ExprKind::Cast {
                value: Box::new(Expr {
                    span: span(),
                    kind: ExprKind::Number("255".into()),
                }),
                target: SyntaxType {
                    span: span(),
                    path: vec!["u32".into()],
                    arguments: vec![],
                },
            },
        };
        let sum = Box::new(Expr {
            span: span(),
            kind: ExprKind::Binary {
                operator: "+".into(),
                left: Box::new(cast),
                right: Box::new(Expr {
                    span: span(),
                    kind: ExprKind::Number(right.into()),
                }),
            },
        });
        let types = HashMap::from([(
            &*sum as *const Expr as usize,
            super::StaticFact {
                ty: Some(IrType::Primitive(Primitive::U32)),
                method: None,
            },
        )]);
        (sum, types)
    }

    #[test]
    fn widened_casts_preserve_constants_and_detect_u32_overflow() {
        let (valid, types) = widened_sum("1");
        assert_eq!(evaluate(&valid, &types), Value::Integer(256));

        let (overflow, types) = widened_sum("4294967295");
        assert_eq!(evaluate(&overflow, &types), Value::Overflow);
    }

    #[test]
    fn integer_to_f32_rounds_once() {
        let source = Box::new(Expr {
            span: span(),
            kind: ExprKind::Number("9223372586610589697".into()),
        });
        let types = HashMap::from([(
            &*source as *const Expr as usize,
            super::StaticFact {
                ty: Some(IrType::Primitive(Primitive::U64)),
                method: None,
            },
        )]);
        let cast = Expr {
            span: span(),
            kind: ExprKind::Cast {
                value: source,
                target: SyntaxType {
                    span: span(),
                    path: vec!["f32".into()],
                    arguments: vec![],
                },
            },
        };
        let expected = (9223372586610589697u64 as f32) as f64;
        assert_ne!(expected, ((9223372586610589697u64 as f64) as f32) as f64);
        assert_eq!(evaluate(&cast, &types), Value::Float(expected));
    }
    #[test]
    fn nested_division_evaluates_each_node_once() {
        let mut expr = Box::new(Expr {
            span: span(),
            kind: ExprKind::Number("1".into()),
        });
        for _ in 0..10 {
            expr = Box::new(Expr {
                span: span(),
                kind: ExprKind::Binary {
                    operator: "/".into(),
                    left: Box::new(Expr {
                        span: span(),
                        kind: ExprKind::Number("1".into()),
                    }),
                    right: expr,
                },
            });
        }
        let mut types = HashMap::new();
        let mut node = &*expr;
        while let ExprKind::Binary { right, .. } = &node.kind {
            types.insert(
                node as *const Expr as usize,
                super::StaticFact {
                    ty: Some(IrType::Primitive(Primitive::I32)),
                    method: None,
                },
            );
            node = right;
        }
        super::EVALUATION_COUNT.with(|count| count.set(0));
        assert_eq!(evaluate(&expr, &types), Value::Integer(1));
        let count = super::EVALUATION_COUNT.with(|count| count.get());
        assert!(count <= 21, "visited {count} nodes for 21 expressions");
    }
}
