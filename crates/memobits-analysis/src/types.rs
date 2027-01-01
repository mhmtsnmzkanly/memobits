//! Type checks for primitives and fixed arrays. Executable IR supports arrays of primitive,
//! struct/tuple, enum and nested-array elements (literal, repetition, indexing, element, row and
//! whole-array assignment, array parameters, results and `if`/block results), subject to backend
//! storage gates for owning values.
//! Name resolution across modules and ownership checking are separate passes.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use memobits_core::string::StringMethod as StrOp;
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_ir::{
    Access as IrAccess, FunctionId, LocalId, Primitive, Signature, Type as IrType, TypeId,
};
use memobits_project::Project;
use memobits_resolve::Resolution;
use memobits_syntax::{
    Access, Block, Expr, ExprKind, FieldInit, FieldPattern, GenericParameter, GenericParameterKind,
    InterpolationPart, ItemKind, MatchArm, Module, Parameter, Pattern, PatternKind, Statement,
    StatementKind, TupleBinding, Type, WhereBound,
};

mod arrays;
mod facts;
mod generics;
mod interfaces;
use memobits_core::intrinsics;
mod lists;
mod model;
mod operations;
mod owned_fn;
mod patterns;
mod templates;
mod typetable;
pub(crate) use facts::{
    AnonymousInfo, BuiltinMethod, CaptureFact, ContextualDefaults, OwnedClosure,
};
pub use facts::{
    ExprId, ExpressionFact, FieldFact, FunctionFacts, LocalFact, MatchArmFact, MatchFact,
    MatchPattern, OptionalChainFact, PathTarget, PathUse, PatternLiteral, SelectedCall,
    TupleInitializerFact, TupleProjectionFact, TypeFact, TypedModule, VariantFact, VariantUse,
};
use generics::validate_template;
use interfaces::qualified_interface;
use intrinsics::IntrinsicId;
use memobits_syntax::templates::{self as registry, Template};
use model::{
    ir_access, ir_parameter_access, ir_scalar_function, ir_type, FunctionParameter,
    ReferenceOrigin, TupleAliases, Ty,
};
use operations::{
    binary_overload, comparison_overload, compound_assign_overload, floating, int_limit, integer,
    numeric, unary_overload,
};
use patterns::ConstructorNames;
use templates::ResolvedArgument;
use typetable::{StructInfo, TypeTable, VariantInfo};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CheckMode {
    Types,
    Execution,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ExtensionIdentity {
    package: String,
    module: String,
    span: Span,
}

type MethodTable = HashMap<String, (Access, Vec<FunctionParameter>, Ty, Span, FunctionId)>;

#[derive(Clone)]
struct ExtensionCandidate {
    constructor: Option<String>,
    identity: ExtensionIdentity,
    module: String,
    span: Span,
    visible: bool,
    local: bool,
    target: Ty,
    interface: Option<String>,
    associated_types: HashMap<String, Ty>,
    methods: Rc<MethodTable>,
    public_methods: HashSet<String>,
    generic_target: Option<Type>,
    generic_parameters: Vec<GenericParameter>,
    generic_methods: Rc<[memobits_syntax::InterfaceMethod]>,
    declaration_imports: Rc<HashMap<String, String>>,
    /// The type and const arguments of a specialized generic receiver; the
    /// methods' own parameters are added to these.
    substitution: HashMap<String, Ty>,
    const_substitution: HashMap<String, u32>,
    /// Evidence for the bounds of the receiver type's parameters.
    evidence: Vec<GenericEvidence>,
}

#[derive(Clone)]
struct GenericFunctionTemplate {
    module: String,
    name: String,
    span: Span,
    generic_parameters: Vec<GenericParameter>,
    bounds: Vec<WhereBound>,
    bound_interfaces: Vec<String>,
    parameters: Vec<Parameter>,
    result: Option<Type>,
}

/// Qualified templates are shared across checkers. Module-local names shadow
/// them exactly as they did in the installed function environment.
#[derive(Clone, Default)]
struct GenericFunctions {
    qualified: Rc<HashMap<String, GenericFunctionTemplate>>,
    local: Rc<HashMap<String, GenericFunctionTemplate>>,
}

impl GenericFunctions {
    fn get(&self, name: &str) -> Option<&GenericFunctionTemplate> {
        self.local.get(name).or_else(|| self.qualified.get(name))
    }

    fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    fn insert(&mut self, name: String, template: GenericFunctionTemplate) {
        Rc::make_mut(&mut self.local).insert(name, template);
    }
}

#[derive(Clone)]
struct GenericSpecialization {
    template: GenericFunctionTemplate,
    substitution: HashMap<String, Ty>,
    const_substitution: HashMap<String, u32>,
    evidence: Vec<GenericEvidence>,
    signature: Signature,
    id: FunctionId,
    key: String,
}

#[derive(Clone)]
struct GenericMethodSpecialization {
    identity: ExtensionIdentity,
    module: String,
    extension_span: Span,
    method: memobits_syntax::InterfaceMethod,
    target: Ty,
    substitution: HashMap<String, Ty>,
    const_substitution: HashMap<String, u32>,
    evidence: Vec<GenericEvidence>,
    id: FunctionId,
    key: String,
}

#[derive(Clone)]
struct GenericEvidence {
    /// The generic parameter whose bound this evidence satisfies.
    parameter: String,
    interface: String,
    candidate: ExtensionCandidate,
}

#[derive(Clone, Default)]
struct SpecializationRegistry {
    next_id: u32,
    by_key: HashMap<String, FunctionId>,
    requests: Vec<GenericSpecialization>,
    method_requests: Vec<GenericMethodSpecialization>,
    method_by_key: HashMap<String, FunctionId>,
    /// Finished anonymous functions, in the order they were checked.
    anonymous: Vec<FunctionFacts>,
}
const UNIT: Ty = Ty::Primitive("Unit");
const BOOL: Ty = Ty::Primitive("bool");
const I32: Ty = Ty::Primitive("i32");
const F64: Ty = Ty::Primitive("f64");
const U8: Ty = Ty::Primitive("u8");
const U32: Ty = Ty::Primitive("u32");

fn target_name(ty: &Ty) -> Option<&'static str> {
    match ty {
        Ty::Primitive(name) => Some(*name),
        _ => None,
    }
}
fn access_name(access: IrAccess) -> &'static str {
    match access {
        IrAccess::Owned => "owned",
        IrAccess::Borrow => "borrow",
        IrAccess::Share => "share",
    }
}
/// Primitives and static handles copy implicitly. A function value is an owner (see
/// `owned_fn`) and is never copied.
fn is_scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::Primitive(_) | Ty::EmbeddedBytes)
}
/// A function type with the `var` marker cleared: lending to a `borrow fn` or
/// `share fn` parameter compares signatures only.
fn without_var(ty: &Ty) -> Ty {
    match ty {
        Ty::Function(parameters, result, _, source) => {
            Ty::Function(parameters.clone(), result.clone(), false, *source)
        }
        other => other.clone(),
    }
}
fn read_type(ty: Ty) -> Ty {
    match ty {
        // A `borrow fn` / `share fn` parameter is never read out as a value.
        Ty::Reference { inner, .. } if !matches!(*inner, Ty::Function(..)) => *inner,
        other => other,
    }
}
fn tuple_field_index(name: &str, count: usize, aliases: &TupleAliases) -> Option<usize> {
    name.parse::<usize>()
        .ok()
        .filter(|index| *index < count)
        .or_else(|| {
            aliases
                .labels
                .iter()
                .position(|label| label.as_deref() == Some(name))
        })
}

fn with_tuple_aliases(ty: Ty, aliases: Option<&TupleAliases>) -> Ty {
    match (ty, aliases) {
        (Ty::Tuple(id, name, _), Some(aliases)) => Ty::Tuple(id, name, aliases.clone()),
        (ty, _) => ty,
    }
}
fn compatible(actual: &Ty, expected: &Ty) -> bool {
    match (actual, expected) {
        (
            Ty::Reference {
                access: actual_access,
                inner: actual_inner,
                ..
            },
            Ty::Reference {
                access: expected_access,
                inner: expected_inner,
                ..
            },
        ) => {
            compatible(actual_inner, expected_inner)
                && match expected_access {
                    IrAccess::Owned => false,
                    IrAccess::Borrow => {
                        matches!(actual_access, IrAccess::Borrow | IrAccess::Share)
                    }
                    IrAccess::Share => *actual_access == IrAccess::Share,
                }
        }
        (Ty::Tuple(actual, _, _), Ty::Tuple(expected, _, _)) => actual == expected,
        // A `fn` value may be used where a `var fn` is expected, not the reverse.
        (
            Ty::Function(actual_parameters, actual_result, actual_var, actual_source),
            Ty::Function(expected_parameters, expected_result, expected_var, expected_source),
        ) => {
            actual_parameters == expected_parameters
                && actual_result == expected_result
                && (!*actual_var || *expected_var)
                && actual_source == expected_source
        }
        _ => {
            actual == expected
                || matches!(actual, Ty::Error | Ty::Never)
                || matches!(expected, Ty::Error)
        }
    }
}
fn reference_access_matches(actual: &Ty, access: IrAccess) -> bool {
    matches!(
        (access, actual),
        (
            IrAccess::Borrow,
            Ty::Reference {
                access: IrAccess::Borrow | IrAccess::Share,
                ..
            },
        ) | (
            IrAccess::Share,
            Ty::Reference {
                access: IrAccess::Share,
                ..
            },
        ) | (_, Ty::Error | Ty::Never)
    )
}
/// Parser-built `try` variant markers (see `Parser::try_match`).
const TRY_OK: &str = "$try_ok";
const TRY_ERR: &str = "$try_err";
const COALESCE: &str = "$coalesce";
fn is_try_match(arms: &[MatchArm]) -> bool {
    has_marker(arms, TRY_OK) || has_marker(arms, COALESCE)
}
fn has_marker(arms: &[MatchArm], marker: &str) -> bool {
    matches!(
        arms.first().map(|arm| &arm.pattern.kind),
        Some(PatternKind::Variant { path, .. }) if path.as_slice() == [marker]
    )
}
/// Most uncovered example patterns a non-exhaustive `match` names.
const MAX_MISSING_PATTERNS: usize = 4;

/// Expand a checked constant after resolving bare variant names.
fn structural_pattern(value: Expr) -> Pattern {
    let span = value.span;
    let kind = match value.kind {
        ExprKind::Struct { path, fields, .. } => PatternKind::Struct {
            ty: Type {
                span,
                path: path.into_iter().skip(1).collect(),
                arguments: vec![],
            },
            rest: false,
            fields: fields
                .into_iter()
                .map(|f| memobits_syntax::StructPatternField {
                    span,
                    field: f.name,
                    pattern: structural_pattern(f.value),
                })
                .collect(),
        },
        ExprKind::Path(path) => PatternKind::Variant {
            path,
            slots: vec![],
        },
        ExprKind::Call {
            callee, arguments, ..
        } => {
            let ExprKind::Path(path) = callee.kind else {
                unreachable!("variant path")
            };
            PatternKind::Variant {
                path,
                slots: arguments.into_iter().map(structural_pattern).collect(),
            }
        }
        _ => PatternKind::Literal(Box::new(value)),
    };
    Pattern { span, kind }
}

/// A pattern as written, for diagnostics.
fn render_pattern(pattern: &Pattern) -> String {
    match &pattern.kind {
        PatternKind::Wildcard => "_".into(),
        PatternKind::Binding(name) => name.clone(),
        PatternKind::At { binding, pattern } => format!("{binding} @ {}", render_pattern(pattern)),
        PatternKind::Variant { path, slots } if slots.is_empty() => path.join("::"),
        PatternKind::Variant { path, slots } => format!(
            "{}({})",
            path.join("::"),
            slots
                .iter()
                .map(render_pattern)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        PatternKind::Struct { ty, fields, rest } => format!(
            "{} {{ {}{} }}",
            ty.path.join("::"),
            fields
                .iter()
                .map(|field| format!("{}: {}", field.field, render_pattern(&field.pattern)))
                .collect::<Vec<_>>()
                .join(", "),
            if *rest {
                if fields.is_empty() {
                    ".."
                } else {
                    ", .."
                }
            } else {
                ""
            }
        ),
        PatternKind::Tuple(elements) if elements.len() == 1 => {
            format!("({},)", render_pattern(&elements[0]))
        }
        PatternKind::Tuple(elements) => format!(
            "({})",
            elements
                .iter()
                .map(render_pattern)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        PatternKind::Literal(literal) => literal_text(literal),
        PatternKind::Constant { path, .. } => path.join("::"),
        PatternKind::Range {
            start,
            end,
            inclusive,
        } => format!(
            "{}..{}{}",
            literal_text(start),
            if *inclusive { "=" } else { "" },
            literal_text(end)
        ),
        PatternKind::Or(alternatives) => alternatives
            .iter()
            .map(render_pattern)
            .collect::<Vec<_>>()
            .join(" | "),
    }
}

fn untyped_range_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Number(raw) => raw.is_untyped_integer(),
        ExprKind::Unary { operator, operand } => {
            (operator == "-" || operator == "+") && untyped_range_literal(operand)
        }
        _ => false,
    }
}

/// A literal pattern's expression as source text.
fn literal_text(literal: &Expr) -> String {
    match &literal.kind {
        // A radix or separated literal is echoed as written.
        ExprKind::Number(number) => number.written().to_owned(),
        ExprKind::TypedNumber { raw, .. } => raw.clone(),
        ExprKind::Unary { operand, .. } => format!("-{}", literal_text(operand)),
        ExprKind::Bool(value) => value.to_string(),
        ExprKind::CharLiteral(value) => format!("{value:?}"),
        ExprKind::EmbeddedBytes(bytes) => format!("<{} bytes>", bytes.len()),
        ExprKind::StringLiteral(text) => format!("{text:?}"),
        _ => "_".into(),
    }
}

/// Two binding types are the same for an or-pattern when they agree apart
/// from the identity of the pattern they borrow from.
fn same_binding_type(left: &Ty, right: &Ty) -> bool {
    match (left, right) {
        (
            Ty::Reference {
                access: left_access,
                inner: left_inner,
                ..
            },
            Ty::Reference {
                access: right_access,
                inner: right_inner,
                ..
            },
        ) => left_access == right_access && left_inner == right_inner,
        _ => left == right,
    }
}

fn name_of(ty: &Ty) -> String {
    name(ty)
}

fn name(ty: &Ty) -> String {
    match ty {
        Ty::Primitive(s) => s.to_string(),
        Ty::EmbeddedBytes => "EmbeddedBytes".into(),
        Ty::String => "string".into(),
        Ty::List(element) => format!("List<{}>", name(element)),
        Ty::Box(inner) => format!("Box<{}>", name(inner)),
        Ty::Array(element, count) => format!("array<{}, {count}>", name(element)),
        Ty::Struct(_, name) | Ty::Tuple(_, name, _) | Ty::Enum(_, name) => name.to_string(),
        Ty::Function(parameters, result, var, _) => {
            let parameters = parameters
                .iter()
                .map(|parameter| match parameter.access {
                    IrAccess::Owned => name(&parameter.ty),
                    access => format!("{} {}", access_name(access), name(&parameter.ty)),
                })
                .collect::<Vec<_>>()
                .join(", ");
            let var = if *var { "var " } else { "" };
            if **result == UNIT {
                format!("{var}fn({parameters})")
            } else {
                format!("{var}fn({parameters}) -> {}", name(result))
            }
        }
        Ty::Reference { access, inner, .. } => {
            format!("{} {}", access_name(*access), name(inner))
        }
        Ty::Never => "never".into(),
        Ty::Error => "unknown".into(),
    }
}
/// The named local at the root of a projection chain: any mix of indexing and
/// field access such as `a[i].pts[j].x`.
/// ` ('name' is not writable here)` for the root binding of a place, so an
/// error about a missing write permission names the variable. Diagnostics
/// only: capture inference does not read messages.
fn root_note(expr: &Expr) -> String {
    match place_root(expr) {
        Some(path) if path.len() == 1 => format!(" ('{}' is not writable here)", path[0]),
        _ => String::new(),
    }
}
fn place_root(expr: &Expr) -> Option<&Vec<String>> {
    match &expr.kind {
        ExprKind::Path(path) => Some(path),
        ExprKind::Index { base, .. } | ExprKind::Field { base, .. } => place_root(base),
        _ => None,
    }
}
#[derive(PartialEq)]
enum AssignmentStep<'a> {
    Field(&'a str),
    Slot(u32),
    Index(Option<i128>),
}

fn assignment_path<'a>(
    mut target: &'a Expr,
    slots: &HashMap<usize, u32>,
) -> Vec<AssignmentStep<'a>> {
    let mut steps = Vec::new();
    loop {
        match &target.kind {
            ExprKind::Index { base, index } => {
                steps.push(AssignmentStep::Index(constant_index(index)));
                target = base;
            }
            ExprKind::Field { base, name } => {
                steps.push(match slots.get(&(target as *const Expr as usize)) {
                    Some(slot) => AssignmentStep::Slot(*slot),
                    None => AssignmentStep::Field(name),
                });
                target = base;
            }
            _ => break,
        }
    }
    steps.reverse();
    steps
}

fn disjoint_paths(left: &[AssignmentStep], right: &[AssignmentStep]) -> bool {
    for (a, b) in left.iter().zip(right) {
        match (a, b) {
            (AssignmentStep::Index(None), _) | (_, AssignmentStep::Index(None)) => continue,
            _ if a != b => return true,
            _ => {}
        }
    }
    false
}

fn constant_index(expr: &Expr) -> Option<i128> {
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
        ExprKind::Unary { operator, operand } if operator == "+" => constant_index(operand),
        ExprKind::Unary { operator, operand } if operator == "-" => {
            constant_index(operand)?.checked_neg()
        }
        _ => None,
    }
}
fn diagnostic(number: u16, span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Type, number).unwrap(),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}
struct Flow {
    falls: bool,
    breaks: BTreeSet<usize>,
}
impl Flow {
    const NEXT: Self = Self {
        falls: true,
        breaks: BTreeSet::new(),
    };
    const STOP: Self = Self {
        falls: false,
        breaks: BTreeSet::new(),
    };

    fn then(mut self, next: Self) -> Self {
        if self.falls {
            self.breaks.extend(next.breaks);
            self.falls = next.falls;
        }
        self
    }

    // Only breaks targeting this loop let an unconditional loop fall through.
    // A conditional or iterable loop can also execute zero times.
    fn loop_body(body: &Block, may_skip: bool) -> Self {
        let exits = flow_block(body).breaks;
        Self {
            falls: may_skip || exits.contains(&0),
            breaks: exits
                .into_iter()
                .filter_map(|depth| depth.checked_sub(1))
                .collect(),
        }
    }
}
fn flow_block(block: &Block) -> Flow {
    let mut flow = Flow::NEXT;
    for statement in &block.statements {
        flow = flow.then(match &statement.kind {
            StatementKind::Binding { value, .. }
            | StatementKind::Destructure { value, .. }
            | StatementKind::TupleDestructure { value, .. }
            | StatementKind::Expression(value) => flow_expr(value),
            StatementKind::Assign {
                target,
                value,
                operator,
            } => {
                let mut rhs = flow_expr(value);
                if operator == "??=" {
                    rhs.falls = true;
                }
                flow_expr(target).then(rhs)
            }
            StatementKind::Return(value) => value
                .as_ref()
                .map_or(Flow::STOP, flow_expr)
                .then(Flow::STOP),
            StatementKind::MultipleAssign(group) => {
                let mut flow = Flow::NEXT;
                for values in [true, false] {
                    for item in &group.statements {
                        if let StatementKind::Assign { target, value, .. } = &item.kind {
                            flow = flow.then(flow_expr(if values { value } else { target }));
                        }
                    }
                }
                flow
            }
            StatementKind::Loop(body) => Flow::loop_body(body, false),
            StatementKind::LoopIf { condition, body } => {
                flow_expr(condition).then(Flow::loop_body(body, true))
            }
            StatementKind::ForEach {
                items, step, body, ..
            } => flow_expr(items)
                .then(step.as_deref().map_or(Flow::NEXT, flow_expr))
                .then(Flow::loop_body(body, true)),
            StatementKind::RangeLoop {
                start,
                end,
                step,
                body,
                ..
            } => flow_expr(start)
                .then(flow_expr(end))
                .then(step.as_deref().map_or(Flow::NEXT, flow_expr))
                .then(Flow::loop_body(body, true)),
            StatementKind::Break(depth) => Flow {
                falls: false,
                breaks: BTreeSet::from([*depth]),
            },
            StatementKind::Continue(_) => Flow::STOP,
        });
    }
    if let Some(tail) = &block.tail {
        flow = flow.then(flow_expr(tail));
    }
    flow
}
fn flow_expr(expr: &Expr) -> Flow {
    match &expr.kind {
        ExprKind::Number(_)
        | ExprKind::TypedNumber { .. }
        | ExprKind::EmbeddedBytes(_)
        | ExprKind::StringLiteral(_)
        | ExprKind::CharLiteral(_)
        | ExprKind::Bool(_)
        | ExprKind::Path(_) => Flow::NEXT,
        ExprKind::Interpolation(parts) => parts
            .iter()
            .filter_map(|part| part.value())
            .fold(Flow::NEXT, |flow, value| flow.then(flow_expr(value))),
        ExprKind::Array(elements) => elements
            .iter()
            .fold(Flow::NEXT, |flow, element| flow.then(flow_expr(element))),
        ExprKind::Tuple(elements) => elements.iter().fold(Flow::NEXT, |flow, element| {
            flow.then(flow_expr(&element.value))
        }),
        ExprKind::RepeatArray { value, count } => {
            if count.raw.bytes().all(|byte| byte == b'0' || byte == b'_') {
                Flow::NEXT
            } else {
                flow_expr(value)
            }
        }
        ExprKind::ConstArray(inner) => flow_expr(inner),
        ExprKind::Index { base, index } => flow_expr(base).then(flow_expr(index)),
        ExprKind::Unary { operand, .. }
        | ExprKind::Cast { value: operand, .. }
        | ExprKind::Propagate(operand) => flow_expr(operand),
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            let left_flow = flow_expr(left);
            let right_flow = flow_expr(right);
            if matches!(operator.as_str(), "&&" | "||") {
                left_flow.then(Flow {
                    falls: true,
                    ..right_flow
                })
            } else {
                left_flow.then(right_flow)
            }
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            let mut args = arguments
                .iter()
                .fold(Flow::NEXT, |flow, arg| flow.then(flow_expr(arg)));
            // A missing receiver skips even a diverging argument.
            if matches!(callee.kind, ExprKind::OptionalField { .. }) {
                args.falls = true;
            }
            flow_expr(callee).then(args)
        }
        ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => flow_expr(base),
        ExprKind::Struct { fields, .. } => fields
            .iter()
            .fold(Flow::NEXT, |flow, field| flow.then(flow_expr(&field.value))),
        ExprKind::Block(block) => flow_block(block),
        // Defining a function does not run its body.
        ExprKind::Function(_) => Flow::NEXT,
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            let condition = flow_expr(condition);
            let then_flow = flow_block(then_branch);
            let else_flow = else_branch.as_ref().map_or(Flow::NEXT, |e| flow_expr(e));
            condition.then(Flow {
                falls: then_flow.falls || else_flow.falls,
                breaks: then_flow
                    .breaks
                    .into_iter()
                    .chain(else_flow.breaks)
                    .collect(),
            })
        }
        ExprKind::Match { scrutinee, arms } => {
            let scrutinee = flow_expr(scrutinee);
            let mut falls = arms.is_empty();
            let mut breaks = BTreeSet::new();
            for arm in arms {
                let arm_flow = flow_expr(&arm.body);
                falls |= arm_flow.falls;
                breaks.extend(arm_flow.breaks);
                if let Some(guard) = &arm.guard {
                    breaks.extend(flow_expr(guard).breaks);
                }
            }
            scrutinee.then(Flow { falls, breaks })
        }
    }
}

impl Ty {
    /// The type under every `Box` level.
    fn unboxed(self) -> Ty {
        peel_boxes(self).0
    }
}

impl Checker {
    /// Type of the receiver of a built-in String or List method: the value
    /// itself, looking through one reference and any boxes (a box lends its
    /// value). A boxed receiver must be a named place, so the box is addressed
    /// in place.
    pub(super) fn builtin_receiver(&mut self, base: &Expr, temporary_box_read: bool) -> Ty {
        let ty = self.expr(base, None);
        self.checked_builtin_receiver(base, ty, temporary_box_read)
    }
    pub(super) fn checked_builtin_receiver(
        &mut self,
        base: &Expr,
        ty: Ty,
        temporary_box_read: bool,
    ) -> Ty {
        let (peeled, boxed) = peel_boxes(read_type(ty));
        if boxed
            && !(temporary_box_read && matches!(base.kind, ExprKind::Call { .. }))
            && !matches!(
                base.kind,
                ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
            )
        {
            self.error(
                17,
                base.span,
                "a method through a Box needs the box in a named local, field or element; bind the box to a local first",
            );
            return Ty::Error;
        }
        peeled
    }
}

/// The type under every `Box` level (looking through one reference) and
/// whether any box was peeled.
fn peel_boxes(ty: Ty) -> (Ty, bool) {
    let mut ty = ty;
    let mut peeled = false;
    while let Ty::Box(inner) = ty {
        ty = *inner;
        peeled = true;
    }
    (ty, peeled)
}

/// Number of `Box` levels around a type, looking through one reference.
fn box_depth(ty: &Ty) -> u32 {
    let mut ty = match ty {
        Ty::Reference { inner, .. } => inner.as_ref(),
        other => other,
    };
    let mut depth = 0;
    while let Ty::Box(inner) = ty {
        depth += 1;
        ty = inner;
    }
    depth
}

fn type_facts(table: &TypeTable) -> Vec<TypeFact> {
    // Converting a field type can intern a function-value wrapper (see
    // `owned_fn`), so repeat until the table stops growing.
    loop {
        let count = table.definitions().len();
        let facts = type_facts_once(table);
        if table.definitions().len() == count {
            return facts;
        }
    }
}

fn type_facts_once(table: &TypeTable) -> Vec<TypeFact> {
    let unit = || IrType::Primitive(Primitive::Unit);
    table
        .definitions()
        .iter()
        .enumerate()
        .map(|(id, info)| TypeFact {
            range_inclusive: table.range(id as u32).map(|(_, inclusive)| inclusive),
            module: info.module.clone(),
            name: info.name.clone(),
            span: info.span,
            is_enum: info.is_enum,
            error_ancestry: table.error_ancestry(id as u32),
            entry_outcome: match table.enum_template(id as u32).map(|template| template.id) {
                Some(registry::TemplateId::Result) => Some(memobits_ir::EntryOutcome::Result),
                Some(registry::TemplateId::Option) => Some(memobits_ir::EntryOutcome::Option),
                _ => None,
            },
            fields: info
                .fields
                .iter()
                .map(|field| FieldFact {
                    name: field.name.clone(),
                    public: field.public,
                    ty: if info.module == "\0tuple"
                        && info.name.starts_with("fn(")
                        && field.name == "0"
                    {
                        ir_scalar_function(&field.ty)
                    } else {
                        ir_type(&field.ty)
                    }
                    .unwrap_or_else(unit),
                })
                .collect(),
            variants: info
                .variants
                .iter()
                .map(|variant| VariantFact {
                    name: variant.name.clone(),
                    payload: variant
                        .payload
                        .iter()
                        .map(|ty| ir_type(ty).unwrap_or_else(unit))
                        .collect(),
                })
                .collect(),
        })
        .collect()
}

/// One captured variable of the closure being checked.
struct CapturePlan {
    name: String,
    /// `Borrow` or `Share`.
    access: IrAccess,
    /// The captured variable's type (not a reference).
    inner: Ty,
    /// The variable's local in the enclosing function.
    local: Option<LocalId>,
    /// The variable is a reference (a `borrow`/`share` parameter) or a
    /// second-class closure: it cannot move into an owned environment.
    unmovable: bool,
}

enum BodyMode<'a> {
    /// The capture analysis: the body is checked once without facts, with every
    /// enclosing variable visible as a hidden share parameter. The checker
    /// records which of them it writes (`Checker::note_write`) and which it
    /// uses; diagnostics are dropped.
    Infer,
    /// The real check with the captures bound as trailing parameters.
    Final { captures: &'a [CapturePlan] },
}

struct ClosureBodyResult {
    result: Ty,
    own_facts: Option<FunctionFacts>,
    /// Enclosing names the body used, in order of first use (analysis only).
    captured: Vec<String>,
    /// The used names the body writes (analysis only).
    shared: HashSet<String>,
}

/// What the capture analysis found for one function literal.
#[derive(Clone)]
struct CaptureAnalysis {
    /// Enclosing names the body uses, in order of first use.
    used: Vec<String>,
    /// The subset the body mutates (needs a share capture).
    shared: HashSet<String>,
    /// The body's result type as the analysis saw it.
    result: Ty,
}

/// Origins of the hidden capture parameters of the analysis carry this bit, so
/// the checker can tell a write to a capture from a write to anything else.
const CAPTURE_ORIGIN: usize = 1 << (usize::BITS - 1);

/// The access a function value needs when it is only called: `Share` for a
/// `share fn` parameter or a closure that mutates its captures.
fn function_effect(binding: &Binding) -> IrAccess {
    if let Some(access) = binding.closure {
        return access;
    }
    match &binding.ty {
        Ty::Reference {
            access: IrAccess::Share,
            ..
        } => IrAccess::Share,
        _ => IrAccess::Borrow,
    }
}

/// How the capture analysis sees one enclosing variable: a hidden share
/// parameter (a function value takes the access its own effect has), so that
/// any permitted use type-checks. The checker records the writes.
fn infer_view(binding: &Binding, origin: usize) -> Binding {
    let inner = match &binding.ty {
        Ty::Reference { inner, .. } => inner.as_ref().clone(),
        other => other.clone(),
    };
    let access = if matches!(inner, Ty::Function(_, _, true, _)) {
        // A `var fn` value may be called or lent to a `share fn` parameter.
        IrAccess::Share
    } else if matches!(inner, Ty::Function(..)) {
        function_effect(binding)
    } else {
        IrAccess::Share
    };
    Binding {
        closure: None,
        ty: Ty::Reference {
            access,
            inner: Box::new(inner),
            origin: ReferenceOrigin::Binding(origin),
        },
        mutable: false,
        access,
        id: None,
        origin,
    }
}

fn pattern_binds(pattern: &Pattern, name: &str) -> bool {
    match &pattern.kind {
        PatternKind::Binding(binding) => binding == name,
        PatternKind::At { binding, pattern } => binding == name || pattern_binds(pattern, name),
        PatternKind::Variant { slots, .. } | PatternKind::Tuple(slots) => {
            slots.iter().any(|slot| pattern_binds(slot, name))
        }
        PatternKind::Struct { fields, .. } => fields
            .iter()
            .any(|field| pattern_binds(&field.pattern, name)),
        PatternKind::Or(alternatives) => alternatives
            .iter()
            .any(|pattern| pattern_binds(pattern, name)),
        PatternKind::Wildcard
        | PatternKind::Literal(_)
        | PatternKind::Constant { .. }
        | PatternKind::Range { .. } => false,
    }
}

/// Detect whether a function body assigns directly to one of its parameter
/// cells. This summary is needed before checking callers so source order does
/// not affect the access required by a `share fn` parameter.
fn parameter_cell_is_reassigned(body: &Block, name: &str) -> bool {
    fn block_has(block: &Block, name: &str, shadowed: bool) -> bool {
        let mut shadowed = shadowed;
        for statement in &block.statements {
            let found = match &statement.kind {
                StatementKind::Destructure { fields, value, .. } => {
                    expr_has(value, name, shadowed) || {
                        shadowed |= fields.iter().any(|field| field.binding == name);
                        false
                    }
                }
                StatementKind::TupleDestructure {
                    elements, value, ..
                } => {
                    fn binds(elements: &[TupleBinding], name: &str) -> bool {
                        elements.iter().any(|element| {
                            element.binding == name
                                || element
                                    .nested
                                    .as_ref()
                                    .is_some_and(|nested| binds(nested, name))
                        })
                    }
                    let found = expr_has(value, name, shadowed);
                    shadowed |= binds(elements, name);
                    found
                }
                StatementKind::Binding {
                    name: bound, value, ..
                } => {
                    let found = expr_has(value, name, shadowed);
                    shadowed |= bound == name;
                    found
                }
                StatementKind::Assign { target, value, .. } => {
                    (!shadowed
                        && matches!(&target.kind, ExprKind::Path(path) if path.as_slice() == [name]))
                        || expr_has(value, name, shadowed)
                }
                StatementKind::Expression(expression) => expr_has(expression, name, shadowed),
                StatementKind::Return(expression) => expression
                    .as_ref()
                    .is_some_and(|expression| expr_has(expression, name, shadowed)),
                StatementKind::MultipleAssign(body) | StatementKind::Loop(body) => {
                    block_has(body, name, shadowed)
                }
                StatementKind::LoopIf { condition, body } => {
                    expr_has(condition, name, shadowed) || block_has(body, name, shadowed)
                }
                StatementKind::ForEach {
                    index,
                    binding,
                    items,
                    step,
                    body,
                    ..
                } => {
                    expr_has(items, name, shadowed)
                        || step
                            .as_deref()
                            .is_some_and(|step| expr_has(step, name, shadowed))
                        || block_has(
                            body,
                            name,
                            shadowed
                                || binding == name
                                || index.as_ref().is_some_and(|(n, _)| n == name),
                        )
                }
                StatementKind::RangeLoop {
                    binding,
                    start,
                    end,
                    step,
                    body,
                    ..
                } => {
                    expr_has(start, name, shadowed)
                        || expr_has(end, name, shadowed)
                        || step
                            .as_deref()
                            .is_some_and(|step| expr_has(step, name, shadowed))
                        || block_has(body, name, shadowed || binding == name)
                }
                StatementKind::Break(_) | StatementKind::Continue(_) => false,
            };
            if found {
                return true;
            }
        }
        block
            .tail
            .as_deref()
            .is_some_and(|tail| expr_has(tail, name, shadowed))
    }

    fn expr_has(expr: &Expr, name: &str, shadowed: bool) -> bool {
        match &expr.kind {
            ExprKind::Array(values) => values.iter().any(|value| expr_has(value, name, shadowed)),
            ExprKind::Tuple(elements) => elements.iter().any(|element| expr_has(&element.value, name, shadowed)),
            ExprKind::RepeatArray { value, .. }
            | ExprKind::ConstArray(value)
            | ExprKind::Unary { operand: value, .. }
            | ExprKind::Cast { value, .. }
            | ExprKind::Propagate(value) => expr_has(value, name, shadowed),
            ExprKind::Index { base, index } => {
                expr_has(base, name, shadowed) || expr_has(index, name, shadowed)
            }
            ExprKind::Binary { left, right, .. } => {
                expr_has(left, name, shadowed) || expr_has(right, name, shadowed)
            }
            ExprKind::Call { callee, arguments, .. } => {
                expr_has(callee, name, shadowed)
                    || arguments.iter().any(|argument| expr_has(argument, name, shadowed))
            }
            ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => {
                expr_has(base, name, shadowed)
            }
            ExprKind::Struct { fields, .. } => fields.iter().any(|field| expr_has(&field.value, name, shadowed)),
            ExprKind::Block(block) => block_has(block, name, shadowed),
            ExprKind::If { condition, then_branch, else_branch } => {
                expr_has(condition, name, shadowed)
                    || block_has(then_branch, name, shadowed)
                    || else_branch.as_deref().is_some_and(|branch| expr_has(branch, name, shadowed))
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_has(scrutinee, name, shadowed)
                    || arms.iter().any(|arm| {
                        let arm_shadowed = shadowed || pattern_binds(&arm.pattern, name);
                        arm.guard.as_ref().is_some_and(|guard| expr_has(guard, name, arm_shadowed))
                            || expr_has(&arm.body, name, arm_shadowed)
                    })
            }
            ExprKind::Function(function) => {
                let local_shadow = function.parameters.iter().any(|parameter| parameter.name == name);
                function.default_result.as_ref().is_some_and(|default| expr_has(default, name, shadowed || local_shadow))
                    || block_has(&function.body, name, shadowed || local_shadow)
            }
            ExprKind::Interpolation(parts) => parts.iter().any(|part| {
                matches!(part,
                    InterpolationPart::Value(value)
                    | InterpolationPart::FormattedValue(value, _) if expr_has(value, name, shadowed))
            }),
            ExprKind::Path(_) | ExprKind::Number(_) | ExprKind::TypedNumber { .. }
            | ExprKind::EmbeddedBytes(_) | ExprKind::StringLiteral(_) | ExprKind::CharLiteral(_) | ExprKind::Bool(_) => false,
        }
    }

    block_has(body, name, false)
}

#[derive(Clone)]
struct Binding {
    /// Set for a local bound to a closure that captures variables: the access
    /// the closure needs (`Borrow`: read captures only, `Share`: it mutates).
    /// Such a local is second-class: it can only be called or passed to a
    /// `borrow fn` / `share fn` parameter.
    closure: Option<IrAccess>,
    ty: Ty,
    /// Rebinding mutability, independent of parameter access.
    mutable: bool,
    /// Parameter access mode retained for future call/loan checking.
    access: IrAccess,
    id: Option<LocalId>,
    origin: usize,
}
impl Binding {
    fn owner_origin(&self) -> usize {
        match self.ty {
            Ty::Reference {
                origin: ReferenceOrigin::Binding(owner),
                ..
            } => owner,
            _ => self.origin,
        }
    }
}

#[derive(Clone)]
struct Checker {
    /// `host allocator`: heap-producing string operations are errors when false.
    alloc: bool,
    diagnostics: Vec<Diagnostic>,
    lowering: bool,
    /// Addresses of expressions in an owned-value position (binding initialiser,
    /// `=` right-hand side, return/tail value, owned aggregate argument, array
    /// element) that may be a whole aggregate: array and struct literals,
    /// repetitions, named locals, and the tails of `if`/block expressions in
    /// such a position.
    allowed_arrays: HashSet<usize>,
    concat_destination: Option<usize>,
    share_field_assignment: bool,
    parameter_origins: HashSet<usize>,
    temporary_reference_argument: Option<usize>,
    /// Only the immediate argument to a share parameter can lend a
    /// primitive projection exclusively, including callback arguments.
    share_projection_argument: Option<usize>,
    /// Field reads that already failed; they are not also reported as extractions.
    failed_fields: HashSet<usize>,
    /// Address of the path expression currently checked as an index or field base.
    index_base: usize,
    /// Module whose names and field visibility are being checked.
    module: String,
    table: Rc<TypeTable>,
    /// Concrete semantic substitutions for a generic function body. These are
    /// populated only by call-site inference; declaration spelling is never
    /// used to guess a runtime argument type.
    generic_types: HashMap<String, Ty>,
    generic_consts: HashMap<String, u32>,
    generic_evidence: Vec<GenericEvidence>,
    generic_functions: GenericFunctions,
    specialization_registry: Option<Rc<RefCell<SpecializationRegistry>>>,
    generic_path_targets: HashMap<usize, (FunctionId, Ty)>,
    functions: Rc<HashMap<String, Ty>>,
    function_ids: Rc<HashMap<String, FunctionId>>,
    facts: Option<FunctionFacts>,
    qualified_overrides: Rc<BTreeMap<String, String>>,
    qualified_functions: Rc<HashMap<String, Ty>>,
    qualified_function_ids: Rc<HashMap<String, FunctionId>>,
    imports: Rc<HashMap<String, String>>,
    extension_candidates: Rc<Vec<ExtensionCandidate>>,
    scopes: Vec<HashMap<String, Binding>>,
    /// Scopes of the functions that enclose the anonymous function being
    /// checked. A use of one of their names is a capture.
    outer_scopes: Vec<HashMap<String, Binding>>,
    /// Number of leading `outer_scopes` entries that belong to functions
    /// enclosing the immediate parent (the rest are the parent's own scopes).
    outer_boundary: usize,
    /// The enclosing names the current anonymous function used, with the
    /// index of the outer scope that holds each, in order of first use.
    captured: RefCell<Vec<(String, usize)>>,
    /// Capture analysis: origins of capture parameters the body has written.
    capture_writes: HashSet<usize>,
    /// Capture analysis results of the function literals under the outermost
    /// one being checked, so each body is analysed once.
    capture_cache: HashMap<usize, CaptureAnalysis>,
    next_capture_origin: usize,
    // Available during group checking even when no lowering facts are requested.
    assignment_slots: Option<HashMap<usize, u32>>,
    /// Nesting of function literals being checked, and of analysis passes.
    closure_depth: usize,
    infer_depth: usize,
    /// Set by the caller right before a function literal is checked: where the
    /// literal stands (a capturing closure is only valid in two positions).
    closure_context: Option<ClosureContext>,
    /// Function literals that capture variables, by node address, with the
    /// access they need.
    closure_exprs: HashMap<usize, IrAccess>,
    /// Path expressions that may name a closure local (callee and argument
    /// positions).
    closure_uses: HashSet<usize>,
    /// Callee paths that name a top-level function directly: their fact keeps
    /// the scalar function type (no function-value wrapper is needed).
    direct_callees: HashSet<usize>,
    /// Set while the arguments of a call through a function value are checked.
    value_call: bool,
    result: Ty,
    result_has_default: bool,
    match_probe_depth: usize,
}

/// Where a function literal stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClosureContext {
    /// A direct argument of a `borrow fn` (`Borrow`) or `share fn` (`Share`)
    /// parameter.
    Argument(IrAccess),
    /// The initializer of an immutable `let`.
    Binding,
}
impl Checker {
    // Keep the resolver's decision in the caller's package namespace.
    fn qualified_function_path(&self, path: &[String]) -> String {
        if !self.qualified_overrides.is_empty() {
            if let Some(target) = self.qualified_overrides.get(&path.join("::")) {
                return target.clone();
            }
        }
        self.imports.get(&path[0]).map_or_else(
            || path.join("::"),
            |target| format!("{target}::{}", path[1..].join("::")),
        )
    }

    /// The module-level name of the associated function a two-segment path
    /// names, when this module declares one and no local or import shadows the
    /// type name.
    fn associated_key(&self, path: &[String]) -> Option<String> {
        if path.len() != 2 || self.lookup(&path[0]).is_some() {
            return None;
        }
        let key = path.join("::");
        (self.functions.contains_key(&key) || self.generic_functions.contains_key(&key))
            .then_some(key)
    }

    fn specialize_inherent_candidate(
        &mut self,
        candidate: &ExtensionCandidate,
        receiver: &Ty,
    ) -> Option<ExtensionCandidate> {
        let target = candidate.generic_target.as_ref()?;
        let (Ty::Struct(id, _) | Ty::Enum(id, _)) = receiver else {
            return None;
        };
        let key = self
            .table
            .generic_definition_key(&candidate.module, target)?;
        if self.table.generic_origin(*id).as_deref() != Some(key.as_str()) {
            return None;
        }
        let arguments = self.table.generic_arguments(*id)?;
        if arguments.len() != candidate.generic_parameters.len() {
            return None;
        }
        let mut substitution = HashMap::new();
        let mut const_substitution = HashMap::new();
        for (parameter, argument) in candidate.generic_parameters.iter().zip(arguments) {
            match (&parameter.kind, argument) {
                (GenericParameterKind::Type, ResolvedArgument::Type(ty)) => {
                    substitution.insert(parameter.name.clone(), ty);
                }
                (GenericParameterKind::Const(_), ResolvedArgument::Integer(value)) => {
                    const_substitution.insert(parameter.name.clone(), value);
                }
                _ => return None,
            }
        }
        let type_evidence = self.type_bound_evidence(receiver, candidate.span, false)?;
        let mut type_checker = Checker {
            alloc: self.alloc,
            module: candidate.module.clone(),
            table: Rc::clone(&self.table),
            generic_types: substitution.clone(),
            generic_consts: const_substitution.clone(),
            generic_evidence: type_evidence.clone(),
            imports: Rc::clone(&candidate.declaration_imports),
            ..checker()
        };
        let mut specialized = candidate.clone();
        specialized.target = receiver.clone();
        specialized.generic_target = None;
        let mut methods = MethodTable::with_capacity(candidate.generic_methods.len());
        specialized.substitution = substitution.clone();
        specialized.const_substitution = const_substitution.clone();
        specialized.evidence = type_evidence.clone();
        for method in candidate.generic_methods.iter() {
            if !method.generic_parameters.is_empty() {
                // Specialized per call, once its own parameters are inferred.
                let base_id = candidate.methods.get(&method.name).map(|entry| entry.4)?;
                methods.insert(
                    method.name.clone(),
                    (method.receiver, Vec::new(), Ty::Error, method.span, base_id),
                );
                continue;
            }
            let parameters: Vec<_> = method
                .parameters
                .iter()
                .map(|parameter| FunctionParameter {
                    access: ir_access(parameter.access),
                    reassignable: false,
                    ty: type_checker.type_path(&parameter.ty),
                })
                .collect();
            let result = method
                .result
                .as_ref()
                .map(|ty| type_checker.type_path(ty))
                .unwrap_or(UNIT);
            let base_id = candidate.methods.get(&method.name).map(|entry| entry.4)?;
            methods.insert(
                method.name.clone(),
                (method.receiver, parameters, result, method.span, base_id),
            );
        }
        for error in type_checker.diagnostics {
            self.diagnostics.push(error);
        }
        specialized.methods = Rc::new(methods);
        Some(specialized)
    }

    // Matching checks the signatures, but only a unique, visible call needs
    // a body. Methods with their own parameters use generic_method_call.
    fn request_receiver_method(
        &self,
        candidate: &ExtensionCandidate,
        method: &memobits_syntax::InterfaceMethod,
        base_id: FunctionId,
    ) -> FunctionId {
        let receiver = &candidate.target;
        let evidence_key: Vec<_> = candidate
            .evidence
            .iter()
            .map(|e| (&e.parameter, &e.candidate.identity))
            .collect();
        let identity = format!(
            "{:?}:{}:{receiver:?}:{evidence_key:?}",
            candidate.identity, method.name
        );
        if let Some(registry) = &self.specialization_registry {
            let mut registry = registry.borrow_mut();
            if let Some(id) = registry.method_by_key.get(&identity) {
                *id
            } else {
                let id = FunctionId(registry.next_id);
                registry.next_id += 1;
                registry.method_by_key.insert(identity.clone(), id);
                registry.method_requests.push(GenericMethodSpecialization {
                    identity: candidate.identity.clone(),
                    module: candidate.module.clone(),
                    extension_span: candidate.span,
                    method: method.clone(),
                    target: receiver.clone(),
                    substitution: candidate.substitution.clone(),
                    const_substitution: candidate.const_substitution.clone(),
                    evidence: candidate.evidence.clone(),
                    id,
                    key: identity,
                });
                id
            }
        } else {
            base_id
        }
    }

    fn contains_reference(&self, ty: &Ty, visited: &mut HashSet<u32>) -> bool {
        match ty {
            Ty::Reference { .. } => true,
            Ty::Array(element, _) => self.contains_reference(element, visited),
            Ty::Struct(id, _) | Ty::Tuple(id, _, _) | Ty::Enum(id, _) => {
                if !visited.insert(*id) {
                    return false;
                }
                let info = self.table.info(*id);
                info.fields
                    .iter()
                    .any(|field| self.contains_reference(&field.ty, visited))
                    || info
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|payload| self.contains_reference(payload, visited))
            }
            _ => false,
        }
    }

    fn contains_string_owner(&self, ty: &Ty, visited: &mut HashSet<u32>) -> bool {
        table_owns_heap(&self.table, ty, visited)
    }

    fn contains_function(&self, ty: &Ty, visited: &mut HashSet<u32>) -> bool {
        match ty {
            Ty::Function(..) => true,
            Ty::Array(element, _) => self.contains_function(element, visited),
            Ty::Struct(id, _) | Ty::Tuple(id, _, _) | Ty::Enum(id, _) => {
                if !visited.insert(*id) {
                    return false;
                }
                let info = self.table.info(*id);
                info.fields
                    .iter()
                    .any(|field| self.contains_function(&field.ty, visited))
                    || info
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|payload| self.contains_function(payload, visited))
            }
            _ => false,
        }
    }

    fn tuple_has_unsupported_nested_string_owner(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Tuple(..))
            && self.contains_string_owner(ty, &mut HashSet::new())
            && !memobits_ir::is_tuple_owner(&TyOwnerModel(&self.table), ty)
    }

    /// An owned struct must have a complete transfer plan, regardless
    /// of which field introduces the first live descriptor.
    fn struct_has_unsupported_nested_string_owner(&self, ty: &Ty) -> bool {
        let Ty::Struct(id, _) = ty else {
            return false;
        };
        self.table.info(*id).module != "\0tuple"
            && self.contains_string_owner(ty, &mut HashSet::new())
            && !self.admitted_string_owner_struct(*id)
    }

    /// Shared-rule classification of a nominal struct id (see
    /// `memobits_ir::is_nominal_string_owner`).
    fn admitted_string_owner_struct(&self, id: u32) -> bool {
        memobits_ir::is_nominal_string_owner(&TyOwnerModel(&self.table), id)
    }

    fn error(&mut self, n: u16, span: Span, message: impl Into<String>) {
        self.diagnostics.push(diagnostic(n, span, message));
    }
    /// Keep all diagnostics, but put an unsupported enum comparison before
    /// direct operand temporary errors. Do not move past any independent error.
    fn prioritize_enum_equality_error(&mut self, start: usize, left: &Expr, right: &Expr) {
        let end = self.diagnostics.len();
        if self.diagnostics[start..end - 1].iter().all(|error| {
            error.code.category() == Category::Type
                && error.code.number() == 17
                && (error.span == Some(left.span) || error.span == Some(right.span))
                && error
                    .message
                    .starts_with("enum values must be used as an owned value")
        }) {
            self.diagnostics[start..end].rotate_right(1);
        }
    }
    /// The capture analysis: the body writes (or shares) the place rooted at a
    /// binding. Called wherever the checker accepts a write permission.
    fn note_write(&mut self, origin: usize) {
        if origin & CAPTURE_ORIGIN != 0 {
            self.capture_writes.insert(origin);
        }
    }
    fn check_share_receiver(&mut self, base: &Expr, borrowed: bool) -> bool {
        let borrowed_projection = self.borrowed_projection_root(base);
        if borrowed || borrowed_projection {
            self.error(
                17,
                base.span,
                "cannot call a share method through a borrow reference",
            );
            return false;
        }
        self.note_write_root(base);
        true
    }
    /// A projection through an explicit borrow retains the root's access.
    fn borrowed_projection_root(&self, place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.borrowed_projection_root(base)
            }
            ExprKind::Call { callee, .. } => matches!(&callee.kind,
                ExprKind::Field { name, .. } if name == "borrow"),
            ExprKind::Path(path) if path.len() == 1 => self.lookup(&path[0]).is_some_and(|b| {
                matches!(
                    b.ty,
                    Ty::Reference {
                        access: IrAccess::Borrow,
                        ..
                    }
                )
            }),
            _ => false,
        }
    }
    /// Record a write to the named local at the root of a place expression.
    fn note_write_root(&mut self, place: &Expr) {
        if let Some(path) = place_root(place) {
            if path.len() == 1 {
                if let Some(binding) = self.lookup(&path[0]) {
                    let origin = binding.origin;
                    self.note_write(origin);
                }
            }
        }
    }
    /// Whether a `var fn` value may be called or lent with share access
    /// through this place: the root is a `var` binding or a `share`
    /// parameter, or the place is a temporary. Records the write for the
    /// capture analysis.
    fn place_mutable(&mut self, place: &Expr) -> bool {
        if self.borrowed_projection_root(place) {
            return false;
        }
        match &place.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                let Some(binding) = self.lookup(&path[0]) else {
                    return true;
                };
                let writable = binding.mutable || binding.access == IrAccess::Share;
                let origin = binding.origin;
                if writable {
                    self.note_write(origin);
                }
                writable
            }
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => self.place_mutable(base),
            _ => true,
        }
    }
    /// TE004: a write through a projection chain (`a[i].x`, `l.pts[j]`) needs
    /// the root binding to be a `var` owner or a share reference.
    fn check_place_writable(&mut self, target: &Expr, root: &str, binding: &Binding) {
        let writable = binding.mutable || binding.access == IrAccess::Share;
        if writable {
            self.note_write(binding.origin);
        }
        let aggregate = |ty: &Ty| match ty {
            Ty::Array(..) => Some("an element of immutable array"),
            Ty::List(_) => Some("an element of immutable List"),
            Ty::Box(_) => Some("a value inside an immutable Box"),
            Ty::Struct(..) | Ty::Tuple(..) => Some("a field of immutable struct"),
            _ => None,
        };
        match &binding.ty {
            ty @ (Ty::Array(..)
            | Ty::List(_)
            | Ty::Box(_)
            | Ty::Struct(..)
            | Ty::Tuple(..)
            | Ty::Enum(..))
                if !writable =>
            {
                let what = aggregate(ty).expect("aggregate root");
                self.error(
                    4,
                    target.span,
                    format!("cannot assign to {what} binding '{root}'; declare it with var"),
                );
            }
            Ty::Reference {
                access: IrAccess::Borrow,
                inner,
                ..
            } if matches!(
                inner.as_ref(),
                Ty::Array(..)
                    | Ty::List(_)
                    | Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
            ) =>
            {
                self.error(
                    4,
                    target.span,
                    format!("cannot assign through borrow binding '{root}'"),
                )
            }
            Ty::Reference {
                access: IrAccess::Share,
                inner,
                ..
            } if matches!(
                inner.as_ref(),
                Ty::Array(..)
                    | Ty::List(_)
                    | Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
            ) && !writable =>
            {
                self.error(
                    4,
                    target.span,
                    format!("cannot assign through immutable share binding '{root}'"),
                )
            }
            _ => {}
        }
    }
    fn type_path(&mut self, ty: &Type) -> Ty {
        if ty.path.first().is_some_and(|part| part == "\0enum") {
            return self.inline_enum_type(ty);
        }
        if ty.path.len() >= 2 && self.generic_types.contains_key(&ty.path[0]) {
            return self.associated_projection(ty);
        }
        if ty.path.len() == 1 && ty.arguments.is_empty() {
            if let Some(concrete) = self.generic_types.get(&ty.path[0]) {
                return concrete.clone();
            }
        }
        if ty.path.as_slice() == ["array"] {
            if let [memobits_syntax::TypeArgument::Type(element), memobits_syntax::TypeArgument::Const(length)] =
                ty.arguments.as_slice()
            {
                if let (Some(element), Some(length)) = (
                    self.generic_types.get(&element.path.join("::")),
                    self.generic_consts.get(length),
                ) {
                    return Ty::Array(Box::new(element.clone()), *length);
                }
                if let Some(length) = self.generic_consts.get(length).copied() {
                    let element = self.type_path(element);
                    return Ty::Array(Box::new(element), length);
                }
            }
        }
        let ty = &self.substitute_generic_arguments(ty);
        let resolved = self.report_type_resolution(ty, self.table.resolve_local(&self.module, ty));
        if self.specialization_registry.is_some() {
            self.check_type_bounds(&resolved, ty.span);
        }
        resolved
    }

    fn validate_borrowed_result_source(
        &mut self,
        parameters: &[Parameter],
        result: Option<&Type>,
        source_name: &str,
        span: Span,
    ) {
        let Some(parameter) = parameters
            .iter()
            .find(|parameter| parameter.name == source_name)
        else {
            self.error(
                5,
                span,
                format!("borrowed result source `{source_name}` is not a function parameter"),
            );
            return;
        };
        let source_type = self.type_path(&parameter.ty);
        let source_valid = matches!(
            parameter.access,
            memobits_syntax::Access::Borrow | memobits_syntax::Access::Share
        ) && source_type == Ty::String;
        if !source_valid {
            self.error(
                17,
                parameter.span,
                format!(
                    "borrowed result source `{source_name}` must be a `borrow string` or `share string` parameter"
                ),
            );
        }

        let result_valid = result
            .map(|result| self.type_path(result))
            .is_some_and(|result| self.table.borrowed_string_option_count(&result) > 0);
        if !result_valid {
            self.error(
                17,
                span,
                "a borrowed String result source requires an Option chain ending in `(borrow string)?`",
            );
        }
    }

    fn is_borrow_string_option(&self, ty: &Ty) -> bool {
        self.table.borrowed_string_option_depth(ty).is_some()
    }

    /// Checks the `where` bounds of the generic types a declared type names.
    fn validate_declared_type(&mut self, ty: &Type) {
        if let Ok(resolved) = self.table.resolve(&self.module, ty) {
            self.check_type_bounds(&resolved, ty.span);
        }
    }

    fn type_mentions_generic_param(ty: &Type, generic_params: &HashSet<&str>) -> bool {
        if ty
            .path
            .first()
            .is_some_and(|first| generic_params.contains(first.as_str()))
        {
            return true;
        }
        ty.arguments.iter().any(|arg| match arg {
            memobits_syntax::TypeArgument::Type(inner) => {
                Self::type_mentions_generic_param(inner, generic_params)
            }
            memobits_syntax::TypeArgument::TupleField { ty: inner, .. } => {
                Self::type_mentions_generic_param(inner, generic_params)
            }
            memobits_syntax::TypeArgument::Reference { referent, .. } => {
                Self::type_mentions_generic_param(referent, generic_params)
            }
            memobits_syntax::TypeArgument::Const(name) => generic_params.contains(name.as_str()),
            memobits_syntax::TypeArgument::Integer(_) => false,
        })
    }

    /// Validates concrete generic instantiations inside a declared type while
    /// skipping subtrees that mention in-scope generic parameters.
    fn validate_declared_type_in_scope(&mut self, ty: &Type, generic_params: &HashSet<&str>) {
        if !Self::type_mentions_generic_param(ty, generic_params) {
            self.validate_declared_type(ty);
            return;
        }
        for arg in &ty.arguments {
            match arg {
                memobits_syntax::TypeArgument::Type(inner) => {
                    self.validate_declared_type_in_scope(inner, generic_params);
                }
                memobits_syntax::TypeArgument::TupleField { ty: inner, .. } => {
                    self.validate_declared_type_in_scope(inner, generic_params);
                }
                memobits_syntax::TypeArgument::Reference { referent, .. } => {
                    self.validate_declared_type_in_scope(referent, generic_params);
                }
                memobits_syntax::TypeArgument::Const(_)
                | memobits_syntax::TypeArgument::Integer(_) => {}
            }
        }
    }
    /// Splices the active generic substitution into the arguments of a written
    /// nominal type, so `Pair<Wrap<T>>` inside a specialized body names the
    /// concrete instance.
    fn substitute_generic_arguments(&self, ty: &Type) -> Type {
        if ty.arguments.is_empty()
            || (self.generic_types.is_empty() && self.generic_consts.is_empty())
        {
            return ty.clone();
        }
        self.table
            .substitute_generic_arguments(ty, &self.generic_types, &self.generic_consts)
    }
    fn inline_enum_type(&mut self, ty: &Type) -> Ty {
        if ty.path.len() < 2 {
            self.error(2, ty.span, "anonymous enum types need at least one variant");
            return Ty::Error;
        }
        let mut seen = HashSet::new();
        let mut payload_specs = HashMap::new();
        for argument in &ty.arguments {
            let memobits_syntax::TypeArgument::TupleField {
                label: Some(variant),
                ty: payload,
            } = argument
            else {
                self.error(
                    2,
                    ty.span,
                    "anonymous enum payloads must be associated with a variant name",
                );
                return Ty::Error;
            };
            if payload_specs
                .insert(variant.as_str(), payload.as_ref())
                .is_some()
            {
                self.error(
                    2,
                    ty.span,
                    format!("anonymous enum variant '{variant}' has duplicate payload metadata"),
                );
                return Ty::Error;
            }
        }

        let mut variants = Vec::with_capacity(ty.path.len() - 1);
        for variant in &ty.path[1..] {
            if !seen.insert(variant) {
                self.error(
                    2,
                    ty.span,
                    format!("anonymous enum variant '{variant}' is declared more than once"),
                );
                return Ty::Error;
            }
            let mut payload_types = Vec::new();
            if let Some(payload) = payload_specs.remove(variant.as_str()) {
                if payload.path.as_slice() != ["\0tuple"] || payload.arguments.is_empty() {
                    self.error(
                        2,
                        payload.span,
                        format!("invalid payload list for anonymous enum variant '{variant}'"),
                    );
                    return Ty::Error;
                }
                for argument in &payload.arguments {
                    let memobits_syntax::TypeArgument::Type(payload_ty) = argument else {
                        self.error(
                            17,
                            payload.span,
                            "anonymous enum payloads require owned value types",
                        );
                        return Ty::Error;
                    };
                    let resolved = self.type_path(payload_ty);
                    if resolved == Ty::Error {
                        return Ty::Error;
                    }
                    if self.contains_reference(&resolved, &mut HashSet::new()) {
                        self.error(
                            17,
                            payload_ty.span,
                            "anonymous enum payloads cannot contain references in this slice; reference type arguments require embedded-loan tracking",
                        );
                        return Ty::Error;
                    }
                    payload_types.push(resolved);
                }
            }
            variants.push(VariantInfo {
                name: variant.clone(),
                payload: payload_types,
            });
        }
        if !payload_specs.is_empty() {
            self.error(
                2,
                ty.span,
                "anonymous enum payload metadata names an undeclared variant",
            );
            return Ty::Error;
        }
        self.table.instantiate_anonymous_enum(&variants, ty.span)
    }
    fn cast_u8_to_u32(&mut self, source: Ty, span: Span) -> Ty {
        if read_type(source) == U8 {
            U32
        } else {
            self.error(7, span, "this cast requires a u8 value and the target u32");
            Ty::Error
        }
    }
    fn report_type_resolution(
        &mut self,
        ty: &Type,
        resolved: Result<Ty, typetable::TypeFailure>,
    ) -> Ty {
        match resolved {
            Ok(resolved) => resolved,
            Err(failure) => {
                // A failure inside an alias target is reported at the alias.
                if failure.span.source == ty.span.source
                    && failure.span.start >= ty.span.start
                    && failure.span.end <= ty.span.end
                {
                    self.error(failure.code, failure.span, failure.message);
                }
                Ty::Error
            }
        }
    }
    fn check_range_step(&mut self, step: Option<&Expr>, ty: &Ty) {
        if let Some(step) = step {
            let actual = read_type(self.expr(step, Some(ty)));
            self.ensure(&actual, ty, step.span);
            if constant_index(step).is_some_and(|n| n <= 0) {
                self.error(8, step.span, "range step must be positive");
            }
        }
    }
    /// Type of a range loop's bounds: both bounds share one integer type; an
    /// untyped literal bound takes the other bound's type.
    fn range_bounds_type(&mut self, start: &Expr, end: &Expr, hint: Option<&Ty>) -> Ty {
        let (start_ty, end_ty) = if untyped_range_literal(start) && !untyped_range_literal(end) {
            let end_ty = read_type(self.expr(end, hint));
            let start_ty = read_type(self.expr(start, Some(&end_ty)));
            (start_ty, end_ty)
        } else {
            let start_ty = read_type(self.expr(start, hint));
            let end_ty = read_type(self.expr(end, Some(&start_ty)));
            (start_ty, end_ty)
        };
        if matches!(start_ty, Ty::Error | Ty::Never) || matches!(end_ty, Ty::Error | Ty::Never) {
            return Ty::Error;
        }
        for (ty, bound) in [(&start_ty, start), (&end_ty, end)] {
            if !integer(ty) {
                self.error(
                    17,
                    bound.span,
                    format!("range bounds must be integers, found {}", name(ty)),
                );
                return Ty::Error;
            }
        }
        if start_ty != end_ty {
            self.ensure(&end_ty, &start_ty, end.span);
            return Ty::Error;
        }
        start_ty
    }
    fn ensure(&mut self, actual: &Ty, expected: &Ty, span: Span) {
        // A primitive or payload-free enum read through a reference is copied implicitly.
        if let Ty::Reference { inner, .. } = actual {
            let copy_through_ref = matches!(inner.as_ref(), Ty::Primitive(_))
                || matches!(inner.as_ref(), Ty::Enum(id, _) if self.is_payload_free_enum(*id));
            if copy_through_ref && matches!(expected, Ty::Primitive(_) | Ty::Enum(..)) {
                return self.ensure(inner, expected, span);
            }
        }
        if matches!(actual, Ty::Reference { .. })
            && !matches!(expected, Ty::Reference { .. } | Ty::Error)
        {
            self.error(
                17,
                span,
                "reference values cannot escape into an owned value or return",
            );
        }
        if !compatible(actual, expected) {
            let mut diagnostic = diagnostic(
                2,
                span,
                format!("expected {}, found {}", name(expected), name(actual)),
            );
            if name(expected) == name(actual) {
                let nominal_ids = match (expected, actual) {
                    (Ty::Struct(expected, _), Ty::Struct(actual, _))
                    | (Ty::Enum(expected, _), Ty::Enum(actual, _)) => Some((*expected, *actual)),
                    _ => None,
                };
                if let Some((expected_id, actual_id)) = nominal_ids.filter(|(a, b)| a != b) {
                    let expected_module = self.table.info(expected_id).module;
                    let actual_module = self.table.info(actual_id).module;
                    if self.table.range(expected_id).is_some()
                        != self.table.range(actual_id).is_some()
                    {
                        diagnostic.help = Some("a declared type shadows the built-in range type. Range expressions construct the built-in type".into());
                    }
                    let expected_core = memobits_core::library::lookup(&expected_module);
                    let actual_core = memobits_core::library::lookup(&actual_module);
                    if expected_module != actual_module
                        && (expected_core.is_some() || actual_core.is_some())
                    {
                        let expected_module =
                            expected_core.map_or(expected_module.as_str(), |m| m.label);
                        let actual_module = actual_core.map_or(actual_module.as_str(), |m| m.label);
                        diagnostic.help = Some(format!(
                            "these nominal types share the same displayed name but come from different modules: expected `{expected_module}`, found `{actual_module}`; use one type source consistently"
                        ));
                    }
                }
            }
            if matches!(
                (actual, expected),
                (Ty::Function(_, _, true, _), Ty::Function(_, _, false, _))
            ) {
                diagnostic.help = Some(
                    "note: a `var fn(...)` value may change its environment, so it cannot be used as a `fn(...)`; a `fn(...)` converts to `var fn(...)`, not the reverse".into(),
                );
            }
            self.diagnostics.push(diagnostic);
        }
    }
    fn register_local(
        &mut self,
        name: &str,
        ty: &Ty,
        mutable: bool,
        access: IrAccess,
        span: Span,
        node_addr: usize,
    ) -> Option<LocalId> {
        let original = ty;
        let ty = ir_type(ty)?;
        let access = match &ty {
            IrType::Reference { inner, .. } => ir_parameter_access(access, inner, false),
            _ => access,
        };
        let facts = self.facts.as_mut()?;
        let id = LocalId(facts.locals.len() as u32);
        facts.locals.push(LocalFact {
            id,
            name: name.to_string(),
            ty,
            access,
            mutable,
            share_function: matches!(
                original,
                Ty::Reference { access: IrAccess::Share, inner, .. } if matches!(**inner, Ty::Function(..))
            ),
            span,
            node_addr,
        });
        Some(id)
    }
    fn lookup(&self, key: &str) -> Option<&Binding> {
        if let Some(binding) = self.scopes.iter().rev().find_map(|scope| scope.get(key)) {
            if binding.origin & CAPTURE_ORIGIN != 0 {
                // The capture analysis sees every enclosing name as a hidden
                // parameter; a lookup is a use.
                let mut captured = self.captured.borrow_mut();
                if !captured.iter().any(|(name, _)| name == key) {
                    captured.push((key.to_owned(), 0));
                }
            }
            return Some(binding);
        }
        // A name of an enclosing function is found (so it has a type) and
        // remembered: the anonymous function that used it is a capture.
        let (index, binding) = self
            .outer_scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, scope)| scope.get(key).map(|binding| (index, binding)))?;
        let mut captured = self.captured.borrow_mut();
        if !captured.iter().any(|(name, _)| name == key) {
            captured.push((key.to_owned(), index));
        }
        Some(binding)
    }
    /// `let P { x, y: alias } := value;`. The whole value is consumed; each
    /// field binds a new owned local of the field's type.
    fn destructure(
        &mut self,
        statement: &Statement,
        mutable: bool,
        path: &[String],
        fields: &[FieldPattern],
        value: &Expr,
    ) {
        let pattern_type = Type {
            span: statement.span,
            path: path.to_vec(),
            arguments: Vec::new(),
        };
        self.allow_array_value(value);
        // A whole-record pattern names the declaration. Its arguments come
        // from the owned value, never from matching field names or layout.
        let generic = self
            .table
            .generic_definition_key(&self.module, &pattern_type)
            .filter(|_| path.len() != 1 || !self.generic_types.contains_key(&path[0]));
        let (target, inferred) = if let Some(key) = generic {
            let inferred = self.expr(value, None);
            let target = match &inferred {
                Ty::Struct(id, _) if self.table.generic_origin(*id).as_ref() == Some(&key) => {
                    inferred.clone()
                }
                Ty::Error | Ty::Reference { .. } => Ty::Error,
                other => {
                    self.error(
                        2,
                        value.span,
                        format!(
                            "expected an instance of '{}' in pattern, found '{}'",
                            path.join("::"),
                            name(other)
                        ),
                    );
                    Ty::Error
                }
            };
            (target, inferred)
        } else {
            let target = self.type_path(&pattern_type);
            let inferred = self.expr(value, Some(&target));
            (target, inferred)
        };
        let table = Rc::clone(&self.table);
        let info_storage = match &target {
            Ty::Struct(id, _) | Ty::Tuple(id, _, _) => Some(table.info(*id)),
            Ty::Error => None,
            other => {
                self.error(
                    23,
                    statement.span,
                    format!("'{}' is not a struct type", name(other)),
                );
                None
            }
        };
        let info = info_storage.as_ref();
        self.reject_extraction(value, &inferred);
        if matches!(inferred, Ty::Reference { .. }) {
            self.error(
                2,
                value.span,
                "cannot destructure a reference; destructuring consumes an owned struct value",
            );
        } else {
            self.ensure(&inferred, &target, value.span);
        }
        let mut seen: Vec<&str> = Vec::new();
        let mut bound: Vec<&str> = Vec::new();
        let mut bindings = Vec::new();
        for pattern in fields {
            let declared =
                info.and_then(|info| info.fields.iter().find(|field| field.name == pattern.field));
            if let Some(info) = info {
                if declared.is_none() {
                    self.error(
                        23,
                        pattern.span,
                        format!("struct '{}' has no field '{}'", info.name, pattern.field),
                    );
                }
            }
            if seen.contains(&pattern.field.as_str()) {
                self.error(
                    23,
                    pattern.span,
                    format!(
                        "field '{}' is named more than once in the pattern",
                        pattern.field
                    ),
                );
            }
            if bound.contains(&pattern.binding.as_str()) {
                self.error(
                    23,
                    pattern.span,
                    format!(
                        "binding '{}' is introduced more than once in the pattern",
                        pattern.binding
                    ),
                );
            }
            seen.push(&pattern.field);
            bound.push(&pattern.binding);
            let ty = declared.map_or(Ty::Error, |field| field.ty.clone());
            bindings.push((pattern, ty));
        }
        if let Some(info) = info {
            let missing: Vec<&str> = info
                .fields
                .iter()
                .filter(|field| !seen.contains(&field.name.as_str()))
                .map(|field| field.name.as_str())
                .collect();
            if !missing.is_empty() {
                self.error(
                    23,
                    statement.span,
                    format!(
                        "destructuring of '{}' must name every field; missing: {}",
                        info.name,
                        missing.join(", ")
                    ),
                );
            }
            self.check_field_visibility(info, "destructure", statement.span);
        }
        // The bindings start after the initialiser, like `let`.
        for (pattern, ty) in bindings {
            let addr = pattern as *const FieldPattern as usize;
            let id = self.register_local(
                &pattern.binding,
                &ty,
                mutable,
                IrAccess::Owned,
                pattern.span,
                addr,
            );
            self.scopes.last_mut().unwrap().insert(
                pattern.binding.clone(),
                Binding {
                    closure: None,
                    ty,
                    mutable,
                    access: IrAccess::Owned,
                    id,
                    origin: addr,
                },
            );
        }
    }
    fn destructure_tuple(
        &mut self,
        statement: &Statement,
        mutable: bool,
        elements: &[TupleBinding],
        value: &Expr,
    ) {
        self.allow_array_value(value);
        let inferred = self.expr(value, None);
        self.reject_extraction(value, &inferred);
        let table = Rc::clone(&self.table);
        let fields = match &inferred {
            Ty::Tuple(id, _, _) => Some(table.info(*id).fields),
            Ty::Error => None,
            Ty::Reference { .. } => {
                self.error(
                    2,
                    value.span,
                    "cannot destructure a reference; destructuring consumes an owned tuple value",
                );
                None
            }
            other => {
                self.error(
                    23,
                    statement.span,
                    format!("'{}' is not a tuple type", name(other)),
                );
                None
            }
        };
        if fields.is_some() {
            // Temporary owned results are staged in a hidden local by lowering;
            // a reference result was rejected above.
            let owned_result = matches!(
                value.kind,
                ExprKind::Call { .. }
                    | ExprKind::Propagate(_)
                    | ExprKind::Match { .. }
                    | ExprKind::If { .. }
                    | ExprKind::Block(_)
                    | ExprKind::Tuple(_)
            );
            if self.contains_string_owner(&inferred, &mut HashSet::new())
                && !owned_result
                && !matches!(&value.kind, ExprKind::Path(path)
                    if path.len() == 1
                        && self.lookup(&path[0]).is_some_and(|binding|
                            binding.access == IrAccess::Owned
                                && matches!(&binding.ty, Ty::Tuple(..))))
            {
                self.error(
                    17,
                    value.span,
                    "heap-owning tuple destructuring requires a named owned tuple local or a temporary owned tuple (call, try, if, match, block or tuple literal)",
                );
            }
            if self.tuple_has_unsupported_nested_string_owner(&inferred) {
                self.error(
                    17,
                    statement.span,
                    "tuple destructuring cannot move an unsupported heap-owning field",
                );
            }
            self.bind_tuple_patterns(
                elements,
                &inferred,
                mutable,
                statement.span,
                &mut HashSet::new(),
            );
        }
    }
    fn bind_tuple_patterns(
        &mut self,
        elements: &[TupleBinding],
        tuple_ty: &Ty,
        mutable: bool,
        span: Span,
        seen: &mut HashSet<String>,
    ) {
        let Ty::Tuple(id, _, _) = tuple_ty else {
            self.error(
                23,
                span,
                format!("nested tuple pattern cannot match '{}'", name(tuple_ty)),
            );
            return;
        };
        let table = Rc::clone(&self.table);
        let fields = table.info(*id).fields;
        if elements.len() != fields.len() {
            self.error(
                23,
                span,
                format!(
                    "tuple destructuring expects {} bindings, found {}",
                    fields.len(),
                    elements.len()
                ),
            );
        }
        for (index, element) in elements.iter().enumerate() {
            let ty = fields
                .get(index)
                .map_or(Ty::Error, |field| field.ty.clone());
            let addr = element as *const TupleBinding as usize;
            // Node addresses identify syntax only within this check. Names enter
            // persisted IR and must be stable across independent parses.
            let slot = self.facts.as_ref().map_or(0, |facts| facts.locals.len());
            if let Some(nested) = &element.nested {
                let local_name = format!("__tuple_pattern_{slot}");
                self.register_local(
                    &local_name,
                    &ty,
                    mutable,
                    IrAccess::Owned,
                    element.span,
                    addr,
                );
                self.bind_tuple_patterns(nested, &ty, mutable, element.span, seen);
                continue;
            }
            if element.binding == "_" {
                let local_name = format!("__tuple_discard_{slot}");
                self.register_local(
                    &local_name,
                    &ty,
                    mutable,
                    IrAccess::Owned,
                    element.span,
                    addr,
                );
                continue;
            }
            if !seen.insert(element.binding.clone()) {
                self.error(
                    23,
                    element.span,
                    format!(
                        "binding '{}' is introduced more than once in the tuple pattern",
                        element.binding
                    ),
                );
            }
            let id = self.register_local(
                &element.binding,
                &ty,
                mutable,
                IrAccess::Owned,
                element.span,
                addr,
            );
            self.scopes.last_mut().unwrap().insert(
                element.binding.clone(),
                Binding {
                    closure: None,
                    ty,
                    mutable,
                    access: IrAccess::Owned,
                    id,
                    origin: addr,
                },
            );
        }
    }
    fn block(&mut self, block: &Block, expected: Option<&Ty>) -> (Ty, bool) {
        self.block_with_options(block, expected, false)
    }

    fn block_with_options(
        &mut self,
        block: &Block,
        expected: Option<&Ty>,
        allow_unit_tail: bool,
    ) -> (Ty, bool) {
        self.scopes.push(HashMap::new());
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Binding {
                    mutable,
                    name,
                    annotation,
                    value,
                } => {
                    let annotation = if name == memobits_syntax::LIST_BUILDER {
                        expected.cloned()
                    } else {
                        annotation.as_ref().map(|ty| self.type_path(ty))
                    };
                    self.allow_array_value(value);
                    let previous = self.concat_destination;
                    self.concat_destination = Some(value as *const Expr as usize);
                    if matches!(value.kind, ExprKind::Function(_))
                        && !*mutable
                        && !matches!(annotation, Some(Ty::Function(..)))
                    {
                        self.closure_context = Some(ClosureContext::Binding);
                    }
                    let inferred = self.expr(value, annotation.as_ref());
                    self.closure_context = None;
                    self.concat_destination = previous;
                    self.reject_extraction(value, &inferred);
                    if let Some(ann) = &annotation {
                        self.ensure(&inferred, ann, value.span);
                    }
                    let closure = self
                        .closure_exprs
                        .get(&(value as *const Expr as usize))
                        .copied()
                        .filter(|_| matches!(value.kind, ExprKind::Function(_)));
                    let ty = annotation.unwrap_or(inferred);
                    if *mutable && self.table.is_borrow_option(&ty) {
                        self.error(
                            17,
                            statement.span,
                            "(borrow T)? requires an immutable local binding",
                        );
                    }
                    let id = self.register_local(
                        name,
                        &ty,
                        *mutable,
                        IrAccess::Owned,
                        statement.span,
                        statement as *const _ as usize,
                    );
                    self.scopes.last_mut().unwrap().insert(
                        name.clone(),
                        Binding {
                            closure,
                            ty,
                            mutable: *mutable,
                            access: IrAccess::Owned,
                            id,
                            origin: statement as *const _ as usize,
                        },
                    );
                }
                StatementKind::Destructure {
                    mutable,
                    path,
                    fields,
                    value,
                } => self.destructure(statement, *mutable, path, fields, value),
                StatementKind::TupleDestructure {
                    mutable,
                    elements,
                    value,
                } => self.destructure_tuple(statement, *mutable, elements, value),
                StatementKind::Assign {
                    target,
                    operator,
                    value,
                } => {
                    let target_ty = match &target.kind {
                        ExprKind::Path(path) if path.len() == 1 => {
                            match self.lookup(&path[0]).cloned() {
                                Some(binding) => {
                                    self.allow_array_value(target);
                                    self.expr(target, None);
                                    match &binding.ty {
                                        Ty::Reference {
                                            access: IrAccess::Share,
                                            inner,
                                            ..
                                        } if binding.mutable
                                            || binding.access == IrAccess::Share =>
                                        {
                                            self.note_write(binding.origin);
                                            inner.as_ref().clone()
                                        }
                                        Ty::Reference {
                                            access: IrAccess::Share,
                                            inner,
                                            ..
                                        } => {
                                            self.error(
                                                4,
                                                target.span,
                                                format!(
                                                    "cannot mutate through immutable share binding '{}'",
                                                    path[0]
                                                ),
                                            );
                                            inner.as_ref().clone()
                                        }
                                        Ty::Reference {
                                            access: IrAccess::Borrow,
                                            inner,
                                            ..
                                        } => {
                                            self.error(
                                                4,
                                                target.span,
                                                format!(
                                                    "cannot mutate through borrow binding '{}'",
                                                    path[0]
                                                ),
                                            );
                                            inner.as_ref().clone()
                                        }
                                        _ if binding.access == IrAccess::Share => {
                                            self.note_write(binding.origin);
                                            binding.ty
                                        }
                                        _ if !binding.mutable => {
                                            self.error(
                                                4,
                                                target.span,
                                                format!(
                                                    "cannot assign to immutable binding '{}'",
                                                    path[0]
                                                ),
                                            );
                                            binding.ty
                                        }
                                        _ => binding.ty,
                                    }
                                }
                                None if self.generic_consts.contains_key(&path[0]) => {
                                    self.error(
                                        4,
                                        target.span,
                                        format!(
                                            "cannot assign to const generic parameter '{}'",
                                            path[0]
                                        ),
                                    );
                                    Ty::Error
                                }
                                None => {
                                    self.error(
                                        5,
                                        target.span,
                                        format!("unknown local binding '{}'", path[0]),
                                    );
                                    Ty::Error
                                }
                            }
                        }
                        ExprKind::Index { .. } | ExprKind::Field { .. } => {
                            // Reads the place (privacy, existence, bounds of constant
                            // indices) and yields its type.
                            let place = self.expr(target, None);
                            match place_root(target) {
                                Some(path) if path.len() == 1 => {
                                    if let Some(binding) = self.lookup(&path[0]).cloned() {
                                        self.check_place_writable(target, &path[0], &binding);
                                    }
                                }
                                _ => self.error(
                                    6,
                                    target.span,
                                    "assignment through an element or field requires a place rooted at a named local array or struct",
                                ),
                            }
                            place
                        }
                        _ => {
                            self.expr(target, None);
                            self.error(6, target.span, "assignment target must be a local binding");
                            Ty::Error
                        }
                    };
                    if operator == "??=" {
                        let inner = self.option_inner_type(
                            &target_ty,
                            target.span,
                            "`??=` requires a mutable optional target",
                        );
                        self.allow_array_value(value);
                        let actual = self.expr(value, inner.as_ref());
                        self.reject_extraction(value, &actual);
                        if let Some(inner) = inner {
                            self.ensure(&actual, &inner, value.span);
                        }
                        continue;
                    }
                    if operator == "=" {
                        if let ExprKind::Path(path) = &target.kind {
                            if path.len() == 1 {
                                if let Some(binding) = self.lookup(&path[0]).cloned() {
                                    if matches!(&binding.ty,
                                        Ty::Reference { access: IrAccess::Share, inner, .. }
                                            if matches!(**inner, Ty::Function(..)))
                                        && self.parameter_origins.contains(&binding.origin)
                                    {
                                        if let (Some(local), Some(facts)) =
                                            (binding.id, self.facts.as_mut())
                                        {
                                            let position = local.0 as usize;
                                            let function_name = facts.source_name.clone();
                                            if let Some(parameter) =
                                                facts.signature.parameters.get_mut(position)
                                            {
                                                parameter.access = IrAccess::Share;
                                            }
                                            if let Some(local) = facts.locals.get_mut(position) {
                                                if let IrType::Reference { access, .. } =
                                                    &mut local.ty
                                                {
                                                    *access = IrAccess::Share;
                                                }
                                            }
                                            if let Some(Ty::Function(parameters, _, _, _)) =
                                                Rc::make_mut(&mut self.functions)
                                                    .get_mut(&function_name)
                                            {
                                                if let Some(parameter) =
                                                    parameters.get_mut(position)
                                                {
                                                    parameter.reassignable = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.allow_array_value(value);
                    }
                    let previous = self.concat_destination;
                    let previous_share_field = self.share_field_assignment;
                    let share_field_target = match &target.kind {
                        ExprKind::Field { base, .. } if target_ty == Ty::String => {
                            matches!(&base.kind, ExprKind::Path(path) if path.len() == 1
                            && self.scopes.iter().rev()
                                .find_map(|scope| scope.get(&path[0]))
                                .is_some_and(|binding| {
                                    self.parameter_origins.contains(&binding.origin)
                                        && binding.access == IrAccess::Share
                                        && matches!(read_type(binding.ty.clone()), Ty::Struct(..) | Ty::Tuple(..))
                                }))
                        }
                        _ => false,
                    };
                    let concat_target = match &target.kind {
                        ExprKind::Path(path) if path.len() == 1 => {
                            self.lookup(&path[0]).is_some_and(|binding| {
                                (binding.mutable && binding.ty == Ty::String)
                                    || (binding.access == IrAccess::Share
                                        && target_ty == Ty::String)
                            })
                        }
                        ExprKind::Field { base, .. } if target_ty == Ty::String => {
                            matches!(&base.kind, ExprKind::Path(path) if path.len() == 1
                            && self.scopes.iter().rev()
                                .find_map(|scope| scope.get(&path[0]))
                                .is_some_and(|binding| {
                                    matches!(read_type(binding.ty.clone()), Ty::Struct(..) | Ty::Tuple(..))
                                        && ((binding.mutable
                                            && binding.access == IrAccess::Owned)
                                            || (binding.access == IrAccess::Share
                                                && self.parameter_origins.contains(&binding.origin)))
                                }))
                        }
                        ExprKind::Index { .. } => target_ty == Ty::String,
                        _ => false,
                    };
                    if operator == "=" && concat_target {
                        self.concat_destination = Some(value as *const Expr as usize);
                        self.share_field_assignment = share_field_target;
                    }
                    if matches!(
                        operator.as_str(),
                        "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                    ) && matches!(target_ty, Ty::Struct(..) | Ty::Enum(..))
                    {
                        self.allow_array_value(value);
                    }
                    let rhs_expected = if matches!(target_ty, Ty::Struct(..) | Ty::Enum(..)) {
                        if let Some(op_iface) = compound_assign_overload(operator.as_str()) {
                            let interface_name = op_iface.interface;
                            let method_name = op_iface.method;
                            let interface = qualified_interface(
                                &self.module,
                                &self.imports,
                                &Type {
                                    span: statement.span,
                                    path: vec!["core".into(), "ops".into(), interface_name.into()],
                                    arguments: Vec::new(),
                                },
                            );
                            self.generic_evidence
                                .iter()
                                .find(|evidence| {
                                    evidence.interface == interface
                                        && evidence.candidate.target == target_ty
                                        && evidence.candidate.methods.contains_key(method_name)
                                })
                                .map(|evidence| &evidence.candidate)
                                .or_else(|| {
                                    self.extension_candidates.iter().find(|c| {
                                        c.interface.as_deref() == Some(interface.as_str())
                                            && c.target == target_ty
                                            && c.methods.contains_key(method_name)
                                            && c.visible
                                            && (c.local || c.public_methods.contains(method_name))
                                    })
                                })
                                .and_then(|candidate| candidate.associated_types.get("Rhs"))
                                .cloned()
                                .unwrap_or_else(|| target_ty.clone())
                        } else {
                            target_ty.clone()
                        }
                    } else if matches!(operator.as_str(), "<<=" | ">>=") {
                        U32
                    } else {
                        target_ty.clone()
                    };
                    let value_ty = self.expr(value, Some(&rhs_expected));
                    self.concat_destination = previous;
                    self.share_field_assignment = previous_share_field;
                    if operator == "=" {
                        self.reject_extraction(value, &value_ty);
                    }
                    if matches!(value_ty, Ty::Reference { .. }) {
                        self.error(
                            17,
                            value.span,
                            "reference handle rebinding is not supported",
                        );
                    }
                    if operator == "=" {
                        self.ensure(&value_ty, &target_ty, value.span);
                    } else {
                        if matches!(target_ty, Ty::Struct(..) | Ty::Enum(..))
                            && compound_assign_overload(operator.as_str()).is_some()
                        {
                            let op_iface = compound_assign_overload(operator.as_str()).unwrap();
                            let interface_name = op_iface.interface;
                            let method_name = op_iface.method;
                            let interface = qualified_interface(
                                &self.module,
                                &self.imports,
                                &Type {
                                    span: statement.span,
                                    path: vec!["core".into(), "ops".into(), interface_name.into()],
                                    arguments: Vec::new(),
                                },
                            );
                            let matching = self
                                .generic_evidence
                                .iter()
                                .find(|evidence| {
                                    evidence.interface == interface
                                        && evidence.candidate.target == target_ty
                                        && evidence.candidate.methods.contains_key(method_name)
                                })
                                .map(|evidence| vec![evidence.candidate.clone()])
                                .unwrap_or_else(|| {
                                    self.extension_candidates
                                        .iter()
                                        .filter(|c| {
                                            c.interface.as_deref() == Some(interface.as_str())
                                                && c.target == target_ty
                                                && c.methods.contains_key(method_name)
                                        })
                                        .cloned()
                                        .collect::<Vec<_>>()
                                });
                            let applicable = matching
                                .iter()
                                .filter(|c| {
                                    c.visible && (c.local || c.public_methods.contains(method_name))
                                })
                                .cloned()
                                .collect::<Vec<_>>();
                            if applicable.len() > 1 {
                                self.error(
                                    7,
                                    statement.span,
                                    format!(
                                        "ambiguous {interface_name} implementation for `{operator}`"
                                    ),
                                );
                            } else if let Some(candidate) = applicable.first() {
                                let (receiver_access, parameters, result, _, function) =
                                    candidate.methods[method_name].clone();
                                if receiver_access != Access::Share
                                    || parameters.len() != 1
                                    || parameters[0].access != IrAccess::Owned
                                    || (parameters[0].ty != value_ty && value_ty != Ty::Never)
                                    || result != UNIT
                                {
                                    self.error(7, statement.span, format!("{interface_name} requires a share receiver, an owned matching Rhs, and Unit result"));
                                } else if let Some(facts) = self.facts.as_mut() {
                                    let Some(expression) = facts
                                        .expressions
                                        .iter()
                                        .find(|fact| {
                                            fact.node_addr == target as *const Expr as usize
                                        })
                                        .map(|fact| fact.id)
                                    else {
                                        continue;
                                    };
                                    if let Some(IrType::Function(signature)) =
                                        ir_scalar_function(&Ty::Function(
                                            vec![
                                                FunctionParameter {
                                                    access: IrAccess::Share,
                                                    reassignable: false,
                                                    ty: target_ty.clone(),
                                                },
                                                parameters[0].clone(),
                                            ],
                                            Box::new(UNIT.clone()),
                                            false,
                                            None,
                                        ))
                                    {
                                        facts.selected_assignments.push(SelectedCall {
                                            expression,
                                            function,
                                            receiver_access,
                                            signature,
                                        });
                                    } else {
                                        self.error(7, statement.span, format!("{interface_name} signature cannot be represented by the current IR"));
                                    }
                                }
                            } else {
                                self.error(
                                    7,
                                    statement.span,
                                    if matching.is_empty() {
                                        format!("no visible {interface_name} implementation for this target type")
                                    } else {
                                        format!("matching {interface_name} implementation is private or inactive")
                                    },
                                );
                            }
                        } else {
                            let bitwise =
                                matches!(operator.as_str(), "&=" | "|=" | "^=" | "<<=" | ">>=");
                            let shifting = matches!(operator.as_str(), "<<=" | ">>=");
                            if bitwise && !integer(&target_ty) && target_ty != Ty::Error {
                                self.error(
                                    7,
                                    target.span,
                                    "bitwise compound assignment requires an integer binding",
                                );
                            } else if !bitwise && !numeric(&target_ty) {
                                self.error(
                                    7,
                                    target.span,
                                    "compound assignment requires a numeric binding",
                                );
                            }
                            if shifting {
                                if let Some(kind) = target_name(&target_ty)
                                    .and_then(memobits_syntax::numeric::IntKind::from_name)
                                {
                                    if crate::constants::shift_assignment_count_out_of_range(
                                        value, kind.bits,
                                    ) {
                                        self.diagnostics.push(
                                            crate::constants::shift_assignment_count_error(
                                                value.span, kind,
                                            ),
                                        );
                                    }
                                }
                                self.ensure(&value_ty, &U32, value.span);
                            } else {
                                self.ensure(&value_ty, &target_ty, value.span);
                            }
                            if operator == "%=" && !integer(&target_ty) {
                                self.error(7, statement.span, "remainder requires integers");
                            }
                        }
                    }
                }
                StatementKind::Expression(expr) => {
                    let previous = self.concat_destination;
                    self.concat_destination = Some(expr as *const Expr as usize);
                    let ty = self.expr(expr, None);
                    self.concat_destination = previous;
                    if matches!(
                        ty,
                        Ty::String | Ty::Array(..) | Ty::Struct(..) | Ty::Tuple(..) | Ty::Enum(..)
                    ) {
                        self.reject_extraction(expr, &ty);
                    }
                }
                StatementKind::Return(value) => {
                    if value.is_none() && self.result_has_default {
                        continue;
                    }
                    if let Some(value) = value {
                        self.allow_array_value(value);
                    }
                    let actual = value
                        .as_ref()
                        .map(|e| self.expr(e, Some(&self.result.clone())))
                        .unwrap_or(UNIT.clone());
                    if let Some(value) = value {
                        self.reject_extraction(value, &actual);
                    }
                    self.ensure(
                        &actual,
                        &self.result.clone(),
                        value.as_ref().map_or(statement.span, |e| e.span),
                    );
                }
                StatementKind::MultipleAssign(group) => {
                    let outer = self.assignment_slots.replace(HashMap::new());
                    self.block(group, None);
                    let slots = std::mem::replace(&mut self.assignment_slots, outer).unwrap();
                    let mut places: HashMap<usize, Vec<(usize, Vec<AssignmentStep>)>> =
                        HashMap::new();
                    for item in &group.statements {
                        let StatementKind::Assign { target, .. } = &item.kind else {
                            continue;
                        };
                        let Some(root) = place_root(target)
                            .and_then(|p| p.first())
                            .and_then(|name| self.lookup(name))
                        else {
                            continue;
                        };
                        let binding = root.origin;
                        let owner = root.owner_origin();
                        let path = assignment_path(target, &slots);
                        let previous = places.entry(owner).or_default();
                        // A stored share may start at a projection. Only compare
                        // relative paths when both start at the very same binding.
                        if previous
                            .iter()
                            .any(|(base, other)| *base != binding || !disjoint_paths(other, &path))
                        {
                            self.error(6, target.span, "multiple assignment targets may overlap");
                        }
                        previous.push((binding, path));
                    }
                }
                StatementKind::Loop(body) => {
                    self.block(body, None);
                }
                StatementKind::LoopIf { condition, body } => {
                    let cond = read_type(self.expr(condition, Some(&BOOL)));
                    self.ensure(&cond, &BOOL, condition.span);
                    self.block(body, None);
                }
                StatementKind::ForEach {
                    index,
                    binding,
                    items,
                    step,
                    body,
                    reversed,
                } => {
                    self.allow_array_value(items);
                    let iterable = read_type(self.expr(items, None));
                    if index.is_some()
                        && !matches!(
                            iterable,
                            Ty::Array(..) | Ty::List(_) | Ty::Error | Ty::Never
                        )
                    {
                        self.error(
                            17,
                            items.span,
                            "indexed iteration requires an array or List",
                        );
                    }
                    let range = match &iterable {
                        Ty::Struct(id, _) => self.table.range(*id),
                        _ => None,
                    };
                    if (step.is_some() || *reversed)
                        && range.is_none()
                        && !matches!(iterable, Ty::Never | Ty::Error)
                    {
                        self.error(17, items.span, "step and reversed require an integer range");
                    }
                    let ty = match iterable {
                        Ty::Struct(..) if range.is_some() => range.unwrap().0,
                        Ty::Array(element, _)
                            if numeric(&element)
                                || *element == BOOL
                                || *element == Ty::Primitive("char") =>
                        {
                            *element
                        }
                        Ty::Array(element, _)
                            if (place_root(items).is_some()
                                || matches!(items.kind, ExprKind::ConstArray(_)))
                                && !matches!(*element, Ty::Primitive(_) | Ty::Reference { .. }) =>
                        {
                            // Non-copyable elements are lent read-only for each
                            // iteration, like List elements.
                            let origin = match place_root(items) {
                                Some(path) if path.len() == 1 => self
                                    .lookup(&path[0])
                                    .map_or(ReferenceOrigin::Temporary, |binding| {
                                        ReferenceOrigin::Binding(binding.origin)
                                    }),
                                _ => ReferenceOrigin::Temporary,
                            };
                            Ty::Reference {
                                access: IrAccess::Borrow,
                                inner: element,
                                origin,
                            }
                        }
                        Ty::List(element) if self.list_read_receiver(items) => {
                            if matches!(*element, Ty::Primitive(_)) {
                                *element
                            } else {
                                // Non-copyable elements are lent read-only for the
                                // iteration; the list is loaned for the whole loop.
                                let origin = match place_root(items) {
                                    Some(path) if path.len() == 1 => self
                                        .lookup(&path[0])
                                        .map_or(ReferenceOrigin::Temporary, |binding| {
                                            ReferenceOrigin::Binding(binding.origin)
                                        }),
                                    _ => ReferenceOrigin::Temporary,
                                };
                                Ty::Reference {
                                    access: IrAccess::Borrow,
                                    inner: element,
                                    origin,
                                }
                            }
                        }
                        Ty::String if matches!(&items.kind, ExprKind::Path(path) if path.len() == 1) => {
                            Ty::Primitive("char")
                        }
                        Ty::String => {
                            self.error(
                                17,
                                items.span,
                                "string iteration requires a named string local or parameter",
                            );
                            Ty::Error
                        }
                        Ty::List(_) => {
                            self.error(17, items.span, "List iteration requires a local binding or a direct internal List call");
                            Ty::Error
                        }
                        Ty::Never | Ty::Error => Ty::Error,
                        _ => {
                            self.error(17, items.span, "loop iteration requires an integer range, a supported fixed array or List, or a named string");
                            Ty::Error
                        }
                    };
                    self.check_range_step(step.as_deref(), &ty);
                    let origin = statement as *const Statement as usize;
                    let id = self.register_local(
                        binding,
                        &ty,
                        false,
                        IrAccess::Owned,
                        statement.span,
                        origin,
                    );
                    self.scopes.push(HashMap::from([(
                        binding.clone(),
                        Binding {
                            closure: None,
                            ty,
                            mutable: false,
                            access: IrAccess::Owned,
                            id,
                            origin,
                        },
                    )]));
                    if let Some((name, span)) = index {
                        let origin = name as *const String as usize;
                        let ty = Ty::Primitive("u32");
                        let id =
                            self.register_local(name, &ty, false, IrAccess::Owned, *span, origin);
                        self.scopes.last_mut().unwrap().insert(
                            name.clone(),
                            Binding {
                                closure: None,
                                ty,
                                mutable: false,
                                access: IrAccess::Owned,
                                id,
                                origin,
                            },
                        );
                    }
                    self.block(body, None);
                    self.scopes.pop();
                }
                StatementKind::RangeLoop {
                    binding,
                    start,
                    end,
                    step,
                    body,
                    ..
                } => {
                    let ty = self.range_bounds_type(start, end, None);
                    self.check_range_step(step.as_deref(), &ty);
                    let origin = statement as *const Statement as usize;
                    let id = self.register_local(
                        binding,
                        &ty,
                        false,
                        IrAccess::Owned,
                        statement.span,
                        origin,
                    );
                    self.scopes.push(HashMap::from([(
                        binding.clone(),
                        Binding {
                            closure: None,
                            ty,
                            mutable: false,
                            access: IrAccess::Owned,
                            id,
                            origin,
                        },
                    )]));
                    self.block(body, None);
                    self.scopes.pop();
                }
                StatementKind::Break(_) | StatementKind::Continue(_) => {}
            }
        }
        let tail_ty = if let Some(tail) = &block.tail {
            let ty = self.expr(tail, expected);
            self.reject_extraction(tail, &ty);
            ty
        } else {
            UNIT.clone()
        };
        self.scopes.pop();
        let flow = flow_block(block);
        if !flow.falls {
            if let (Some(tail), Some(exp)) = (&block.tail, expected) {
                if !matches!(exp, Ty::Never) && !(allow_unit_tail && tail_ty == UNIT) {
                    self.ensure(&tail_ty, exp, tail.span);
                }
            }
        }
        (if flow.falls { tail_ty } else { Ty::Never }, !flow.falls)
    }
    fn expr(&mut self, expr: &Expr, expected: Option<&Ty>) -> Ty {
        self.expr_in_field(expr, expected, None)
    }
    /// An initializer transfers its value into an aggregate slot. Permit an
    /// allocating concat only at this exact expression, never in a nested
    /// argument that expects a loan. Lowering gives it a scoped owner.
    fn aggregate_slot(&mut self, expr: &Expr, expected: Option<&Ty>, owner: Option<u32>) -> Ty {
        self.allow_array_value(expr);
        let previous = self
            .concat_destination
            .replace(expr as *const Expr as usize);
        let actual = self.expr_in_field(expr, expected, owner);
        self.concat_destination = previous;
        self.reject_extraction(expr, &actual);
        actual
    }

    fn expr_in_field(&mut self, expr: &Expr, expected: Option<&Ty>, owner: Option<u32>) -> Ty {
        let id = self.facts.as_mut().map(|facts| {
            let id = ExprId(facts.next_expr);
            facts.next_expr += 1;
            id
        });
        let mut core_method = None;
        let mut string_method = None;
        let mut builtin_method = None;
        let ty = self.expr_impl(
            owner,
            expr,
            expected,
            id,
            &mut core_method,
            &mut string_method,
            &mut builtin_method,
        );
        if let Some(facts) = self.facts.as_mut() {
            let depth = box_depth(&ty);
            if depth > 0 {
                facts.box_exprs.push((expr as *const Expr as usize, depth));
            }
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.expressions.push(ExpressionFact {
                failed: matches!(ty, Ty::Error),
                core_method,
                string_method,
                builtin_method,
                id,
                span: expr.span,
                ty: if matches!(ty, Ty::Function(..))
                    && self
                        .direct_callees
                        .contains(&(expr as *const Expr as usize))
                {
                    ir_scalar_function(&ty)
                } else {
                    ir_type(&ty)
                },
                node_addr: expr as *const Expr as usize,
            });
        }
        ty
    }
    /// `fn(x: i32) -> i32 => expr` and `fn(x) { ... }`: an anonymous function.
    /// Its body is checked as a separate function. A use of a local of an
    /// enclosing function is a capture: the closure receives one hidden
    /// borrow/share reference parameter per captured variable (read-only use
    /// borrows, mutation shares); see `closure_body` for how the captures
    /// and their access are found.
    fn anonymous_function(
        &mut self,
        expr: &Expr,
        function: &memobits_syntax::AnonymousFunction,
        expected: Option<&Ty>,
    ) -> Ty {
        self.closure_depth += 1;
        let ty = self.anonymous_function_checked(expr, function, expected);
        self.closure_depth -= 1;
        if self.closure_depth == 0 {
            self.capture_cache.clear();
            self.capture_writes.clear();
        }
        ty
    }

    fn anonymous_function_checked(
        &mut self,
        expr: &Expr,
        function: &memobits_syntax::AnonymousFunction,
        expected: Option<&Ty>,
    ) -> Ty {
        let expected_signature = match expected {
            Some(Ty::Function(parameters, result, _, _)) => {
                Some((parameters.clone(), result.as_ref().clone()))
            }
            _ => None,
        };
        if let Some((parameters, _)) = &expected_signature {
            if parameters.len() != function.parameters.len() {
                self.error(
                    10,
                    expr.span,
                    format!(
                        "expected a function with {} parameters, found {}",
                        parameters.len(),
                        function.parameters.len()
                    ),
                );
                return Ty::Error;
            }
        }
        let mut parameters = Vec::new();
        let mut failed = false;
        for (index, parameter) in function.parameters.iter().enumerate() {
            let expected_parameter = expected_signature
                .as_ref()
                .and_then(|(parameters, _)| parameters.get(index));
            let resolved = match (&parameter.ty, expected_parameter) {
                (Some(ty), _) => FunctionParameter {
                    access: ir_access(parameter.access),
                    reassignable: false,
                    ty: self.type_path(ty),
                },
                (None, Some(want)) => want.clone(),
                (None, None) => {
                    self.error(
                        2,
                        parameter.span,
                        format!(
                            "cannot infer the type of parameter '{}'; annotate it (`{}: i32`) or use the function where a function type is expected",
                            parameter.name, parameter.name
                        ),
                    );
                    FunctionParameter {
                        access: IrAccess::Owned,
                        reassignable: false,
                        ty: Ty::Error,
                    }
                }
            };
            failed |= resolved.ty == Ty::Error;
            parameters.push(resolved);
        }
        // A generic call passes the function type with `Ty::Error` as the result
        // while the result type argument is still open: the body decides it.
        let open_result = matches!(&expected_signature, Some((_, Ty::Error)));
        let infer_result = function.result.is_none()
            && (expected_signature.is_none() || open_result)
            && function.expression;
        let result = match (&function.result, &expected_signature) {
            (Some(ty), _) => self.type_path(ty),
            (None, Some((_, _))) if open_result && !function.expression => UNIT,
            (None, Some((_, result))) if !infer_result => result.clone(),
            (None, _) if infer_result => Ty::Error,
            (None, _) => UNIT,
        };
        let context = self.closure_context.take();
        let node_addr = expr as *const Expr as usize;
        let enclosed = !self.scopes.is_empty() || !self.outer_scopes.is_empty();
        // The capture analysis: one pass over the body (nested literals are
        // analysed inside it, once) finds the enclosing names it uses and the
        // ones it writes. The result is cached for the real check below.
        let analysis = if enclosed {
            let cached = self.capture_cache.get(&node_addr).cloned();
            Some(match cached {
                Some(found) => found,
                None => {
                    self.infer_depth += 1;
                    let probe = self.closure_body(
                        expr,
                        function,
                        &parameters,
                        &result,
                        infer_result,
                        BodyMode::Infer,
                    );
                    self.infer_depth -= 1;
                    let found = CaptureAnalysis {
                        used: probe.captured,
                        shared: probe.shared,
                        result: probe.result,
                    };
                    self.capture_cache.insert(node_addr, found.clone());
                    found
                }
            })
        } else {
            None
        };
        let (discovered, shared) = analysis
            .as_ref()
            .map_or((Vec::new(), HashSet::new()), |found| {
                (found.used.clone(), found.shared.clone())
            });
        // The enclosing bindings the captures come from (the parent's view).
        let chain = self
            .outer_scopes
            .iter()
            .chain(self.scopes.iter())
            .cloned()
            .collect::<Vec<_>>();
        let boundary = self.outer_scopes.len();
        // A closure written where an owned function value is expected owns its
        // environment: every capture moves into it (see `owned_fn`).
        let will_own = context.is_none() && matches!(expected, Some(Ty::Function(..)));
        let mut plan: Vec<CapturePlan> = Vec::new();
        let mut share_effect = false;
        for name in &discovered {
            let Some((index, source)) = chain
                .iter()
                .enumerate()
                .rev()
                .find_map(|(index, scope)| scope.get(name).map(|b| (index, b.clone())))
            else {
                continue;
            };
            let inner = match &source.ty {
                Ty::Reference { inner, .. } => inner.as_ref().clone(),
                other => other.clone(),
            };
            let is_function = matches!(inner, Ty::Function(..));
            let access = if is_function && matches!(inner, Ty::Function(_, _, true, _)) {
                // A `var fn` value is called (or lent to a `share fn`
                // parameter) with share access: the closure that does so
                // mutates its environment.
                if shared.contains(name) {
                    IrAccess::Share
                } else {
                    IrAccess::Borrow
                }
            } else if is_function {
                // A function value is only called: it needs the access its
                // own effect has (a closure that mutates is a share effect).
                function_effect(&source)
            } else if shared.contains(name) {
                IrAccess::Share
            } else {
                IrAccess::Borrow
            };
            if access == IrAccess::Share {
                share_effect = true;
                if !will_own && !(source.mutable || source.access == IrAccess::Share) {
                    self.error(
                        4,
                        expr.span,
                        format!(
                            "cannot capture '{name}' by share because it is not mutable; declare it with var"
                        ),
                    );
                }
            }
            let inner_copy = inner.clone();
            let inner_var = inner.clone();
            plan.push(CapturePlan {
                name: name.clone(),
                access,
                inner,
                local: source.id,
                unmovable: (matches!(source.ty, Ty::Reference { .. }) && !is_scalar(&inner_copy))
                    || source.closure.is_some(),
            });
            if index < boundary || source.origin & CAPTURE_ORIGIN != 0 {
                // The name belongs to a function that encloses the parent
                // (or is a hidden parameter of the parent's analysis): the
                // parent has to capture it too.
                let mut log = self.captured.borrow_mut();
                if !log.iter().any(|(logged, _)| logged == name) {
                    log.push((name.clone(), index));
                }
            }
            if access == IrAccess::Share
                && !will_own
                && (!is_function || matches!(inner_var, Ty::Function(_, _, true, _)))
            {
                self.note_write(source.origin);
            }
        }
        if self.infer_depth > 0 {
            // Inside an analysis only the type and the capture effects are
            // needed; the real check of this literal happens with its parent's.
            let result = analysis.map_or(result, |found| found.result);
            if failed || result == Ty::Error {
                return Ty::Error;
            }
            return Ty::Function(parameters, Box::new(result), false, None);
        }
        let body = self.closure_body(
            expr,
            function,
            &parameters,
            &result,
            infer_result,
            BodyMode::Final { captures: &plan },
        );
        let result = body.result;
        if self.contains_reference(&result, &mut HashSet::new()) {
            self.error(
                17,
                expr.span,
                "a closure result cannot contain a borrowed or shared reference",
            );
            return Ty::Error;
        }
        if failed || result == Ty::Error {
            return Ty::Error;
        }
        let expected_var = matches!(expected, Some(Ty::Function(_, _, true, _)));
        let function_ty =
            Ty::Function(parameters, Box::new(result), will_own && expected_var, None);
        let mode = if share_effect {
            IrAccess::Share
        } else {
            IrAccess::Borrow
        };
        let owned_closure = will_own && !plan.is_empty();
        if owned_closure {
            if share_effect && !expected_var {
                let names = plan
                    .iter()
                    .filter(|capture| capture.access == IrAccess::Share)
                    .map(|capture| format!("'{}'", capture.name))
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut diagnostic = diagnostic(
                    17,
                    expr.span,
                    format!(
                        "this closure changes its captured state ({names}), so it cannot be a `fn(...)` value"
                    ),
                );
                diagnostic.help = Some(
                    "note: write the type as `var fn(...)`; a `var fn(...)` value is called through a `var` binding or a `share` parameter".into(),
                );
                self.diagnostics.push(diagnostic);
            }
            for capture in &plan {
                if capture.unmovable {
                    self.error(
                        17,
                        expr.span,
                        format!(
                            "an owned closure captures by move, but '{}' is a borrowed reference or a second-class closure and cannot move into a heap environment",
                            capture.name
                        ),
                    );
                }
            }
        }
        if !plan.is_empty() && !owned_closure {
            match context {
                Some(ClosureContext::Argument(IrAccess::Borrow)) if mode == IrAccess::Share => {
                    let names = plan
                        .iter()
                        .filter(|capture| capture.access == IrAccess::Share)
                        .map(|capture| format!("'{}'", capture.name))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.error(
                        17,
                        expr.span,
                        format!(
                            "this closure mutates {names}, so it needs a `share fn` parameter; a `borrow fn` parameter only accepts closures that read their captures"
                        ),
                    );
                }
                Some(_) => {}
                None => {
                    self.error(
                        17,
                        expr.span,
                        "a closure that captures variables is second-class: pass it directly to a `borrow fn` or `share fn` parameter, or bind it with `let` and only call it or pass it on; it cannot be returned, stored or moved",
                    );
                }
            }
            self.closure_exprs.insert(node_addr, mode);
        }
        if let Some(mut own) = body.own_facts {
            let Some(IrType::Function(mut signature)) = ir_scalar_function(&function_ty) else {
                self.error(
                    7,
                    expr.span,
                    "anonymous function signature is outside the executable type subset",
                );
                return Ty::Error;
            };
            let mut captures = Vec::new();
            for capture in &plan {
                let (Some(inner), Some(local)) = (ir_type(&capture.inner), capture.local) else {
                    self.error(
                        7,
                        expr.span,
                        format!("cannot capture '{}' here", capture.name),
                    );
                    return Ty::Error;
                };
                let access = ir_parameter_access(capture.access, &inner, false);
                signature
                    .parameters
                    .push(memobits_ir::ParameterType { access, ty: inner });
                captures.push(CaptureFact {
                    name: capture.name.clone(),
                    local,
                    access,
                });
            }
            own.signature = signature;
            let owned = if owned_closure {
                owned_fn::add_variant(
                    &function_ty,
                    plan.iter().map(|capture| capture.inner.clone()).collect(),
                )
                .map(|(wrapper, env, variant)| OwnedClosure {
                    wrapper,
                    env,
                    variant,
                })
            } else {
                None
            };
            if let Some(info) = own.anonymous.as_mut() {
                info.captures = captures;
                info.owned = owned;
            }
            if let Some(outer) = self.facts.as_mut() {
                outer.anonymous_functions.push((node_addr, own.id));
            }
            if let Some(registry) = &self.specialization_registry {
                registry.borrow_mut().anonymous.push(own);
            }
        }
        function_ty
    }

    /// Check the body of an anonymous function as a function of its own and
    /// return what it needs. `Infer` is the capture analysis: one pass without
    /// facts or diagnostics, with every enclosing name bound as a hidden share
    /// parameter, that reports which names the body uses and which it writes
    /// (see `note_write`). `Final` binds the planned captures as trailing
    /// reference parameters and records facts.
    fn closure_body(
        &mut self,
        expr: &Expr,
        function: &memobits_syntax::AnonymousFunction,
        parameters: &[FunctionParameter],
        result: &Ty,
        infer_result: bool,
        mode: BodyMode,
    ) -> ClosureBodyResult {
        let mut result = result.clone();
        let probing = matches!(mode, BodyMode::Infer);
        // Switch to the anonymous function's own context.
        let outer_facts = self.facts.take();
        let mut own_facts = None;
        if let (Some(outer), false) = (&outer_facts, probing) {
            if let Some(registry) = &self.specialization_registry {
                let id = {
                    let mut registry = registry.borrow_mut();
                    let id = FunctionId(registry.next_id);
                    registry.next_id += 1;
                    id
                };
                own_facts = Some(FunctionFacts {
                    id,
                    span: expr.span,
                    source_module: self.module.clone(),
                    source_name: format!("$anonymous{}", id.0),
                    specialization_key: None,
                    signature: Signature {
                        parameters: Vec::new(),
                        result: Box::new(IrType::Primitive(Primitive::Unit)),
                        borrowed_result_source: None,
                    },
                    locals: Vec::new(),
                    expressions: Vec::new(),
                    path_uses: Vec::new(),
                    variant_uses: Vec::new(),
                    explicit_drops: Vec::new(),
                    explicit_asserts: Vec::new(),
                    char_from_u32: Vec::new(),
                    list_with_capacity: Vec::new(),
                    enum_equalities: Vec::new(),
                    explicit_replaces: Vec::new(),
                    explicit_swaps: Vec::new(),
                    self_field_extractions: Vec::new(),
                    temporary_field_extractions: Vec::new(),
                    temporary_field_unboxes: Vec::new(),
                    temporary_index_extractions: Vec::new(),
                    selected_calls: Vec::new(),
                    selected_operators: Vec::new(),
                    negated_operators: Vec::new(),
                    selected_assignments: Vec::new(),
                    matches: Vec::new(),
                    tuple_projections: Vec::new(),
                    optional_chains: Vec::new(),
                    bodyless_constructors: Vec::new(),
                    contextual_defaults: HashMap::new(),
                    diverging_boxes: Vec::new(),
                    box_constructors: Vec::new(),
                    box_coercions: Vec::new(),
                    match_unboxes: Vec::new(),
                    explicit_unboxes: Vec::new(),
                    box_exprs: Vec::new(),
                    tuple_initializers: Vec::new(),
                    anonymous: Some(AnonymousInfo {
                        parent: outer.id,
                        captures: Vec::new(),
                        owned: None,
                    }),
                    anonymous_functions: Vec::new(),
                    share_function_arguments: Vec::new(),
                    next_expr: 0,
                });
            }
        }
        self.facts = own_facts;
        let diagnostics_mark = self.diagnostics.len();
        let saved_scopes = std::mem::take(&mut self.scopes);
        let saved_outer = std::mem::take(&mut self.outer_scopes);
        let saved_boundary = std::mem::replace(&mut self.outer_boundary, saved_outer.len());
        let chain = saved_outer.iter().chain(saved_scopes.iter());
        self.outer_scopes = match &mode {
            // The analysis binds the enclosing names as hidden parameters.
            BodyMode::Infer => Vec::new(),
            BodyMode::Final { .. } => chain.cloned().collect(),
        };
        let saved_captured = std::mem::take(&mut *self.captured.borrow_mut());
        let saved_result = std::mem::replace(&mut self.result, result.clone());
        let saved_default = std::mem::replace(&mut self.result_has_default, false);
        let saved_origins = std::mem::take(&mut self.parameter_origins);
        let saved_context = self.closure_context.take();
        self.scopes.push(HashMap::new());
        for (parameter, resolved) in function.parameters.iter().zip(parameters) {
            check_declared_parameter(self, resolved.access, &resolved.ty, parameter.span);
            bind_named_parameter(
                self,
                &parameter.name,
                parameter.mutable,
                resolved.access,
                parameter.span,
                parameter as *const _ as usize,
                resolved.ty.clone(),
            );
        }
        let mut capture_origins: Vec<(String, usize)> = Vec::new();
        if matches!(mode, BodyMode::Infer) {
            // Every enclosing name (the innermost binding of each) is a hidden
            // share parameter; the parameters of the literal shadow them.
            let mut visible: HashMap<&String, &Binding> = HashMap::new();
            for scope in saved_outer.iter().chain(saved_scopes.iter()) {
                for (name, binding) in scope {
                    visible.insert(name, binding);
                }
            }
            for (name, binding) in visible {
                if self.scopes[0].contains_key(name) {
                    continue;
                }
                self.next_capture_origin += 1;
                let origin = CAPTURE_ORIGIN | self.next_capture_origin;
                self.parameter_origins.insert(origin);
                self.scopes[0].insert(name.clone(), infer_view(binding, origin));
                capture_origins.push((name.clone(), origin));
            }
        }
        if let BodyMode::Final { captures } = &mode {
            for (index, capture) in captures.iter().enumerate() {
                bind_named_parameter(
                    self,
                    &capture.name,
                    false,
                    capture.access,
                    expr.span,
                    expr as *const Expr as usize + 1 + index,
                    capture.inner.clone(),
                );
            }
        }
        if let Some(default) = &function.default_result {
            self.allow_array_value(default);
            let actual = self.expr(default, Some(&result));
            self.reject_extraction(default, &actual);
            self.ensure(&actual, &result, default.span);
        }
        self.result_has_default = function.default_result.is_some();
        if let Some(tail) = &function.body.tail {
            self.allow_array_value(tail);
        }
        let expectation = (!infer_result).then(|| result.clone());
        let (tail, returns) = self.block_with_options(
            &function.body,
            expectation.as_ref(),
            function.default_result.is_some(),
        );
        if infer_result {
            if returns || matches!(tail, Ty::Never | Ty::Error) {
                if !matches!(tail, Ty::Error) {
                    self.error(
                        2,
                        function.body.span,
                        "cannot infer the result type of this anonymous function; add `-> T`",
                    );
                }
                result = Ty::Error;
            } else if matches!(tail, Ty::Reference { .. }) {
                self.error(
                    17,
                    function.body.span,
                    "reference values cannot escape into an owned value or return",
                );
                result = Ty::Error;
            } else {
                result = tail;
            }
        } else if !returns && !(function.default_result.is_some() && tail == UNIT) {
            self.ensure(
                &tail,
                &result,
                function
                    .body
                    .tail
                    .as_deref()
                    .map_or(function.body.span, |e| e.span),
            );
        }
        self.scopes.pop();
        self.parameter_origins = saved_origins;
        self.result = saved_result;
        self.result_has_default = saved_default;
        self.scopes = saved_scopes;
        self.outer_scopes = saved_outer;
        self.outer_boundary = saved_boundary;
        self.closure_context = saved_context;
        let captured = std::mem::replace(&mut *self.captured.borrow_mut(), saved_captured);
        let own_facts = std::mem::replace(&mut self.facts, outer_facts);
        if probing {
            self.diagnostics.truncate(diagnostics_mark);
        }
        let shared = capture_origins
            .into_iter()
            .filter(|(_, origin)| self.capture_writes.contains(origin))
            .map(|(name, _)| name)
            .collect();
        ClosureBodyResult {
            result,
            own_facts,
            captured: captured.into_iter().map(|(name, _)| name).collect(),
            shared,
        }
    }

    /// `assert(condition)`: a `bool` check that traps when it is false.
    fn explicit_assert(&mut self, span: Span, arguments: &[Expr], id: Option<ExprId>) -> Ty {
        let [condition] = arguments else {
            self.error(
                10,
                span,
                format!("assert() expects one argument, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        let ty = self.expr(condition, Some(&BOOL));
        if ty == Ty::Error {
            return Ty::Error;
        }
        let before = self.diagnostics.len();
        self.ensure(&ty, &BOOL, condition.span);
        if self.diagnostics.len() != before {
            return Ty::Error;
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.explicit_asserts.push(id);
        }
        UNIT
    }
    /// A call of a built-in type's associated function (`char::from_u32(v)`).
    fn builtin_associated_call(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        path: &[String],
        arguments: &[Expr],
    ) -> Ty {
        let spec = intrinsics::spec(IntrinsicId::CharFromU32);
        debug_assert_eq!(
            intrinsics::lookup_associated(&path[0], &path[1]),
            Some(spec.id)
        );
        if !(spec.min_arity..=spec.max_arity).contains(&arguments.len()) {
            self.error(
                10,
                expr.span,
                format!(
                    "{} takes {} argument, found {}",
                    spec.name,
                    spec.min_arity,
                    arguments.len()
                ),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        }
        let actual = read_type(self.expr(&arguments[0], Some(&U32)));
        if actual == Ty::Error {
            return Ty::Error;
        }
        let before = self.diagnostics.len();
        self.ensure(&actual, &U32, arguments[0].span);
        if self.diagnostics.len() != before {
            return Ty::Error;
        }
        if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
            facts.char_from_u32.push(expression);
        }
        self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Option),
            vec![ResolvedArgument::Type(Ty::Primitive("char"))],
            expr.span,
        )
    }
    /// Type of one `replace`/`swap` place argument: a writable local, field or
    /// element at any projection depth. Reports why a place is rejected.
    fn replacement_place(&mut self, place: &Expr, builtin: &str) -> Ty {
        match &place.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                let Some(binding) = self.lookup(&path[0]).cloned() else {
                    self.expr(place, None);
                    self.error(
                        5,
                        place.span,
                        format!("unknown local binding '{}'", path[0]),
                    );
                    return Ty::Error;
                };
                self.allow_array_value(place);
                self.expr(place, None);
                match &binding.ty {
                    Ty::Reference {
                        access: IrAccess::Share,
                        inner,
                        ..
                    } if binding.mutable || binding.access == IrAccess::Share => {
                        self.note_write(binding.origin);
                        inner.as_ref().clone()
                    }
                    Ty::Reference { inner, .. } => {
                        self.error(
                            4,
                            place.span,
                            format!(
                                "{builtin}() cannot write through the immutable or borrowed binding '{}'; its owner must be a `var` or a `share` parameter",
                                path[0]
                            ),
                        );
                        inner.as_ref().clone()
                    }
                    ty if binding.access == IrAccess::Share || binding.mutable => ty.clone(),
                    ty => {
                        self.error(
                            4,
                            place.span,
                            format!(
                                "{builtin}() requires a mutable place; '{}' is immutable (declare it with var)",
                                path[0]
                            ),
                        );
                        ty.clone()
                    }
                }
            }
            ExprKind::Index { .. } | ExprKind::Field { .. } => {
                let ty = self.expr(place, None);
                match place_root(place) {
                    Some(path) if path.len() == 1 => {
                        if let Some(binding) = self.lookup(&path[0]).cloned() {
                            let before = self.diagnostics.len();
                            self.check_place_writable(place, &path[0], &binding);
                            if self.diagnostics.len() != before {
                                if let Some(last) = self.diagnostics.last_mut() {
                                    last.help = Some(format!(
                                        "{builtin}() writes the place, so its owner must be a `var` or a `share` parameter"
                                    ));
                                }
                            }
                        }
                    }
                    _ => self.error(
                        6,
                        place.span,
                        format!("{builtin}() requires a place rooted at a named local"),
                    ),
                }
                ty
            }
            _ => {
                self.expr(place, None);
                self.error(
                    6,
                    place.span,
                    format!(
                        "{builtin}() requires a place (a local, field or element) as its first argument, not a computed value"
                    ),
                );
                Ty::Error
            }
        }
    }
    fn place_type_supported(&mut self, ty: &Ty, span: Span, builtin: &str) -> bool {
        match ty {
            Ty::Error | Ty::Never => false,
            Ty::Reference { .. } => {
                self.error(
                    17,
                    span,
                    format!(
                        "{builtin}() cannot move a reference; references are not stored in places"
                    ),
                );
                false
            }
            Ty::Primitive(kind) if *kind == "Unit" => {
                self.error(
                    17,
                    span,
                    format!("{builtin}() requires a place with a value type"),
                );
                false
            }
            _ => true,
        }
    }
    /// `replace(place, value) -> T`.
    fn explicit_replace(&mut self, span: Span, arguments: &[Expr], id: Option<ExprId>) -> Ty {
        let [place, value] = arguments else {
            self.error(
                10,
                span,
                format!(
                    "replace() expects two arguments (place, value), found {}",
                    arguments.len()
                ),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        let place_ty = self.replacement_place(place, "replace");
        let value_ty = self.aggregate_slot(value, Some(&place_ty), None);
        if matches!(value_ty, Ty::Reference { .. }) {
            self.error(
                17,
                value.span,
                "reference handle rebinding is not supported",
            );
            return Ty::Error;
        }
        if place_ty == Ty::Error || value_ty == Ty::Error {
            return Ty::Error;
        }
        if !self.place_type_supported(&place_ty, place.span, "replace") {
            return Ty::Error;
        }
        let before = self.diagnostics.len();
        self.ensure(&value_ty, &place_ty, value.span);
        if self.diagnostics.len() != before {
            return Ty::Error;
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.explicit_replaces.push(id);
        }
        place_ty
    }
    /// `swap(a, b)`: two places of the same type.
    fn explicit_swap(&mut self, span: Span, arguments: &[Expr], id: Option<ExprId>) -> Ty {
        let [left, right] = arguments else {
            self.error(
                10,
                span,
                format!(
                    "swap() expects two places, found {} arguments",
                    arguments.len()
                ),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        let left_ty = self.replacement_place(left, "swap");
        let right_ty = self.replacement_place(right, "swap");
        if left_ty == Ty::Error || right_ty == Ty::Error {
            return Ty::Error;
        }
        if !self.place_type_supported(&left_ty, left.span, "swap") {
            return Ty::Error;
        }
        if left_ty != right_ty {
            self.error(
                7,
                right.span,
                format!(
                    "swap() requires two places of the same type, found {} and {}",
                    name(&left_ty),
                    name(&right_ty)
                ),
            );
            return Ty::Error;
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.explicit_swaps.push(id);
        }
        UNIT
    }

    /// `Box(value)`: move `value` into a fresh heap box.
    fn box_constructor(
        &mut self,
        expr: &Expr,
        arguments: &[Expr],
        id: Option<ExprId>,
        expected: Option<&Ty>,
    ) -> Ty {
        let [value] = arguments else {
            self.error(
                10,
                expr.span,
                format!("Box() expects one value, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        let expected_inner = match expected {
            Some(Ty::Box(inner)) => Some(inner.as_ref().clone()),
            _ => None,
        };
        let actual = self.aggregate_slot(value, expected_inner.as_ref(), None);
        if actual == Ty::Never {
            if let Some((facts, id)) = self.facts.as_mut().zip(id) {
                facts.diverging_boxes.push(id);
            }
            return Ty::Never;
        }
        match &actual {
            Ty::Error => return actual,
            Ty::Reference { .. } => {
                self.error(17, value.span, "Box contents cannot be references");
                return Ty::Error;
            }
            Ty::Primitive("Unit") => {
                self.error(17, value.span, "Box contents cannot be Unit");
                return Ty::Error;
            }
            _ => {}
        }
        self.check_list_element_support(&actual, value.span);
        if let Some(inner) = &expected_inner {
            self.ensure(&actual, inner, value.span);
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.box_constructors.push(id);
        }
        Ty::Box(Box::new(actual))
    }

    /// `unbox(b) -> T`: consume a box and move its value out.
    fn explicit_unbox(&mut self, span: Span, arguments: &[Expr], id: Option<ExprId>) -> Ty {
        let [value] = arguments else {
            self.error(
                10,
                span,
                format!("unbox() expects one Box, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        self.allow_array_value(value);
        let ty = self.expr(value, None);
        self.reject_extraction(value, &ty);
        if ty == Ty::Never {
            if let Some((facts, id)) = self.facts.as_mut().zip(id) {
                facts.diverging_boxes.push(id);
            }
            return Ty::Never;
        }
        let Ty::Box(inner) = ty else {
            if ty != Ty::Error {
                self.error(
                    7,
                    value.span,
                    format!("unbox() requires an owned Box, found {}", name(&ty)),
                );
            }
            return Ty::Error;
        };
        let inner = *inner;
        let option = self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Option),
            vec![ResolvedArgument::Type(inner.clone())],
            span,
        );
        if let (Some((facts, id)), Some(option)) = (self.facts.as_mut().zip(id), ir_type(&option)) {
            facts.explicit_unboxes.push((id, option));
        }
        inner
    }

    fn explicit_drop(&mut self, span: Span, arguments: &[Expr], id: Option<ExprId>) -> Ty {
        let [value] = arguments else {
            self.error(
                10,
                span,
                format!("drop() expects one argument, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        self.allow_array_value(value);
        let ty = self.expr(value, None);
        if ty == Ty::Error {
            return Ty::Error;
        }
        if !matches!(ty, Ty::String | Ty::List(_) | Ty::Box(_))
            || !matches!(&value.kind, ExprKind::Path(path) if path.len() == 1
                && self.lookup(&path[0]).is_some_and(|binding| binding.access == IrAccess::Owned))
        {
            self.error(
                17,
                value.span,
                "drop() requires a whole named owned string, List<T>, or Box<T> local or parameter",
            );
            return Ty::Error;
        }
        if let Some((facts, id)) = self.facts.as_mut().zip(id) {
            facts.explicit_drops.push(id);
        }
        UNIT
    }

    /// `expr.copy()`: a fresh owned value of a primitive type. The receiver is
    /// only read; a primitive behind a reference is copied out of it.
    fn copy_conversion(&mut self, expression: &Expr, receiver: Ty, arguments: &[Expr]) -> Ty {
        if !arguments.is_empty() {
            self.error(
                10,
                expression.span,
                format!("copy() takes no arguments, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        }
        match read_type(receiver) {
            ty @ Ty::Primitive(kind) if kind != "Unit" => ty,
            ty @ (Ty::Never | Ty::Error) => ty,
            _ => {
                self.error(
                    17,
                    expression.span,
                    "copy is currently available only for primitive values (integers, floats and Bool); copying arrays, rows and structs is not supported yet",
                );
                Ty::Error
            }
        }
    }
    /// Check one call argument against its parameter: owned aggregate values
    /// are admitted, explicit `.borrow()` / `.share()` conversions must match
    /// the parameter access. Shared by free-function and method calls.
    fn check_call_argument(
        &mut self,
        arg: &Expr,
        param: Option<&FunctionParameter>,
        direct: bool,
    ) -> Ty {
        self.check_call_argument_mode(arg, param, direct, false, None)
    }

    /// `unknown_type`: the parameter's type still mentions generic arguments
    /// the call has not inferred (`param.ty` is a partial placeholder). The
    /// argument is checked without an expected type (a function literal gets
    /// the partial function type, others an optional `hint` from the expected
    /// result) and its type is matched by the caller once
    /// inference has finished; access rules are still enforced here.
    fn check_call_argument_mode(
        &mut self,
        arg: &Expr,
        param: Option<&FunctionParameter>,
        direct: bool,
        unknown_type: bool,
        hint: Option<&Ty>,
    ) -> Ty {
        if unknown_type && param.is_some_and(|parameter| parameter.access == IrAccess::Owned) {
            self.allow_array_value(arg);
        }
        if param.is_some_and(|parameter| {
            parameter.access == IrAccess::Owned
                && matches!(
                    parameter.ty,
                    Ty::String
                        | Ty::List(_)
                        | Ty::Box(_)
                        | Ty::Array(..)
                        | Ty::Struct(..)
                        | Ty::Tuple(..)
                        | Ty::Enum(..)
                )
        }) {
            // An owned aggregate parameter takes a literal, repetition,
            // call result, `if` or named value moved into the call.
            self.allow_array_value(arg);
        }
        let previous_concat = self.concat_destination;
        let previous_borrow = self.temporary_reference_argument;
        if let Some(parameter) = param.filter(|_| direct) {
            let argument = arg as *const Expr as usize;
            match (&parameter.ty, parameter.access) {
                (Ty::String, IrAccess::Owned) => self.concat_destination = Some(argument),
                (
                    Ty::String
                    | Ty::List(_)
                    | Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
                    | Ty::Array(..),
                    IrAccess::Borrow | IrAccess::Share,
                ) => self.temporary_reference_argument = Some(argument),
                _ => {}
            }
        }
        // A `borrow fn` / `share fn` parameter takes a function value as it
        // is: a function name, a function-typed local, a function literal, a
        // closure local or a `borrow fn` / `share fn` parameter passed on.
        let function_parameter = param.filter(|parameter| {
            parameter.access != IrAccess::Owned && matches!(parameter.ty, Ty::Function(..))
        });
        let mut closure_access = None;
        if function_parameter.is_some_and(|parameter| parameter.access == IrAccess::Share) {
            if let Some(facts) = self.facts.as_mut() {
                facts
                    .share_function_arguments
                    .push(arg as *const Expr as usize);
            }
        }
        if let Some(parameter) = function_parameter {
            match &arg.kind {
                ExprKind::Function(_) => {
                    self.closure_context = Some(ClosureContext::Argument(parameter.access));
                }
                ExprKind::Path(path) if path.len() == 1 => {
                    closure_access = self.lookup(&path[0]).and_then(|binding| binding.closure);
                    self.closure_uses.insert(arg as *const Expr as usize);
                }
                _ => {}
            }
        }
        if param.is_some_and(|parameter| parameter.reassignable) && !self.place_mutable(arg) {
            self.error(
                4,
                arg.span,
                "a reassigned `share fn` parameter requires a mutable function value place",
            );
        }
        let expected_ref_type;
        let expected_type = if unknown_type
            && !matches!(arg.kind, ExprKind::Function(_))
            && !matches!(hint, Some(Ty::Function(..)))
        {
            hint
        } else if let Some(parameter) = param {
            if parameter.access != IrAccess::Owned && !matches!(parameter.ty, Ty::Function(..)) {
                expected_ref_type = Ty::Reference {
                    access: parameter.access,
                    inner: Box::new(parameter.ty.clone()),
                    origin: ReferenceOrigin::Temporary,
                };
                Some(&expected_ref_type)
            } else {
                Some(&parameter.ty)
            }
        } else {
            None
        };
        let argument_diagnostics_start = self.diagnostics.len();
        let previous_share = self.share_projection_argument;
        self.share_projection_argument = param
            .filter(|p| p.access == IrAccess::Share)
            .map(|_| arg as *const Expr as usize);
        let actual = self.expr(arg, expected_type);
        self.share_projection_argument = previous_share;
        self.closure_context = None;
        if param.is_some_and(|parameter| parameter.access == IrAccess::Share)
            && matches!(&arg.kind, ExprKind::Path(path) if path.len() == 1)
        {
            // A share reference passed on as it is.
            self.note_write_root(arg);
        }
        // A `share fn` parameter may mutate through its closure, so it cannot
        // be passed on where only read-only closures are accepted.
        let passes_share_parameter = matches!(&actual, Ty::Reference {
            access: IrAccess::Share,
            inner,
            ..
        } if matches!(**inner, Ty::Function(..)));
        if let (Some(parameter), Some(IrAccess::Share)) = (
            function_parameter,
            closure_access.or(passes_share_parameter.then_some(IrAccess::Share)),
        ) {
            if parameter.access == IrAccess::Borrow {
                self.error(
                    17,
                    arg.span,
                    "this closure mutates its captures, so it needs a `share fn` parameter; a `borrow fn` parameter only accepts closures that read their captures",
                );
            }
        }
        self.concat_destination = previous_concat;
        self.temporary_reference_argument = previous_borrow;
        if let (Some(parameter), true) = (
            function_parameter,
            matches!(&actual, Ty::Function(_, _, true, _))
                || matches!(&actual, Ty::Reference { inner, .. } if matches!(**inner, Ty::Function(_, _, true, _))),
        ) {
            if parameter.access == IrAccess::Borrow {
                self.error(
                    17,
                    arg.span,
                    "a `var fn` value changes its environment when called, so it can only be lent to a `share fn` parameter",
                );
            } else if !self.place_mutable(arg) {
                self.error(
                    4,
                    arg.span,
                    format!(
                        "lending a `var fn` value to a `share fn` parameter needs a mutable place{}",
                        root_note(arg)
                    ),
                );
            }
        }
        if param.is_some_and(|parameter| {
            parameter.access == IrAccess::Owned
                && self.struct_has_unsupported_nested_string_owner(&parameter.ty)
        }) {
            self.error(
                17,
                arg.span,
                "owned struct calls require every field to support transfer (primitive, String, List, Box, fixed array, record, enum or tuple)",
            );
        }
        if param.is_some_and(|parameter| {
            parameter.access == IrAccess::Owned
                && self.tuple_has_unsupported_nested_string_owner(&parameter.ty)
        }) {
            self.error(
                17,
                arg.span,
                "owned tuple calls cannot transport an unsupported heap-owning field",
            );
        }
        // The ordinary extraction check below still rejects moves from
        // live projections. Lowering gives owned temporaries a whole local
        // before the call, just as it does for other aggregate arguments.
        if !direct
            && !self.value_call
            && param.is_some_and(|p| matches!(p.ty, Ty::List(_) | Ty::Box(_)))
        {
            self.error(
                17,
                arg.span,
                "List arguments require a direct internal call",
            );
        }
        if param.is_none_or(|parameter| parameter.access == IrAccess::Owned) {
            self.reject_extraction(arg, &actual);
        }
        if let Some(param) = param.filter(|_| unknown_type) {
            if param.access != IrAccess::Owned
                && !reference_access_matches(&actual, param.access)
                && !matches!(actual, Ty::Function(..))
                && !(direct
                    && param.access == IrAccess::Borrow
                    && actual == Ty::String
                    && matches!(arg.kind, ExprKind::StringLiteral(_)))
            {
                self.error(
                    17,
                    arg.span,
                    format!(
                        "argument does not match the {} parameter access; use an explicit .borrow() or .share() conversion",
                        access_name(param.access)
                    ),
                );
            }
        } else if let Some(param) = param {
            if param.access == IrAccess::Owned {
                self.ensure(&actual, &param.ty, arg.span);
            } else if function_parameter.is_some() && matches!(actual, Ty::Function(..)) {
                self.ensure(&without_var(&actual), &without_var(&param.ty), arg.span);
            } else if matches!(&actual, Ty::Reference { inner, .. }
                if !(compatible(inner, &param.ty)
                    || direct && self.table.has_error_ancestor(inner, &param.ty)))
            {
                self.error(
                    2,
                    arg.span,
                    format!(
                        "expected {} {}, found {}",
                        access_name(param.access),
                        name(&param.ty),
                        name(&actual)
                    ),
                );
            } else if !reference_access_matches(&actual, param.access)
                && !(direct
                    && param.access == IrAccess::Borrow
                    && param.ty == Ty::String
                    && actual == Ty::String
                    && matches!(arg.kind, ExprKind::StringLiteral(_)))
            {
                // A string literal is the one value lent to a `borrow string`
                // parameter without a `.borrow()` conversion (LANG-12).
                self.error(
                    17,
                    arg.span,
                    format!(
                        "argument does not match the {} parameter access; use an explicit .borrow() or .share() conversion",
                        access_name(param.access)
                    ),
                );
            }
        }
        // The generic whole-value restriction is secondary when this exact
        // argument also fails the explicit parameter-access check. Preserve
        // both diagnostics and their spans, without moving independent errors.
        let errors = &mut self.diagnostics[argument_diagnostics_start..];
        if matches!(&*errors, [general, access]
            if general.code.category() == Category::Type
                && general.code.number() == 17
                && general.span == Some(arg.span)
                && general.message.starts_with("whole arrays and structs can only be moved")
                && access.code == general.code
                && access.span == general.span
                && access.message.starts_with("argument does not match the "))
        {
            errors.swap(0, 1);
        }
        actual
    }

    fn direct_callee(&self, callee: &Expr) -> bool {
        matches!(&callee.kind, ExprKind::Path(path)
            if path.len() != 1 || self.lookup(&path[0]).is_none())
    }

    /// TE033: a gated operation requires the alloc layer.
    fn require_alloc(&mut self, span: Span, operation: &str) {
        if !self.alloc {
            self.error(
                33,
                span,
                format!(
                    "{operation} allocates on the heap and is unavailable: the project sets `allocator='fixed'`"
                ),
            );
        }
    }

    fn string_read(
        &mut self,
        expression: &Expr,
        base: &Expr,
        (method, op): (&str, StrOp),
        selected: &mut Option<StrOp>,
        builtin_method: &mut Option<BuiltinMethod>,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        if op == StrOp::View
            && !place_root(base).is_some_and(
                |path| matches!(path.as_slice(), [name] if self.lookup(name).is_some()),
            )
        {
            self.error(
                17,
                base.span,
                "String view() requires a stable named local or reference receiver",
            );
        }
        self.allow_array_value(base);
        let previous = self.concat_destination;
        if op != StrOp::Concat {
            self.concat_destination = Some(base as *const Expr as usize);
        }
        let temporary_box_read = op != StrOp::Concat && op != StrOp::View;
        let receiver = receiver_hint
            .map(|ty| self.checked_builtin_receiver(base, ty, temporary_box_read))
            .unwrap_or_else(|| self.builtin_receiver(base, temporary_box_read));
        self.concat_destination = previous;
        if matches!(receiver, Ty::List(_)) && op == StrOp::Len {
            if !self.list_scalar_read_receiver(base) {
                self.error(
                    17,
                    base.span,
                    "List len() requires a local binding or a List call or block result",
                );
            }
            if !arguments.is_empty() {
                self.error(10, expression.span, "len() expects 0 arguments");
                return Ty::Error;
            }
            *builtin_method = Some(BuiltinMethod::ListLen);
            return Ty::Primitive("u32");
        }
        *selected = Some(op);
        let offset_type = Ty::Primitive("u32");
        if op == StrOp::Concat
            && self.concat_destination != Some(expression as *const Expr as usize)
            && !self.share_field_assignment
        {
            self.error(
                17,
                expression.span,
                "concat requires a whole String local, an owned aggregate initializer, a supported String field assignment, a standalone statement, an immediate read-only method, or an owned or explicit borrow String argument to a direct internal call",
            );
        }
        let expected = op.arity();
        let mut diverges = receiver == Ty::Never;
        for (index, argument) in arguments.iter().enumerate() {
            let argument_type = if op.accepts_string() && index == 0 {
                self.allow_array_value(argument);
                &Ty::String
            } else {
                &offset_type
            };
            let want = (index < expected).then_some(argument_type);
            let previous_concat = self.concat_destination;
            if op.searches() && index == 0 {
                self.concat_destination = Some(argument as *const Expr as usize);
            }
            let actual = read_type(self.expr(argument, want));
            self.concat_destination = previous_concat;
            diverges |= actual == Ty::Never;
            if let Some(want) = want {
                self.ensure(&actual, want, argument.span);
            }
        }
        if arguments.len() != expected {
            self.error(
                10,
                expression.span,
                format!("{method}() expects {expected} arguments"),
            );
            return Ty::Error;
        }
        match receiver {
            Ty::EmbeddedBytes if op == StrOp::Len => U32,
            Ty::EmbeddedBytes if op == StrOp::ByteAt && diverges => Ty::Never,
            Ty::EmbeddedBytes if op == StrOp::ByteAt => self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(U8)],
                expression.span,
            ),
            Ty::String if diverges => Ty::Never,
            Ty::String if op == StrOp::Boundary => BOOL,
            Ty::String if matches!(op, StrOp::StartsWith | StrOp::EndsWith) => BOOL,
            Ty::String if op == StrOp::Find => self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(Ty::Primitive("u32"))],
                expression.span,
            ),
            Ty::String if op == StrOp::SplitNext => {
                let tuple = match self.table.instantiate_tuple(
                    vec![(None, U32), (None, U32), (None, BOOL)],
                    expression.span,
                ) {
                    Ok(tuple) => tuple,
                    Err(failure) => {
                        self.error(failure.code, failure.span, failure.message);
                        return Ty::Error;
                    }
                };
                self.table.instantiate_enum(
                    registry::by_id(registry::TemplateId::Option),
                    vec![ResolvedArgument::Type(tuple)],
                    expression.span,
                )
            }
            Ty::String if op == StrOp::Concat => Ty::String,
            Ty::String if op == StrOp::View => {
                let reference = Ty::Reference {
                    access: IrAccess::Borrow,
                    inner: Box::new(Ty::String),
                    origin: ReferenceOrigin::Temporary,
                };
                self.table.instantiate_enum(
                    registry::by_id(registry::TemplateId::Option),
                    vec![ResolvedArgument::Type(reference)],
                    expression.span,
                )
            }
            Ty::String if op == StrOp::Slice => self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(Ty::String)],
                expression.span,
            ),
            Ty::String if op == StrOp::NextScalar => {
                let tuple = match self
                    .table
                    .instantiate_tuple(vec![(None, U32), (None, U32)], expression.span)
                {
                    Ok(tuple) => tuple,
                    Err(failure) => {
                        self.error(failure.code, failure.span, failure.message);
                        return Ty::Error;
                    }
                };
                self.table.instantiate_enum(
                    registry::by_id(registry::TemplateId::Option),
                    vec![ResolvedArgument::Type(tuple)],
                    expression.span,
                )
            }
            Ty::String if matches!(op, StrOp::ByteAt | StrOp::ScalarAt) => {
                self.table.instantiate_enum(
                    registry::by_id(registry::TemplateId::Option),
                    vec![ResolvedArgument::Type(Ty::Primitive(
                        if op == StrOp::ByteAt { "u8" } else { "u32" },
                    ))],
                    expression.span,
                )
            }
            Ty::String => offset_type,
            ty @ (Ty::Error | Ty::Never) => ty,
            _ => {
                self.error(
                    17,
                    base.span,
                    format!("{method}() requires a String receiver"),
                );
                Ty::Error
            }
        }
    }

    /// Typing for integer bit, wrapping, saturating, checked and overflowing
    /// methods. Binary arithmetic takes the receiver type; shifts take `u32`.
    fn integer_method(
        &mut self,
        method: memobits_core::Method,
        expr: &Expr,
        base: &Expr,
        name: &str,
        arguments: &[Expr],
        receiver: impl FnOnce(&mut Self) -> Ty,
    ) -> Ty {
        use memobits_core::{Output, Scalar};
        let signature = method.signature();
        if signature.requires_allocation {
            self.require_alloc(expr.span, name);
        }
        let arity = signature.arity();
        if arguments.len() != arity {
            self.error(
                10,
                expr.span,
                format!(
                    "{name}() expects {} argument{}",
                    arity,
                    if arity == 1 { "" } else { "s" }
                ),
            );
            return Ty::Error;
        }
        let receiver = receiver(self);
        if receiver == Ty::Never {
            return Ty::Never;
        }
        if !integer(&receiver) {
            if receiver != Ty::Error {
                self.error(
                    7,
                    base.span,
                    format!("{name}() requires an integer receiver"),
                );
            }
            return Ty::Error;
        }
        if signature.signed_only && !matches!(receiver, Ty::Primitive("i8" | "i16" | "i32" | "i64"))
        {
            self.error(
                7,
                base.span,
                format!("{name}() requires a signed integer receiver"),
            );
            return Ty::Error;
        }
        if let Some(argument) = arguments.first() {
            let want = match signature.parameter.expect("arity checked above") {
                Scalar::U32 => U32,
                Scalar::Receiver => receiver.clone(),
            };
            let actual = read_type(self.expr(argument, Some(&want)));
            self.ensure(&actual, &want, argument.span);
        }
        match signature.result {
            Output::OptionalReceiver => self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(receiver)],
                expr.span,
            ),
            Output::ReceiverWithOverflow => {
                match self
                    .table
                    .instantiate_tuple(vec![(None, receiver), (None, BOOL)], expr.span)
                {
                    Ok(tuple) => tuple,
                    Err(failure) => {
                        self.error(failure.code, failure.span, failure.message);
                        Ty::Error
                    }
                }
            }
            Output::Scalar(Scalar::U32) => U32,
            Output::Scalar(Scalar::Receiver) => receiver,
        }
    }

    /// `buffer.view_str(start, end)` on a byte array: a validated, borrowed
    /// UTF-8 view of `[start, end)`, or `None` for a bad range or invalid UTF-8.
    fn byte_view_str(
        &mut self,
        expr: &Expr,
        base: &Expr,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
        checked: bool,
    ) -> Ty {
        if !place_root(base)
            .is_some_and(|path| matches!(path.as_slice(), [name] if self.lookup(name).is_some()))
        {
            self.error(
                17,
                base.span,
                format!(
                    "{}() requires a stable named local or reference receiver",
                    if checked {
                        "view_str_checked"
                    } else {
                        "view_str"
                    }
                ),
            );
        }
        self.allow_array_value(base);
        let input = read_type(receiver_hint.unwrap_or_else(|| self.expr(base, None)));
        let mut diverges = input == Ty::Never;
        if !matches!(input, Ty::Array(element, _) if *element == Ty::Primitive("u8")) && !diverges {
            self.error(
                17,
                base.span,
                format!(
                    "{}() requires a fixed byte array",
                    if checked {
                        "view_str_checked"
                    } else {
                        "view_str"
                    }
                ),
            );
        }
        for (index, argument) in arguments.iter().enumerate() {
            if checked && index == 2 {
                let error = self.table.utf8_error_type(expr.span);
                let expected = Ty::Reference {
                    access: IrAccess::Share,
                    inner: Box::new(error),
                    origin: ReferenceOrigin::Temporary,
                };
                let actual = self.expr(argument, Some(&expected));
                self.ensure(&actual, &expected, argument.span);
                diverges |= actual == Ty::Never;
            } else {
                let bound = read_type(self.expr(argument, Some(&U32)));
                self.ensure(&bound, &U32, argument.span);
                diverges |= bound == Ty::Never;
            }
        }
        if arguments.len() != if checked { 3 } else { 2 } {
            self.error(
                10,
                expr.span,
                if checked {
                    "view_str_checked() expects start, end and shared Utf8Error"
                } else {
                    "view_str() expects a start and an end offset"
                },
            );
            return Ty::Error;
        }
        if diverges {
            return Ty::Never;
        }
        let reference = Ty::Reference {
            access: IrAccess::Borrow,
            inner: Box::new(Ty::String),
            origin: ReferenceOrigin::Temporary,
        };
        self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Option),
            vec![ResolvedArgument::Type(reference)],
            expr.span,
        )
    }

    fn byte_utf8(
        &mut self,
        expr: &Expr,
        base: &Expr,
        method: BuiltinMethod,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        let name = method.name();
        self.allow_array_value(base);
        let input = read_type(receiver_hint.unwrap_or_else(|| self.expr(base, None)));
        let mut diverges = input == Ty::Never;
        if !matches!(input, Ty::Array(element, _) if *element == Ty::Primitive("u8")) && !diverges {
            self.error(
                17,
                base.span,
                format!("{name}() requires a fixed byte array"),
            );
        }
        for argument in arguments {
            let length = read_type(self.expr(argument, Some(&I32)));
            self.ensure(&length, &I32, argument.span);
            diverges |= length == Ty::Never;
        }
        if arguments.len() != 1 {
            self.error(
                10,
                expr.span,
                format!("{name}() expects one logical length"),
            );
            return Ty::Error;
        }
        if diverges {
            return Ty::Never;
        }
        let error = self.table.utf8_error_type(expr.span);
        let success = if method == BuiltinMethod::ToUtf8String {
            Ty::String
        } else {
            I32
        };
        self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Result),
            vec![
                ResolvedArgument::Type(success),
                ResolvedArgument::Type(error),
            ],
            expr.span,
        )
    }

    fn collection_search(
        &mut self,
        expr: &Expr,
        base: &Expr,
        method: BuiltinMethod,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        let name = method.name();
        self.allow_array_value(base);
        let receiver = receiver_hint
            .map(|ty| self.checked_builtin_receiver(base, ty, true))
            .unwrap_or_else(|| self.builtin_receiver(base, true));
        let mut diverges = receiver == Ty::Never;
        let element = match receiver {
            Ty::Array(element, _) if numeric(&element) || *element == BOOL => Some(*element),
            Ty::List(element)
                if matches!(*element, Ty::Primitive(kind) if kind != "Unit")
                    && self.list_read_receiver(base) =>
            {
                Some(*element)
            }
            Ty::List(_) => {
                self.error(
                    17,
                    base.span,
                    format!("{name}() on a List needs primitive elements and a local binding or direct internal call result; compare other element types in a `loop`"),
                );
                None
            }
            Ty::Error | Ty::Never => None,
            _ => {
                self.error(
                    17,
                    base.span,
                    format!("{name}() requires an array with numeric or Bool elements, or a List of primitives (local, reference binding, or direct internal call result)"),
                );
                None
            }
        };
        for argument in arguments {
            let actual = read_type(self.expr(argument, element.as_ref()));
            if let Some(element) = &element {
                self.ensure(&actual, element, argument.span);
            }
            diverges |= actual == Ty::Never;
        }
        if arguments.len() != 1 {
            self.error(10, expr.span, format!("{name}() expects one value"));
            return Ty::Error;
        }
        if diverges {
            Ty::Never
        } else if element.is_none() {
            Ty::Error
        } else if method == BuiltinMethod::IndexOf {
            self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(Ty::Primitive("u32"))],
                expr.span,
            )
        } else {
            BOOL
        }
    }

    fn string_push_str(
        &mut self,
        expression: &Expr,
        base: &Expr,
        name: &str,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Ty {
        let writable = matches!(&base.kind, ExprKind::Path(path) if path.len() == 1
        && self.lookup(&path[0]).is_some_and(|binding| {
            (binding.mutable && binding.ty == Ty::String)
                || (binding.access == IrAccess::Share
                    && matches!(&binding.ty, Ty::Reference { inner, .. } if **inner == Ty::String))
        }));
        self.allow_array_value(base);
        receiver_hint.unwrap_or_else(|| self.expr(base, None));
        if writable {
            self.note_write_root(base);
        }
        if !writable {
            self.error(
                17,
                base.span,
                format!("{name}() requires a mutable whole String local or a direct share String parameter{}", root_note(base)),
            );
        }
        if arguments.len() != 1 {
            self.error(10, expression.span, format!("{name}() expects 1 argument"));
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        }
        self.allow_array_value(&arguments[0]);
        let suffix = read_type(self.expr(&arguments[0], Some(&Ty::String)));
        self.ensure(&suffix, &Ty::String, arguments[0].span);
        match suffix {
            Ty::Error | Ty::Never => suffix,
            _ if name == "try_push_str" => BOOL,
            _ => UNIT,
        }
    }

    fn reference_conversion(
        &mut self,
        expression: &Expr,
        base: &Expr,
        arguments: &[Expr],
        access: IrAccess,
        expected: Option<&Ty>,
    ) -> Ty {
        if access == IrAccess::Share && self.borrowed_projection_root(base) {
            self.error(
                17,
                base.span,
                "cannot share a projection through a borrow reference",
            );
            return Ty::Error;
        }
        if !arguments.is_empty() {
            self.error(
                10,
                expression.span,
                format!(
                    "{}() conversion takes no arguments, found {}",
                    access_name(access),
                    arguments.len()
                ),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        }

        let expected_inner = match expected {
            Some(Ty::Reference { inner, .. }) => Some(inner.as_ref()),
            other => other,
        };
        let temporary_inner = match (expected_inner, &base.kind) {
            (
                Some(
                    inner @ (Ty::String
                    | Ty::List(_)
                    | Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
                    | Ty::Array(..)),
                ),
                ExprKind::Field { .. } | ExprKind::Index { .. },
            ) if lists::temporary_root(base) => Some(inner),
            (
                Some(
                    inner @ (Ty::String
                    | Ty::List(_)
                    | Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
                    | Ty::Array(..)),
                ),
                ExprKind::If { .. }
                | ExprKind::Match { .. }
                | ExprKind::Block(_)
                | ExprKind::Struct { .. }
                | ExprKind::Tuple(_)
                | ExprKind::Array(_)
                | ExprKind::RepeatArray { .. },
            ) => Some(inner),
            (Some(inner @ Ty::String), ExprKind::StringLiteral(_)) => Some(inner),
            (Some(inner @ Ty::String), ExprKind::Call { .. } | ExprKind::Interpolation(_)) => {
                Some(inner)
            }
            (Some(inner @ Ty::List(_)), ExprKind::Call { callee, .. })
                if self.direct_callee(callee) =>
            {
                Some(inner)
            }
            (
                Some(
                    inner @ (Ty::Box(_)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
                    | Ty::Array(..)),
                ),
                ExprKind::Call { callee, .. },
            ) if self.direct_callee(callee) => Some(inner),
            _ => None,
        };
        if let Some(inner) = temporary_inner.filter(|_| {
            matches!(access, IrAccess::Borrow | IrAccess::Share)
                && self.temporary_reference_argument == Some(expression as *const Expr as usize)
        }) {
            let previous = self.concat_destination;
            if *inner == Ty::String {
                self.concat_destination = Some(base as *const Expr as usize);
            }
            self.allow_array_value(base);
            let receiver = self.expr(base, Some(inner));
            self.concat_destination = previous;
            return match (receiver, inner) {
                (ty @ Ty::String, Ty::String) | (ty @ Ty::List(_), Ty::List(_)) => Ty::Reference {
                    access,
                    inner: Box::new(ty),
                    origin: ReferenceOrigin::Temporary,
                },
                (ty, expected)
                    if compatible(&ty, expected)
                        && matches!(
                            ty,
                            Ty::Box(_)
                                | Ty::Struct(..)
                                | Ty::Tuple(..)
                                | Ty::Enum(..)
                                | Ty::Array(..)
                        ) =>
                {
                    Ty::Reference {
                        access,
                        inner: Box::new(ty),
                        origin: ReferenceOrigin::Temporary,
                    }
                }
                (ty @ (Ty::Never | Ty::Error), _) => ty,
                _ => {
                    self.error(
                        17,
                        base.span,
                        format!(
                            "a temporary reference argument requires an owned {} value",
                            name(inner)
                        ),
                    );
                    Ty::Error
                }
            };
        }

        // `m[i].borrow()`, `l.a.share()`: a projection of a named local.
        let is_row = matches!(base.kind, ExprKind::Index { .. } | ExprKind::Field { .. });
        let owner_binding = match place_root(base) {
            Some(path) if path.len() == 1 => self.lookup(&path[0]).cloned(),
            _ => None,
        };
        if owner_binding.is_none() {
            self.error(
                17,
                base.span,
                "borrow/share conversion requires a named local owner or reference; bind the value to a local first",
            );
            self.expr(base, None);
            return Ty::Error;
        }
        let expected_inner = match expected {
            Some(Ty::Reference { inner, .. }) => Some(inner.as_ref()),
            other => other,
        };
        // An array owner may be borrowed or shared as a whole.
        self.index_base = base as *const Expr as usize;
        let base_ty = self.expr(base, expected_inner);
        if self.table.is_borrow_option(&base_ty) {
            self.error(
                17,
                base.span,
                "cannot borrow or share the storage of (borrow T)?",
            );
            return Ty::Error;
        }
        if is_row
            && matches!(base_ty, Ty::Primitive(_))
            && access == IrAccess::Share
            && self.share_projection_argument != Some(expression as *const Expr as usize)
        {
            self.error(17, expression.span,
                "mutable references to primitive elements and struct fields require an immediate share argument");
            return Ty::Error;
        }
        if is_row
            && !matches!(
                base_ty,
                Ty::Primitive(_)
                    | Ty::String
                    | Ty::Array(..)
                    | Ty::List(..)
                    | Ty::Box(..)
                    | Ty::Struct(..)
                    | Ty::Tuple(..)
                    | Ty::Enum(..)
                    | Ty::Error
                    | Ty::Never
            )
        {
            self.error(
                17,
                base.span,
                "borrow/share conversion of an element or field requires a primitive or supported aggregate",
            );
            return Ty::Error;
        }
        let (inner, origin, current_access) = match base_ty {
            Ty::Primitive(_)
            | Ty::String
            | Ty::Array(..)
            | Ty::Struct(..)
            | Ty::Tuple(..)
            | Ty::Enum(..)
                if is_row =>
            {
                let binding = owner_binding.as_ref().expect("row root checked above");
                let access = match &binding.ty {
                    Ty::Reference { access, .. } => *access,
                    _ => binding.access,
                };
                (
                    Box::new(base_ty),
                    ReferenceOrigin::Binding(binding.owner_origin()),
                    Some(access),
                )
            }
            Ty::Reference {
                access,
                inner,
                origin,
            } => (inner, origin, Some(access)),
            owner @ (Ty::Primitive(_)
            | Ty::String
            | Ty::List(_)
            | Ty::Box(_)
            | Ty::Array(..)
            | Ty::Struct(..)
            | Ty::Tuple(..)
            | Ty::Enum(..)) => {
                let origin = owner_binding
                    .as_ref()
                    .map_or(ReferenceOrigin::Temporary, |binding| {
                        ReferenceOrigin::Binding(binding.owner_origin())
                    });
                let current_access = owner_binding.as_ref().map(|binding| binding.access);
                (Box::new(owner), origin, current_access)
            }
            ty @ (Ty::Never | Ty::Error) => return ty,
            _ => {
                self.error(
                    17,
                    base.span,
                    "borrow/share conversion requires a primitive, array or struct owner or reference",
                );
                return Ty::Error;
            }
        };

        if !matches!(
            inner.as_ref(),
            Ty::Primitive(_)
                | Ty::String
                | Ty::List(_)
                | Ty::Box(_)
                | Ty::Array(..)
                | Ty::Struct(..)
                | Ty::Tuple(..)
                | Ty::Enum(..)
        ) {
            self.error(
                17,
                base.span,
                "borrow/share conversion currently supports primitive values, arrays and structs only",
            );
            return Ty::Error;
        }

        if access == IrAccess::Share {
            if let Some(binding) = &owner_binding {
                self.note_write(binding.origin);
            }
            let already_shared = current_access == Some(IrAccess::Share);
            let incoming_share = owner_binding
                .as_ref()
                .is_some_and(|binding| binding.access == IrAccess::Share);
            let mutable_owner = owner_binding
                .as_ref()
                .is_some_and(|binding| binding.mutable);
            if current_access == Some(IrAccess::Borrow) {
                self.error(
                    17,
                    expression.span,
                    format!(
                        "cannot create a share conversion from a borrow reference{}",
                        root_note(base)
                    ),
                );
                return Ty::Error;
            }
            if !already_shared && !incoming_share && !mutable_owner {
                self.error(
                    17,
                    expression.span,
                    format!(
                        "share conversion requires a mutable local owner{}",
                        root_note(base)
                    ),
                );
                return Ty::Error;
            }
            if owner_binding.is_none() || matches!(&origin, ReferenceOrigin::Temporary) {
                self.error(
                    17,
                    expression.span,
                    "share conversion requires a named mutable owner",
                );
                return Ty::Error;
            }
        } else if owner_binding.is_none() && matches!(&origin, ReferenceOrigin::Temporary) {
            self.error(
                17,
                expression.span,
                "borrow conversion currently requires a named owner",
            );
            return Ty::Error;
        }

        // A borrowed or shared box passed where its content type is expected
        // lends the content (deref coercion).
        let mut inner = inner;
        if let Some(wanted) = expected_inner {
            if matches!(inner.as_ref(), Ty::Box(_))
                && !matches!(wanted, Ty::Box(_) | Ty::Error | Ty::Never)
            {
                let (peeled, _) = peel_boxes((*inner).clone());
                let depth = box_depth(&inner);
                if compatible(&peeled, wanted) {
                    inner = Box::new(peeled);
                    if let Some(facts) = self.facts.as_mut() {
                        facts
                            .box_coercions
                            .push((expression as *const Expr as usize, depth));
                    }
                }
            }
        }
        Ty::Reference {
            access,
            inner,
            origin,
        }
    }
    fn check_field_visibility(&mut self, info: &StructInfo, operation: &str, span: Span) {
        let mut private: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for field in &info.fields {
            if !field.visible_in(&self.module) {
                private.entry(&field.module).or_default().push(&field.name);
            }
        }
        for (module, fields) in private {
            self.error(
                25,
                span,
                format!(
                    "cannot {operation} struct '{}' outside module '{module}': field(s) {} are private",
                    info.name,
                    fields.join(", ")
                ),
            );
        }
    }

    fn anonymous_record(&mut self, expr: &Expr, fields: &[FieldInit], expected: Option<&Ty>) -> Ty {
        if self.lowering && !self.array_allowed(expr) {
            self.error(
                17,
                expr.span,
                "anonymous record literals must be used as an owned value (binding initializer, assignment, argument, result or branch value); bind the record before projecting it",
            );
        }
        let table = Rc::clone(&self.table);
        let expected_record = match expected {
            Some(ty @ Ty::Struct(id, _)) if table.info(*id).module == "\0record" => {
                Some((ty.clone(), table.info(*id)))
            }
            Some(Ty::Error | Ty::Never) | None => None,
            Some(other) => {
                self.error(
                    2,
                    expr.span,
                    format!(
                        "anonymous record literal has no structural type matching expected {}",
                        name(other)
                    ),
                );
                return Ty::Error;
            }
        };

        let mut inferred = Vec::new();
        let mut diverges = false;
        let mut seen = HashSet::new();
        for init in fields {
            if !seen.insert(init.name.as_str()) {
                self.error(
                    23,
                    init.span,
                    format!("field '{}' is initialised more than once", init.name),
                );
                self.expr(&init.value, None);
                continue;
            }
            let declared = expected_record
                .as_ref()
                .and_then(|(_, info)| info.fields.iter().find(|field| field.name == init.name));
            if expected_record.is_some() && declared.is_none() {
                self.error(
                    23,
                    init.span,
                    format!("anonymous record shape has no field '{}'", init.name),
                );
            }
            let expected_field = declared.map(|field| field.ty.clone());
            let actual = self.aggregate_slot(&init.value, expected_field.as_ref(), None);
            diverges |= actual == Ty::Never;
            if let Some(want) = &expected_field {
                self.ensure(&actual, want, init.value.span);
            } else if matches!(actual, Ty::Reference { .. }) || actual == UNIT {
                self.error(
                    17,
                    init.value.span,
                    "an anonymous record field cannot store a reference or Unit",
                );
            } else if expected_record.is_none() && actual != Ty::Error && actual != Ty::Never {
                inferred.push((init.name.clone(), actual));
            }
        }
        if let Some((ty, info)) = expected_record {
            let missing: Vec<&str> = info
                .fields
                .iter()
                .filter(|field| !seen.contains(field.name.as_str()))
                .map(|field| field.name.as_str())
                .collect();
            if !missing.is_empty() {
                self.error(
                    23,
                    expr.span,
                    format!(
                        "missing field(s) in anonymous record: {}",
                        missing.join(", ")
                    ),
                );
            }
            ty
        } else if diverges {
            Ty::Never
        } else if inferred.len() == seen.len() {
            table.instantiate_record(inferred, expr.span)
        } else {
            Ty::Error
        }
    }

    /// `is_some()`, `is_none()`, `is_ok()` and `is_err()`: compiler-known
    /// predicates that read the variant tag of an `Option` or `Result`
    /// receiver (an owned place or a `borrow`/`share` reference) without
    /// moving it. `None` means the receiver is not an outcome type and the
    /// call falls through to ordinary field-call lookup.
    fn outcome_predicate(
        &mut self,
        expr: &Expr,
        base: &Expr,
        method: BuiltinMethod,
        arguments: &[Expr],
        receiver_hint: Option<Ty>,
    ) -> Option<Ty> {
        self.allow_array_value(base);
        let receiver = receiver_hint.unwrap_or_else(|| self.expr(base, None));
        if matches!(receiver, Ty::Error | Ty::Never) {
            return Some(receiver);
        }
        let inner = match &receiver {
            Ty::Reference { inner, .. } => inner.as_ref(),
            other => other,
        };
        let Ty::Enum(id, _) = inner else {
            return None;
        };
        let template = self.table.enum_template(*id).map(|template| template.id)?;
        let wants_option = matches!(method, BuiltinMethod::IsSome | BuiltinMethod::IsNone);
        let matches_receiver = match template {
            registry::TemplateId::Option => wants_option,
            registry::TemplateId::Result => !wants_option,
            _ => return None,
        };
        let name = method.name();
        if !arguments.is_empty() {
            self.error(
                10,
                expr.span,
                format!("{name}() expects 0 arguments, found {}", arguments.len()),
            );
            for argument in arguments {
                self.expr(argument, None);
            }
            return Some(Ty::Error);
        }
        if !matches_receiver {
            let found = self::name(inner);
            self.error(
                7,
                base.span,
                format!(
                    "{name}() requires a {} receiver, found {found}",
                    if wants_option {
                        "`T?`"
                    } else {
                        "`T ! E` or `T ?! E`"
                    }
                ),
            );
            return Some(Ty::Error);
        }
        Some(BOOL)
    }

    /// `base.field`: a field of a named place or an owned call result.
    fn field_read(&mut self, base: &Expr, field_name: &str, expr: &Expr) -> Ty {
        let temporary_owner = base.kind.is_range()
            || matches!(
                base.kind,
                ExprKind::Call { .. }
                    | ExprKind::Struct { .. }
                    | ExprKind::Tuple(_)
                    | ExprKind::If { .. }
                    | ExprKind::Match { .. }
                    | ExprKind::Block(_)
            );
        if self.lowering {
            match &base.kind {
                ExprKind::Path(path) if path.len() == 1 => {
                    self.index_base = base as *const Expr as usize;
                }
                // A sub-aggregate of a projection chain; its own arm
                // marks the root.
                ExprKind::Index { .. } | ExprKind::Field { .. } => {}
                ExprKind::Call { .. } => {}
                _ if temporary_owner => {
                    self.allow_array_value(base);
                }
                _ => self.error(
                    17,
                    base.span,
                    "field access is supported on named local structs and projections of them only; bind the struct to a local first",
                ),
            }
        }
        let base_ty = self.expr(base, None);
        let owned_aggregate = matches!(base_ty, Ty::Struct(..) | Ty::Tuple(..) | Ty::Box(_))
            || matches!(&base_ty, Ty::Reference { inner, .. }
                if matches!(inner.as_ref(), Ty::Struct(..) | Ty::Tuple(..) | Ty::Box(_)));
        let field_ty = self.field_read_on_ty(base_ty, field_name, expr);
        if self.lowering && temporary_owner && field_ty != Ty::Error && !owned_aggregate {
            self.error(
                17,
                base.span,
                "a temporary field receiver must be an owned aggregate",
            );
        }
        field_ty
    }

    fn field_read_on_ty(&mut self, base_ty: Ty, field_name: &str, expr: &Expr) -> Ty {
        // A struct reference (`borrow`/`share` parameter or binding) reads
        // its fields like its owner.
        let base_ty = match base_ty {
            Ty::Reference { inner, .. }
                if matches!(inner.as_ref(), Ty::Struct(..) | Ty::Tuple(..) | Ty::Box(_)) =>
            {
                *inner
            }
            other => other,
        };
        // A box lends its value: `b.f` reads field `f` of the boxed struct.
        let mut base_ty = base_ty;
        while let Ty::Box(inner) = base_ty {
            base_ty = *inner;
        }
        let base_ty_for_hint = base_ty.clone();
        match base_ty {
            Ty::Tuple(id, tuple_name, aliases) => {
                let info = self.table.info(id);
                let index = tuple_field_index(field_name, info.fields.len(), &aliases);
                let Some(index) = index else {
                    self.error(
                        24,
                        expr.span,
                        format!("tuple '{tuple_name}' has no field '{field_name}'"),
                    );
                    return Ty::Error;
                };
                if let Some(slots) = &mut self.assignment_slots {
                    slots.insert(expr as *const Expr as usize, index as u32);
                }
                if let Some(facts) = &mut self.facts {
                    facts.tuple_projections.push(TupleProjectionFact {
                        node_addr: expr as *const Expr as usize,
                        slot: index as u32,
                    });
                }
                with_tuple_aliases(
                    info.fields[index].ty.clone(),
                    aliases.nested[index].as_deref(),
                )
            }
            Ty::Struct(id, struct_name) => {
                let table = Rc::clone(&self.table);
                let info = &table.info(id);
                match info
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(index, field)| {
                        field.name == field_name
                            || (info.module == "\0tuple" && index.to_string() == field_name)
                    })
                    .map(|(_, field)| field)
                {
                    None => {
                        let provided = self
                            .generic_evidence
                            .iter()
                            .filter(|evidence| {
                                evidence.candidate.target == base_ty_for_hint
                                    && evidence.candidate.methods.contains_key(field_name)
                            })
                            .map(|evidence| {
                                format!("'{}: {}'", evidence.parameter, evidence.interface)
                            })
                            .collect::<Vec<_>>();
                        let message = match provided.as_slice() {
                            [] => self
                                .associated_function_hint(&base_ty_for_hint, field_name)
                                .unwrap_or_else(|| {
                                    format!("struct '{struct_name}' has no field '{field_name}'")
                                }),
                            [only] => format!(
                                "method '{field_name}' comes from the bound {only}; select it with `of`"
                            ),
                            _ => format!(
                                "method '{field_name}' is provided by the bounds {}; select one with `of Interface`",
                                provided.join(" and ")
                            ),
                        };
                        self.error(24, expr.span, message);
                        Ty::Error
                    }
                    Some(field) => {
                        if !field.visible_in(&self.module) {
                            self.error(
                                25,
                                expr.span,
                                format!(
                                    "field '{field_name}' of struct '{struct_name}' is private to module '{}'",
                                    field.module
                                ),
                            );
                        }
                        field.ty.clone()
                    }
                }
            }
            Ty::Never | Ty::Error => Ty::Error,
            other => {
                let message = self
                    .associated_function_hint(&other, field_name)
                    .unwrap_or_else(|| {
                        if matches!(other, Ty::Reference { .. }) {
                            "field access requires a struct value or a reference to one".to_owned()
                        } else {
                            format!(
                                "field access requires a struct value, found {}",
                                name(&other)
                            )
                        }
                    });
                self.error(24, expr.span, message);
                Ty::Error
            }
        }
    }
    fn option_inner_type(&mut self, ty: &Ty, span: Span, message: &str) -> Option<Ty> {
        if let Ty::Enum(id, _) = ty {
            if self.table.enum_template(*id).map(|t| t.id) == Some(registry::TemplateId::Option) {
                return Some(self.table.info(*id).variants[0].payload[0].clone());
            }
        }
        if !matches!(ty, Ty::Never | Ty::Error) {
            self.error(7, span, message);
        }
        None
    }

    fn wrap_optional_result(&self, ty: Ty, span: Span) -> (Ty, bool) {
        if matches!(ty, Ty::Never | Ty::Error) {
            return (ty, false);
        }
        if let Ty::Enum(id, _) = &ty {
            if self.table.enum_template(*id).map(|t| t.id) == Some(registry::TemplateId::Option) {
                return (ty, true);
            }
        }
        let option = self.table.instantiate_enum(
            registry::by_id(registry::TemplateId::Option),
            vec![ResolvedArgument::Type(ty)],
            span,
        );
        (option, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_inherent_method_call(
        &mut self,
        expr: &Expr,
        base: &Expr,
        receiver: Ty,
        name: &str,
        type_arguments: &[memobits_syntax::TypeArgument],
        arguments: &[Expr],
        expected: Option<&Ty>,
        id: Option<ExprId>,
        is_optional_chain: bool,
    ) -> Ty {
        let borrowed = matches!(
            receiver,
            Ty::Reference {
                access: IrAccess::Borrow,
                ..
            }
        );
        let referenced = matches!(receiver, Ty::Reference { .. });
        let receiver = read_type(receiver);
        // A box lends its value: the method is found on what it holds.
        let box_levels = box_depth(&receiver);
        let (receiver, boxed) = peel_boxes(receiver);
        use std::borrow::Cow;
        let available = self.extension_candidates.clone();
        let mut matching = Vec::new();
        for candidate in available.iter().filter(|candidate| {
            candidate.interface.is_none() && candidate.methods.contains_key(name)
        }) {
            if candidate.target == receiver {
                matching.push(Cow::Borrowed(candidate));
            } else if let Some(candidate) = self.specialize_inherent_candidate(candidate, &receiver)
            {
                matching.push(Cow::Owned(candidate));
            }
        }
        let applicable = matching
            .iter()
            .filter(|candidate| {
                candidate.visible
                    && (candidate.local
                        || candidate.interface.is_some()
                        || candidate.public_methods.contains(name))
            })
            .map(|candidate| candidate.as_ref())
            .collect::<Vec<_>>();
        if applicable.is_empty() && !matching.is_empty() {
            let hint = if matching.iter().any(|candidate| candidate.visible) {
                "declare the method with pub fn"
            } else {
                "declare the extension with pub extend and the method with pub fn"
            };
            self.error(
                7,
                expr.span,
                format!("matching inherent extension is private or inactive; {hint}"),
            );
            return Ty::Error;
        }
        if applicable.is_empty() {
            self.error(
                7,
                expr.span,
                format!(
                    "no visible inherent method '{}' for {}",
                    name,
                    self::name(&receiver)
                ),
            );
            return Ty::Error;
        }
        if applicable.len() > 1 {
            self.error(
                7,
                expr.span,
                format!("ambiguous inherent method '{}'", name),
            );
            return Ty::Error;
        }
        let candidate = applicable[0];
        let (receiver_access, mut parameters, mut result, _, mut function) =
            candidate.methods.get(name).cloned().unwrap();
        let declaration = candidate
            .generic_methods
            .iter()
            .find(|method| method.name == name);
        if boxed && receiver_access == Access::Owned {
            // A by-value method consumes the box and moves its
            // value into the call.
            if box_levels > 1 {
                self.error(
                    17,
                    base.span,
                    "a by-value method consumes one Box level; unbox the outer boxes first",
                );
                return Ty::Error;
            }
            let option = self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(receiver.clone())],
                expr.span,
            );
            if let (Some((facts, expression)), Some(option)) =
                (self.facts.as_mut().zip(id), ir_type(&option))
            {
                facts.match_unboxes.push((expression, option));
            }
        }
        if !is_optional_chain {
            if receiver_access == Access::Owned {
                if referenced && self.contains_string_owner(&receiver, &mut HashSet::new()) {
                    self.error(
                        17,
                        base.span,
                        "cannot consume a receiver through a reference",
                    );
                    return Ty::Error;
                }
                self.reject_extraction(base, &receiver);
            }
            if receiver_access == Access::Share && !self.check_share_receiver(base, borrowed) {
                return Ty::Error;
            }
        }
        if let Some(method) = declaration.filter(|method| !method.generic_parameters.is_empty()) {
            let Some((inferred, inferred_result, inferred_function)) = self.generic_method_call(
                expr,
                candidate,
                method,
                type_arguments,
                arguments,
                expected,
            ) else {
                return Ty::Error;
            };
            parameters = inferred;
            result = inferred_result;
            function = inferred_function;
        } else {
            if !type_arguments.is_empty() {
                self.error(
                    7,
                    expr.span,
                    "explicit generic arguments require a generic method",
                );
                return Ty::Error;
            }
            if let Some(method) = declaration.filter(|_| !candidate.generic_parameters.is_empty()) {
                function = self.request_receiver_method(candidate, method, function);
            }
            if parameters.len() != arguments.len() {
                self.error(
                    10,
                    expr.span,
                    format!(
                        "expected {} method arguments, found {}",
                        parameters.len(),
                        arguments.len()
                    ),
                );
            }
            for (argument, parameter) in arguments.iter().zip(&parameters) {
                self.check_call_argument(argument, Some(parameter), true);
            }
        }
        if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
            let mut function_parameters = vec![FunctionParameter {
                access: ir_access(receiver_access),
                reassignable: false,
                ty: candidate.target.clone(),
            }];
            function_parameters.extend(parameters.clone());
            let signature = match ir_scalar_function(&Ty::Function(
                function_parameters,
                Box::new(result.clone()),
                false,
                None,
            )) {
                Some(IrType::Function(signature)) => signature,
                _ => {
                    self.error(
                        7,
                        expr.span,
                        "inherent method signature is outside the executable type subset",
                    );
                    return Ty::Error;
                }
            };
            facts.selected_calls.push(SelectedCall {
                expression,
                function,
                receiver_access,
                signature,
            });
        }
        result
    }

    /// `Enum::Variant` naming a variant without payload of a payload-free enum.
    fn is_unit_variant_path(&self, expr: &Expr) -> bool {
        let ExprKind::Path(path) = &expr.kind else {
            return false;
        };
        matches!(self.variant_path(path, expr.span), Some((Ty::Enum(id, _), Some(_)))
            if self.is_payload_free_enum(id))
    }
    /// An enum none of whose variants carries a payload: automatically `Copy`
    /// and `PartialEq` (LANG-10).
    pub(super) fn is_payload_free_enum(&self, id: u32) -> bool {
        let info = self.table.info(id);
        !info.variants.is_empty()
            && info
                .variants
                .iter()
                .all(|variant| variant.payload.is_empty())
    }
    fn associated_function_hint(&self, ty: &Ty, field_name: &str) -> Option<String> {
        let mut current = ty;
        while let Ty::Reference { inner, .. } | Ty::Box(inner) = current {
            current = inner;
        }
        let raw_name = match current {
            Ty::Struct(_, name) | Ty::Enum(_, name) => name.split('<').next().unwrap_or(name),
            Ty::Primitive(name) => *name,
            _ => return None,
        };
        let short_name = raw_name.rsplit("::").next().unwrap_or(raw_name);
        let matches_fn = [raw_name, short_name].into_iter().any(|prefix| {
            let qualified = format!("{prefix}::{field_name}");
            self.functions.contains_key(&qualified)
                || self.generic_functions.contains_key(&qualified)
        }) || memobits_syntax::BUILTIN_ASSOCIATED_FUNCTIONS
            .iter()
            .any(|&(target, method)| target == short_name && method == field_name);
        matches_fn.then(|| {
            format!(
                "'{short_name}::{field_name}' is an associated function without `self`; call it as `{short_name}::{field_name}(...)`"
            )
        })
    }
    /// A named local of type `T?` with a primitive `T` (such as `u32?`): matching it in place copies the payload, so the local stays
    /// available instead of being consumed.
    fn copy_only_local_enum(&self, scrutinee: &Expr, ty: &Ty) -> bool {
        let (ExprKind::Path(path), Ty::Enum(id, _)) = (&scrutinee.kind, ty) else {
            return false;
        };
        path.len() == 1
            && self.lookup(&path[0]).is_some()
            && self
                .table
                .enum_template(*id)
                .is_some_and(|template| template.id == registry::TemplateId::Option)
            && self.table.info(*id).variants.iter().all(|variant| {
                variant
                    .payload
                    .iter()
                    .all(|payload| matches!(payload, Ty::Primitive(kind) if *kind != "Unit"))
            })
    }
    /// A path `Enum::Variant` (the enum possibly qualified or imported): the
    /// enum's type and the variant's index, `None` inside when the enum has no
    /// such variant. `None` overall when the path does not name an enum.
    fn variant_path(&self, path: &[String], span: Span) -> Option<(Ty, Option<u32>)> {
        let (variant, type_path) = path.split_last()?;
        if type_path.is_empty() {
            return None;
        }
        let written = Type {
            span,
            path: type_path.to_vec(),
            arguments: Vec::new(),
        };
        let resolved = self.table.resolve(&self.module, &written).ok()?;
        let Ty::Enum(id, _) = &resolved else {
            return None;
        };
        let index = self
            .table
            .info(*id)
            .variants
            .iter()
            .position(|candidate| &candidate.name == variant)
            .map(|index| index as u32);
        if index.is_none() {
            let qualified = self.qualified_function_path(path);
            let key = qualified.strip_prefix("self::").unwrap_or(&qualified);
            if self.associated_key(path).is_some()
                || self.qualified_functions.contains_key(key)
                || self.generic_functions.contains_key(key)
            {
                return None;
            }
        }
        Some((resolved, index))
    }
    /// A bare name can acquire an enum type from the other operand.
    /// Never reinterpret a lexical binding or an ordinary function.
    fn unbound_variant_name(&self, expr: &Expr) -> bool {
        let ExprKind::Path(path) = &expr.kind else {
            return false;
        };
        let [name] = path.as_slice() else {
            return false;
        };
        self.lookup(name).is_none()
            && !self.functions.contains_key(name)
            && !self.generic_functions.contains_key(name)
            && !self.generic_consts.contains_key(name)
            && !self.imports.contains_key(name)
    }

    fn contextual_variant(
        &self,
        path: &[String],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<(Ty, Option<u32>)> {
        if let Some((template, index)) = self.prelude_variant(path) {
            if let Some(as_ty @ Ty::Enum(id, _)) = expected {
                if self
                    .table
                    .enum_template(*id)
                    .is_some_and(|expected| expected.id == template.id)
                {
                    return Some((as_ty.clone(), Some(index as u32)));
                }
            }
        }
        if let (Some(as_ty @ Ty::Enum(id, _)), Some((variant, type_path))) =
            (expected, path.split_last())
        {
            if !type_path.is_empty() {
                let written = Type {
                    span,
                    path: type_path.to_vec(),
                    arguments: Vec::new(),
                };
                if self
                    .table
                    .generic_origin(*id)
                    .zip(self.table.generic_definition_key(&self.module, &written))
                    .is_some_and(|(expected, written)| expected == written)
                {
                    let info = self.table.info(*id);
                    let index = info
                        .variants
                        .iter()
                        .position(|candidate| &candidate.name == variant)
                        .map(|index| index as u32);
                    return Some((as_ty.clone(), index));
                }
            }
        }
        if let ([variant], Some(as_ty @ Ty::Enum(id, _))) = (path, expected) {
            // A bare variant is contextual only when an expected enum selects
            // it. Payload constructors are validated by their caller, and
            // ordinary names keep their lexical precedence.
            if self.lookup(variant).is_none()
                && !self.functions.contains_key(variant)
                && !self.generic_functions.contains_key(variant)
                && !self.generic_consts.contains_key(variant)
                && !self.imports.contains_key(variant)
            {
                let info = self.table.info(*id);
                if let Some(index) = info
                    .variants
                    .iter()
                    .position(|candidate| candidate.name == *variant)
                {
                    return Some((as_ty.clone(), Some(index as u32)));
                }
            }
        }
        self.variant_path(path, span)
    }

    fn prelude_variant(&self, path: &[String]) -> Option<(&'static Template, usize)> {
        let [name] = path else { return None };
        if self.lookup(name).is_some()
            || self.functions.contains_key(name)
            || self.imports.contains_key(name)
        {
            return None;
        }
        registry::variant(name)
    }

    /// An unqualified prelude constructor without a concrete instance in context.
    fn infer_variant(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        template: &Template,
        variant: usize,
        arguments: Option<&[Expr]>,
        expected: Option<&Ty>,
    ) -> Ty {
        let declared = &template.variants[variant];
        let payload = arguments.unwrap_or_default();
        if declared.payload.is_empty() && arguments.is_some() {
            self.error(
                28,
                expr.span,
                format!(
                    "variant '{}::{}' has no payload; write it without parentheses",
                    template.name, declared.name
                ),
            );
        } else if payload.len() != declared.payload.len() {
            self.error(
                if arguments.is_none() { 28 } else { 10 },
                expr.span,
                format!(
                    "variant '{}::{}' expects {} payload argument(s), found {}",
                    template.name,
                    declared.name,
                    declared.payload.len(),
                    payload.len()
                ),
            );
        } else if let Some(want) = expected.filter(|ty| !matches!(ty, Ty::Error | Ty::Never)) {
            self.error(
                2,
                expr.span,
                format!(
                    "variant '{}' belongs to {}, but expected {}",
                    declared.name,
                    template.name,
                    name(want)
                ),
            );
        } else {
            let mut inferred = vec![None; template.parameters.len()];
            for (argument, &index) in payload.iter().zip(declared.payload) {
                let actual = self.aggregate_slot(argument, None, None);
                if actual == Ty::Never {
                    self.record_variant(id, None, variant as u32);
                    return Ty::Never;
                }
                if actual == Ty::Error {
                    return Ty::Error;
                }
                if matches!(actual, Ty::Reference { .. }) {
                    let failure =
                        templates::unsupported_reference_argument(template, argument.span);
                    self.error(failure.code, failure.span, failure.message);
                    return Ty::Error;
                }
                if matches!(actual, Ty::Function(..)) || actual == UNIT {
                    self.error(
                        17,
                        argument.span,
                        format!("this {} payload type is not supported yet", template.name),
                    );
                    return Ty::Error;
                }
                if let Err(failure) = self.table.check_template_argument(
                    template,
                    template.parameters[index],
                    &actual,
                    argument.span,
                ) {
                    self.error(failure.code, failure.span, failure.message);
                    return Ty::Error;
                }
                inferred[index] = Some(ResolvedArgument::Type(actual));
            }
            if let Some(resolved) = inferred.into_iter().collect() {
                let ty = self.table.instantiate_enum(template, resolved, expr.span);
                let Ty::Enum(enum_id, _) = ty else {
                    unreachable!("enum template instantiation")
                };
                self.record_variant(id, Some(TypeId(enum_id)), variant as u32);
                return ty;
            }
            self.error(
                2,
                expr.span,
                format!(
                    "cannot determine {}'s outcome type; provide a '{}' annotation",
                    declared.name,
                    template.annotation()
                ),
            );
            return Ty::Error;
        }
        for argument in payload {
            self.allow_array_value(argument);
            self.expr(argument, None);
        }
        Ty::Error
    }

    fn record_variant(&mut self, id: Option<ExprId>, enum_id: Option<TypeId>, variant: u32) {
        if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
            facts.variant_uses.push(VariantUse {
                expression,
                enum_id,
                variant,
            });
        }
    }
    fn variant_visible(
        &mut self,
        path: &[String],
        span: Span,
        enum_id: u32,
        info: &StructInfo,
    ) -> bool {
        if path.len() == 1
            && info.module != self.module
            && !info.module.starts_with('\0')
            && self.table.enum_template(enum_id).is_none()
            && !self.table.imports_enum(&self.module, enum_id)
        {
            self.error(
                5,
                span,
                format!(
                    "import the expected enum or qualify the variant '{}::{}'",
                    info.name, path[0]
                ),
            );
            return false;
        }
        true
    }

    /// A variant written without arguments. Variants with a payload need the
    /// call form (TE028).
    fn unit_variant(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        path: &[String],
        enum_ty: Ty,
        variant: Option<u32>,
    ) -> Ty {
        let Ty::Enum(enum_id, _) = &enum_ty else {
            unreachable!("variant paths name enums")
        };
        let table = Rc::clone(&self.table);
        let info = &table.info(*enum_id);
        let Some(variant) = variant else {
            self.error(
                28,
                expr.span,
                format!(
                    "enum '{}' has no variant '{}'",
                    info.name,
                    path[path.len() - 1]
                ),
            );
            return Ty::Error;
        };
        if !self.variant_visible(path, expr.span, *enum_id, info) {
            return Ty::Error;
        }
        let declared = &info.variants[variant as usize];
        if !declared.payload.is_empty() {
            self.error(
                28,
                expr.span,
                format!(
                    "variant '{}::{}' carries {} payload value(s); construct it as {}::{}(...)",
                    info.name,
                    declared.name,
                    declared.payload.len(),
                    info.name,
                    declared.name
                ),
            );
            return Ty::Error;
        }
        if self.lowering && !self.array_allowed(expr) {
            self.error(
                17,
                expr.span,
                "enum values must be used as an owned value (binding initializer, assignment, argument, result, field, element or branch value); they cannot be a temporary",
            );
        }
        self.record_variant(id, Some(TypeId(*enum_id)), variant);
        enum_ty
    }
    /// `Enum::Variant(payload...)`: arity and payload types are checked like a
    /// call; arguments are owned-value positions evaluated left to right.
    fn variant_call(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        arguments: &[Expr],
        enum_ty: Ty,
        variant: Option<u32>,
    ) -> Ty {
        let Ty::Enum(enum_id, _) = &enum_ty else {
            unreachable!("variant paths name enums")
        };
        let table = Rc::clone(&self.table);
        let info = &table.info(*enum_id);
        let ExprKind::Call { callee, .. } = &expr.kind else {
            unreachable!("variant calls are calls")
        };
        let ExprKind::Path(path) = &callee.kind else {
            unreachable!("variant calls have path callees")
        };
        let Some(variant) = variant else {
            for argument in arguments {
                self.expr(argument, None);
            }
            self.error(
                28,
                callee.span,
                format!(
                    "enum '{}' has no variant '{}'",
                    info.name,
                    path[path.len() - 1]
                ),
            );
            return Ty::Error;
        };
        if !self.variant_visible(path, callee.span, *enum_id, info) {
            return Ty::Error;
        }
        let declared = &info.variants[variant as usize];
        if declared.payload.is_empty() {
            for argument in arguments {
                self.expr(argument, None);
            }
            self.error(
                28,
                expr.span,
                format!(
                    "variant '{}::{}' has no payload; write it without parentheses",
                    info.name, declared.name
                ),
            );
            return enum_ty;
        }
        if declared.payload.len() != arguments.len() {
            self.error(
                10,
                expr.span,
                format!(
                    "variant '{}::{}' expects {} argument(s), found {}",
                    info.name,
                    declared.name,
                    declared.payload.len(),
                    arguments.len()
                ),
            );
        }
        let mut diverges = false;
        for (index, argument) in arguments.iter().enumerate() {
            let want = declared.payload.get(index);
            let actual = self.aggregate_slot(argument, want, None);
            if let Some(want) = want {
                if matches!(want, Ty::Reference { .. })
                    && !matches!(
                        actual,
                        Ty::Reference {
                            access: IrAccess::Borrow,
                            ..
                        } | Ty::Never
                            | Ty::Error
                    )
                {
                    self.error(
                        17,
                        argument.span,
                        "Some requires a borrow reference for (borrow T)?",
                    );
                } else {
                    self.ensure(&actual, want, argument.span);
                }
            }
            diverges |= actual == Ty::Never;
        }
        self.record_variant(id, Some(TypeId(*enum_id)), variant);
        if diverges {
            Ty::Never
        } else {
            enum_ty
        }
    }
    /// `match scrutinee { pattern => body, ... }`. Patterns nest to any depth
    /// over enum variants and tuples, with `_` and bindings in any position.
    /// An owned scrutinee is consumed and each arm binds owned payload locals;
    /// a scrutinee that cannot be moved (a reference, an element or field
    /// place) is matched in place and binds copies of primitives and
    /// read-only references to aggregates. Arms are checked with a pattern
    /// matrix: an arm no value reaches is unreachable (TE032) and the match
    /// must cover every value (TE031, naming uncovered example patterns).
    /// Read a pattern binding's declared type without checking the arm early.
    fn match_pattern_binding_type(
        &self,
        pattern: &Pattern,
        expected: &Ty,
        name: &str,
    ) -> Option<Ty> {
        match &pattern.kind {
            PatternKind::Binding(binding) if binding == name => {
                if self
                    .contextual_variant(std::slice::from_ref(binding), pattern.span, Some(expected))
                    .is_some()
                    || self
                        .prelude_variant(std::slice::from_ref(binding))
                        .is_some()
                {
                    None
                } else {
                    Some(expected.clone())
                }
            }
            PatternKind::At {
                binding,
                pattern: nested,
            } => {
                if binding == name {
                    Some(expected.clone())
                } else {
                    self.match_pattern_binding_type(nested, expected, name)
                }
            }
            PatternKind::Variant { path, slots } => {
                let (resolved, Some(variant)) =
                    self.contextual_variant(path, pattern.span, Some(expected))?
                else {
                    return None;
                };
                if &resolved != expected {
                    return None;
                }
                let Ty::Enum(id, _) = expected else {
                    return None;
                };
                let info = self.table.info(*id);
                let payload = &info.variants.get(variant as usize)?.payload;
                if payload.len() != slots.len() {
                    return None;
                }
                slots
                    .iter()
                    .zip(payload)
                    .find_map(|(slot, ty)| self.match_pattern_binding_type(slot, ty, name))
            }
            PatternKind::Tuple(slots) => {
                let Ty::Tuple(id, _, _) = expected else {
                    return None;
                };
                let info = self.table.info(*id);
                if slots.len() != info.fields.len() {
                    return None;
                }
                slots.iter().zip(&info.fields).find_map(|(slot, field)| {
                    self.match_pattern_binding_type(slot, &field.ty, name)
                })
            }
            PatternKind::Struct { ty, fields, .. } => {
                let Ty::Struct(id, _) = expected else {
                    return None;
                };
                if self.table.resolve(&self.module, ty).ok().as_ref() != Some(expected) {
                    return None;
                }
                let info = self.table.info(*id);
                fields.iter().find_map(|field| {
                    let ty = &info
                        .fields
                        .iter()
                        .find(|declared| declared.name == field.field)?
                        .ty;
                    self.match_pattern_binding_type(&field.pattern, ty, name)
                })
            }
            PatternKind::Or(alternatives) => {
                let mut types = alternatives.iter().map(|alternative| {
                    self.match_pattern_binding_type(alternative, expected, name)
                });
                let ty = types.next()??;
                types.all(|other| other.as_ref() == Some(&ty)).then_some(ty)
            }
            _ => None,
        }
    }

    /// Look ahead for a fixed numeric type before defaulting a leading
    /// literal. Do not check arm expressions out of order: lowering consumes
    /// their expression and binding facts in source order.
    fn match_numeric_context(&self, arms: &[MatchArm], column: Option<&Ty>) -> Option<Ty> {
        fn tail(expr: &Expr) -> &Expr {
            match &expr.kind {
                ExprKind::Block(block) if block.statements.is_empty() => {
                    block.tail.as_deref().map_or(expr, tail)
                }
                ExprKind::Unary { operator, operand }
                    if operator == "-" && matches!(operand.kind, ExprKind::Number(_)) =>
                {
                    operand
                }
                _ => expr,
            }
        }

        let ExprKind::Number(first) = &tail(&arms.first()?.body).kind else {
            return None;
        };
        if first.suffix.is_some() {
            return None;
        }
        let arm = arms.iter().skip(1).find(|arm| {
            !matches!(&tail(&arm.body).kind, ExprKind::Number(raw)
                if raw.suffix.is_none() && raw.is_float() == first.is_float())
        })?;
        let ty = match &tail(&arm.body).kind {
            ExprKind::Number(raw) => Ty::Primitive(raw.suffix?),
            ExprKind::TypedNumber { ty, .. } | ExprKind::Cast { target: ty, .. }
                if ty.arguments.is_empty() && ty.path.len() == 1 =>
            {
                typetable::primitive(&ty.path[0])?
            }
            ExprKind::Call {
                callee,
                type_arguments,
                interface,
                arguments,
                ..
            } if type_arguments.is_empty() && interface.is_none() => {
                if let ExprKind::Field { base, name } = &callee.kind {
                    let ExprKind::Path(path) = &base.kind else {
                        return None;
                    };
                    let [base_name] = path.as_slice() else {
                        return None;
                    };
                    let receiver = if pattern_binds(&arm.pattern, base_name) {
                        self.match_pattern_binding_type(&arm.pattern, column?, base_name)?
                    } else {
                        self.scopes
                            .iter()
                            .rev()
                            .find_map(|scope| scope.get(base_name))?
                            .ty
                            .clone()
                    };
                    let (receiver, _) = peel_boxes(read_type(receiver));
                    let matching: Vec<_> = self
                        .extension_candidates
                        .iter()
                        .filter(|candidate| {
                            candidate.interface.is_none() && candidate.methods.contains_key(name)
                        })
                        .collect();
                    if name == "len"
                        && arguments.is_empty()
                        && matches!(receiver, Ty::String | Ty::List(_) | Ty::Array(_, _))
                        && matching.is_empty()
                    {
                        Ty::Primitive("u32")
                    } else {
                        // Generic candidates may specialize to this receiver and change
                        // selection; leave those to ordinary ordered checking.
                        if !matches!(receiver, Ty::Struct(..) | Ty::Enum(..)) || name == "to_u32" {
                            return None;
                        }
                        if matching
                            .iter()
                            .any(|candidate| candidate.generic_target.is_some())
                        {
                            return None;
                        }
                        let mut applicable = matching.into_iter().filter(|candidate| {
                            candidate.target == receiver
                                && candidate.visible
                                && (candidate.local || candidate.public_methods.contains(name))
                        });
                        let candidate = applicable.next()?;
                        if applicable.next().is_some()
                            || candidate.generic_methods.iter().any(|method| {
                                method.name == *name && !method.generic_parameters.is_empty()
                            })
                        {
                            return None;
                        }
                        candidate.methods.get(name)?.2.clone()
                    }
                } else {
                    let ExprKind::Path(path) = &callee.kind else {
                        return None;
                    };
                    let [callee_name] = path.as_slice() else {
                        return None;
                    };
                    if pattern_binds(&arm.pattern, callee_name)
                        || self
                            .scopes
                            .iter()
                            .rev()
                            .any(|scope| scope.contains_key(callee_name))
                    {
                        return None;
                    }
                    let Ty::Function(_, result, _, _) = self.functions.get(callee_name)? else {
                        return None;
                    };
                    (**result).clone()
                }
            }
            ExprKind::Path(path) if path.len() == 1 && pattern_binds(&arm.pattern, &path[0]) => {
                self.match_pattern_binding_type(&arm.pattern, column?, &path[0])?
            }
            ExprKind::Path(path) if path.len() == 1 && !pattern_binds(&arm.pattern, &path[0]) => {
                self.scopes
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(&path[0]))?
                    .ty
                    .clone()
            }
            _ => return None,
        };
        let compatible_literal = if first.is_float() {
            floating(&ty)
        } else {
            integer(&ty)
        };
        compatible_literal.then_some(ty)
    }

    /// Probe later arms in isolated checker state. A unique primitive context
    /// constrains leading untyped literals; ambiguous expressions keep their
    /// existing default. No probe facts or specializations reach lowering.
    fn probe_match_numeric_context(
        &self,
        arms: &[MatchArm],
        column: Option<&Ty>,
        borrowed: bool,
    ) -> Option<Ty> {
        if self.match_probe_depth >= 4 {
            return None;
        }
        fn literal(expr: &Expr) -> Option<&memobits_syntax::NumberLiteral> {
            match &expr.kind {
                ExprKind::Number(number) => Some(number),
                ExprKind::Unary { operator, operand } if operator == "-" => literal(operand),
                ExprKind::Block(block) if block.statements.is_empty() => {
                    literal(block.tail.as_deref()?)
                }
                _ => None,
            }
        }
        fn untyped_arithmetic(expr: &Expr) -> bool {
            match &expr.kind {
                ExprKind::Number(number) => number.suffix.is_none(),
                ExprKind::Unary { operator, operand } if operator == "-" => {
                    untyped_arithmetic(operand)
                }
                ExprKind::Binary {
                    left,
                    operator,
                    right,
                } if matches!(
                    operator.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
                ) =>
                {
                    untyped_arithmetic(left) && untyped_arithmetic(right)
                }
                ExprKind::Block(block) if block.statements.is_empty() => {
                    block.tail.as_deref().is_some_and(untyped_arithmetic)
                }
                ExprKind::If {
                    then_branch,
                    else_branch: Some(other),
                    ..
                } => {
                    then_branch.statements.is_empty()
                        && then_branch.tail.as_deref().is_some_and(untyped_arithmetic)
                        && untyped_arithmetic(other)
                }
                ExprKind::Match { arms, .. } => {
                    arms.iter().all(|arm| untyped_arithmetic(&arm.body))
                }
                _ => false,
            }
        }
        let first = literal(&arms.first()?.body)?;
        if first.suffix.is_some() {
            return None;
        }
        let column = column?;
        let candidates: &[&str] = if first.is_float() {
            &["f32", "f64"]
        } else {
            &["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"]
        };
        for arm in arms.iter().skip(1) {
            if literal(&arm.body).is_some_and(|number| {
                number.suffix.is_none() && number.is_float() == first.is_float()
            }) || untyped_arithmetic(&arm.body)
            {
                continue;
            }
            let mut accepted = Vec::new();
            let mut diverges = false;
            for candidate in candidates {
                let mut probe = self.clone();
                probe.match_probe_depth += 1;
                probe.table = Rc::new((*self.table).clone());
                probe.specialization_registry = self
                    .specialization_registry
                    .as_ref()
                    .map(|registry| Rc::new(RefCell::new(registry.borrow().clone())));
                owned_fn::set_table(Rc::clone(&probe.table));
                let before = probe.diagnostics.len();
                probe.scopes.push(HashMap::new());
                let mut tainted = false;
                probe.check_pattern(
                    &arm.pattern,
                    column,
                    borrowed,
                    true,
                    &mut Vec::new(),
                    &mut tainted,
                );
                if arm.mutable {
                    probe.enable_pattern_mutation();
                }
                let expected = Ty::Primitive(candidate);
                let actual = probe.expr(&arm.body, Some(&expected));
                let clean = !tainted && probe.diagnostics.len() == before;
                diverges |= clean && actual == Ty::Never;
                let good = clean && actual == expected;
                owned_fn::set_table(Rc::clone(&self.table));
                if good {
                    accepted.push(expected);
                }
                if accepted.len() > 1 {
                    break;
                }
            }
            if let [result] = accepted.as_slice() {
                return Some(result.clone());
            }
            if accepted.is_empty() && !diverges {
                return None;
            }
        }
        None
    }

    fn match_expr(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        scrutinee: &Expr,
        arms: &[MatchArm],
        expected: Option<&Ty>,
    ) -> Ty {
        self.allow_array_value(scrutinee);
        let coalescing = has_marker(arms, COALESCE);
        let context = expected
            .filter(|ty| coalescing && !matches!(ty, Ty::Error | Ty::Never))
            .map(|ty| {
                self.table.instantiate_enum(
                    registry::by_id(registry::TemplateId::Option),
                    vec![ResolvedArgument::Type(ty.clone())],
                    scrutinee.span,
                )
            });
        let scrutinee_ty = self.expr(scrutinee, context.as_ref());
        if coalescing {
            match read_type(scrutinee_ty.clone()) {
                Ty::Enum(id, _)
                    if self
                        .table
                        .enum_template(id)
                        .is_some_and(|t| t.id == registry::TemplateId::Option) => {}
                Ty::Never | Ty::Error => {}
                other => {
                    self.error(
                        29,
                        scrutinee.span,
                        format!(
                            "left operand of `??` must be optional, found {}",
                            name(&other)
                        ),
                    );
                    return Ty::Error;
                }
            }
        }
        // A box lends its value: a borrowed box is matched through a borrow of
        // what it holds, an owned one by its (moved or placed) contents.
        let mut owned_box = false;
        let mut nested_box = false;
        let mut box_scrutinee = false;
        let scrutinee_ty = match scrutinee_ty {
            Ty::Reference {
                access,
                inner,
                origin,
            } if matches!(inner.as_ref(), Ty::Box(_)) => {
                let mut peeled = *inner;
                while let Ty::Box(next) = peeled {
                    peeled = *next;
                }
                box_scrutinee = true;
                Ty::Reference {
                    access,
                    inner: Box::new(peeled),
                    origin,
                }
            }
            Ty::Box(inner) => {
                let mut peeled = *inner;
                while let Ty::Box(next) = peeled {
                    peeled = *next;
                    nested_box = true;
                }
                owned_box = true;
                box_scrutinee = true;
                peeled
            }
            other => other,
        };
        if box_scrutinee {
            let inside = match &scrutinee_ty {
                Ty::Reference { inner, .. } => inner.as_ref(),
                other => other,
            };
            if !matches!(inside, Ty::Enum(..) | Ty::Tuple(..) | Ty::Struct(..)) {
                self.error(
                    29,
                    scrutinee.span,
                    "`match` on a Box requires an enum or tuple inside the box",
                );
                return Ty::Error;
            }
        }
        let table = Rc::clone(&self.table);
        // The matched type: an enum or a tuple (behind the reference, if any).
        let mut column: Option<Ty> = None;
        // A scrutinee that cannot be moved (a reference, or an element or field
        // place) is matched in place: payload bindings borrow the payload.
        let mut borrowed = false;
        match &scrutinee_ty {
            Ty::Enum(..) | Ty::Tuple(..) | Ty::Struct(..) => {
                borrowed = matches!(
                    scrutinee.kind,
                    ExprKind::Index { .. } | ExprKind::Field { .. }
                ) || self.copy_only_local_enum(scrutinee, &scrutinee_ty);
                column = Some(scrutinee_ty.clone());
            }
            // Integers, floats, bool, char and strings are matched in place:
            // nothing is moved, and a binding copies the value (a string
            // binding is a read-only reference).
            Ty::Primitive(kind) if *kind != "Unit" && !is_try_match(arms) => {
                borrowed = true;
                column = Some(scrutinee_ty.clone());
            }
            Ty::String if !is_try_match(arms) => {
                borrowed = true;
                column = Some(Ty::String);
            }
            Ty::Reference { inner, .. }
                if matches!(inner.as_ref(), Ty::Enum(..) | Ty::Tuple(..) | Ty::Struct(..))
                    || (!is_try_match(arms)
                        && (matches!(inner.as_ref(), Ty::String)
                            || matches!(inner.as_ref(), Ty::Primitive(kind) if *kind != "Unit"))) =>
            {
                borrowed = true;
                column = Some((**inner).clone());
            }
            Ty::Never | Ty::Error => {}
            other if is_try_match(arms) => self.error(
                29,
                scrutinee.span,
                format!(
                    "`try` requires a `T ! E` or `T?` value, found {}",
                    name(other)
                ),
            ),
            other => self.error(
                29,
                scrutinee.span,
                format!(
                    "`match` requires an enum, struct, tuple, integer, bool, char or string value, found {}",
                    name(other)
                ),
            ),
        }
        let signature = {
            let table = Rc::clone(&table);
            move |ty: &Ty| -> Option<Vec<Vec<Ty>>> {
                match ty.clone().unboxed() {
                    Ty::Enum(id, _) => Some(
                        table
                            .info(id)
                            .variants
                            .iter()
                            .map(|variant| variant.payload.clone())
                            .collect(),
                    ),
                    Ty::Tuple(id, ..) => Some(vec![table
                        .info(id)
                        .fields
                        .iter()
                        .map(|field| field.ty.clone())
                        .collect()]),
                    Ty::Struct(id, _) => Some(vec![table
                        .info(id)
                        .fields
                        .iter()
                        .map(|field| field.ty.clone())
                        .collect()]),
                    // `false` and `true`.
                    Ty::Primitive("bool") => Some(vec![Vec::new(), Vec::new()]),
                    _ => None,
                }
            }
        };
        let mut matrix: Vec<Vec<patterns::Pat>> = Vec::new();
        let mut irrefutable_seen = false;
        let mut tainted = false;
        let mut result: Option<Ty> = None;
        let mut facts = Vec::new();
        let is_try = is_try_match(arms);
        let consuming = !borrowed && column.is_some();
        let numeric_context = if expected.is_none() && !is_try {
            self.match_numeric_context(arms, column.as_ref())
                .or_else(|| self.probe_match_numeric_context(arms, column.as_ref(), borrowed))
        } else {
            None
        };
        for arm in arms {
            self.scopes.push(HashMap::new());
            let mut arm_tainted = false;
            let pattern = self.check_pattern(
                &arm.pattern,
                column.as_ref().unwrap_or(&Ty::Error),
                borrowed,
                true,
                &mut Vec::new(),
                &mut arm_tainted,
            );
            if arm.mutable {
                self.enable_pattern_mutation();
            }
            tainted |= arm_tainted;
            if let (Some(column), false) = (&column, arm_tainted) {
                let row = vec![patterns::Pat::from_fact(&pattern)];
                let top_level_wildcard = matches!(row[0], patterns::Pat::Wild);
                if !patterns::is_useful(&signature, &matrix, &row, std::slice::from_ref(column)) {
                    let message = if irrefutable_seen {
                        "unreachable match arm: an earlier `_` arm already matches every variant"
                            .to_string()
                    } else if top_level_wildcard {
                        "unreachable `_` arm: every variant is already matched by an earlier arm"
                            .to_string()
                    } else if let (MatchPattern::Variant { variant, args }, Ty::Enum(..)) =
                        (&pattern, column)
                    {
                        if args.iter().all(|arg| {
                            matches!(arg, MatchPattern::Wildcard | MatchPattern::Bind(_))
                        }) {
                            format!(
                                "unreachable match arm: variant '{}' is already matched by an earlier arm",
                                patterns::TableNames(&table).variant_name(column, *variant)
                            )
                        } else {
                            format!(
                                "unreachable match arm: pattern `{}` is already matched by earlier arms",
                                render_pattern(&arm.pattern)
                            )
                        }
                    } else {
                        format!(
                            "unreachable match arm: pattern `{}` is already matched by earlier arms",
                            render_pattern(&arm.pattern)
                        )
                    };
                    self.error(32, arm.pattern.span, message);
                }
                // A guarded arm may fail its guard, so it covers nothing.
                if arm.guard.is_none() {
                    irrefutable_seen |= top_level_wildcard;
                    matrix.push(row);
                }
            }
            let guard_alternatives = match &arm.guard {
                Some(guard) => self.check_guard(guard, &pattern, consuming && !arm_tainted),
                None => Vec::new(),
            };
            facts.push(MatchArmFact {
                alternatives: pattern.alternatives(),
                pattern,
                guarded: arm.guard.is_some(),
                guard_alternatives,
            });
            let arm_expected = expected
                .or(result.as_ref().filter(|ty| **ty != Ty::Never))
                .or(numeric_context.as_ref());
            let ty = self.expr(&arm.body, arm_expected);
            if arm.must_diverge && !matches!(ty, Ty::Never | Ty::Error) {
                self.error(13, arm.body.span, "a pattern binding `else` must exit the current scope (return, break or continue)");
            }
            self.reject_extraction(&arm.body, &ty);
            self.scopes.pop();
            if matches!(ty, Ty::Reference { .. })
                || (self.table.is_borrow_option(&ty) && !self.is_borrow_string_option(&ty))
            {
                self.error(
                    17,
                    arm.body.span,
                    "reference-valued match arm results are not supported; use a pattern binding with else to keep the loan in scope",
                );
            }
            result = Some(match result.take() {
                None => ty,
                Some(previous) => {
                    if !compatible(&ty, &previous) && !compatible(&previous, &ty) {
                        let message = if coalescing {
                            format!(
                                "`??` fallback must produce {}, found {}",
                                name(&previous),
                                name(&ty)
                            )
                        } else if is_try {
                            format!(
                                "`try` handler must produce {} or exit (return, break, continue), found {}",
                                name(&previous),
                                name(&ty)
                            )
                        } else {
                            format!(
                                "match arms have incompatible types: {} and {}",
                                name(&previous),
                                name(&ty)
                            )
                        };
                        self.error(13, arm.body.span, message);
                        Ty::Error
                    } else if previous == Ty::Never {
                        ty
                    } else {
                        previous
                    }
                }
            });
        }
        if let (Some(column), false) = (&column, tainted) {
            let uncovered = patterns::missing(
                &signature,
                &matrix,
                std::slice::from_ref(column),
                MAX_MISSING_PATTERNS,
            );
            if !uncovered.is_empty() {
                let names = patterns::TableNames(&table);
                let examples: Vec<String> = uncovered
                    .iter()
                    .map(|witness| format!("`{}`", patterns::render(&witness[0], &names)))
                    .collect();
                let message = if examples == ["`_`"] {
                    "non-exhaustive match: literal patterns do not cover every value; add a `_` arm or a binding arm"
                        .to_string()
                } else {
                    let guards = if arms.iter().any(|arm| arm.guard.is_some()) {
                        " (arms with an `if` guard do not count)"
                    } else {
                        ""
                    };
                    format!(
                        "non-exhaustive match: missing {}{guards}; add arms for them or a `_` arm",
                        examples.join(", ")
                    )
                };
                self.error(31, expr.span, message);
            }
        }
        if owned_box && !borrowed {
            if nested_box {
                self.error(
                    17,
                    scrutinee.span,
                    "an owned match consumes one Box level; unbox the outer boxes first",
                );
                return Ty::Error;
            }
            let option = self.table.instantiate_enum(
                registry::by_id(registry::TemplateId::Option),
                vec![ResolvedArgument::Type(scrutinee_ty.clone())],
                scrutinee.span,
            );
            if let (Some((facts_out, expression)), Some(option)) =
                (self.facts.as_mut().zip(id), ir_type(&option))
            {
                facts_out.match_unboxes.push((expression, option));
            }
        }
        if let Some((facts_out, expression)) = self.facts.as_mut().zip(id) {
            facts_out.matches.push(MatchFact {
                expression,
                borrowed,
                arms: facts,
            });
        }
        if scrutinee_ty == Ty::Never {
            return Ty::Never;
        }
        result.unwrap_or(Ty::Error)
    }
    /// Check an arm's `if` guard in the arm scope. In a consuming match the
    /// guard must not move bound payloads (the arm may still fail), so it
    /// sees guard-phase twins of the bindings: primitives are copied and
    /// everything else is a read-only reference. Returns the arm's
    /// alternatives rewritten onto those twins (empty when no twins are
    /// needed).
    fn check_guard(
        &mut self,
        guard: &Expr,
        pattern: &MatchPattern,
        twins: bool,
    ) -> Vec<MatchPattern> {
        let mut rewritten = Vec::new();
        if twins {
            let mut originals: Vec<(String, Binding)> = self
                .scopes
                .last()
                .map(|scope| {
                    scope
                        .iter()
                        .map(|(name, binding)| (name.clone(), binding.clone()))
                        .collect()
                })
                .unwrap_or_default();
            // Allocate guard locals in the original pattern's binding order.
            // Scope hash order would otherwise leak into Wasm local indices.
            originals.sort_unstable_by_key(|(_, binding)| binding.id.map(|id| id.0));
            let mut scope = HashMap::new();
            let mut map: HashMap<String, Option<LocalId>> = HashMap::new();
            for (name, binding) in originals {
                let addr = binding.origin + 1;
                let ty = if matches!(binding.ty, Ty::Primitive(_)) {
                    binding.ty.clone()
                } else {
                    Ty::Reference {
                        access: IrAccess::Borrow,
                        inner: Box::new(binding.ty.clone()),
                        origin: ReferenceOrigin::Binding(addr),
                    }
                };
                let local =
                    self.register_local(&name, &ty, false, IrAccess::Owned, guard.span, addr);
                map.insert(name.clone(), local);
                scope.insert(
                    name,
                    Binding {
                        closure: None,
                        ty,
                        mutable: false,
                        access: IrAccess::Owned,
                        id: local,
                        origin: addr,
                    },
                );
            }
            let locals: Vec<LocalFact> = self
                .facts
                .as_ref()
                .map(|facts| facts.locals.clone())
                .unwrap_or_default();
            rewritten = pattern
                .alternatives()
                .into_iter()
                .map(|mut alternative| {
                    alternative.rebind(&locals, &map);
                    alternative
                })
                .collect();
            self.scopes.push(scope);
        }
        let condition = read_type(self.expr(guard, Some(&BOOL)));
        self.ensure(&condition, &BOOL, guard.span);
        if twins {
            self.scopes.pop();
        }
        rewritten
    }
    /// A numeric, bool, char or string pattern against the type it matches.
    fn check_literal_pattern(
        &mut self,
        literal: &Expr,
        expected: &Ty,
        span: Span,
        tainted: &mut bool,
    ) -> MatchPattern {
        let mut fail = |this: &mut Self, message: String| {
            this.error(30, span, message);
            *tainted = true;
            MatchPattern::Wildcard
        };
        if matches!(expected, Ty::Error | Ty::Never) {
            *tainted = true;
            return MatchPattern::Wildcard;
        }
        let (negative, core) = match &literal.kind {
            ExprKind::Unary { operator, operand } if operator == "-" => (true, operand.as_ref()),
            _ => (false, literal),
        };
        let text = literal_text(literal);
        match &core.kind {
            ExprKind::Number(_) | ExprKind::TypedNumber { .. } => {
                let (raw, fixed) = match &core.kind {
                    ExprKind::Number(raw) => (raw.replace('_', ""), raw.suffix.map(str::to_owned)),
                    ExprKind::TypedNumber { raw, ty } => (raw.clone(), ty.path.first().cloned()),
                    _ => unreachable!(),
                };
                let Ty::Primitive(kind) = expected else {
                    return fail(
                        self,
                        format!(
                            "numeric pattern `{text}` cannot match a value of type '{}'",
                            name(expected)
                        ),
                    );
                };
                if floating(expected) {
                    if !raw.contains(['.', 'e', 'E'])
                        && !matches!(fixed.as_deref(), Some("f32" | "f64"))
                    {
                        return fail(
                            self,
                            format!(
                                "integer pattern `{text}` cannot match a value of type '{kind}'"
                            ),
                        );
                    }
                    if fixed.as_deref().is_some_and(|fixed| fixed != *kind) {
                        return fail(
                            self,
                            format!(
                                "pattern `{text}` is {}, but the value being matched has type '{kind}'",
                                fixed.unwrap()
                            ),
                        );
                    }
                    let canonical = if *kind == "f32" {
                        let Ok(mut value) = raw.parse::<f32>() else {
                            return fail(
                                self,
                                format!("float pattern `{text}` does not fit {kind}"),
                            );
                        };
                        if negative {
                            value = -value;
                        }
                        if !value.is_finite() {
                            return fail(self, format!("float pattern `{text}` must be finite"));
                        }
                        if value == 0.0 {
                            "0.0".into()
                        } else {
                            format!("{value:?}")
                        }
                    } else {
                        let Ok(mut value) = raw.parse::<f64>() else {
                            return fail(
                                self,
                                format!("float pattern `{text}` does not fit {kind}"),
                            );
                        };
                        if negative {
                            value = -value;
                        }
                        if !value.is_finite() {
                            return fail(self, format!("float pattern `{text}` must be finite"));
                        }
                        if value == 0.0 {
                            "0.0".into()
                        } else {
                            format!("{value:?}")
                        }
                    };
                    return MatchPattern::Literal(PatternLiteral::Float(canonical));
                }
                if !integer(expected) || fixed.as_deref().is_some_and(|fixed| fixed != *kind) {
                    let found = fixed.unwrap_or_else(|| "an integer".into());
                    return fail(
                        self,
                        format!(
                            "pattern `{text}` is {found}, but the value being matched has type '{kind}'"
                        ),
                    );
                }
                let Ok(magnitude) = raw.trim_start_matches('-').parse::<u128>() else {
                    return fail(
                        self,
                        format!("integer pattern `{text}` does not fit {kind}"),
                    );
                };
                let negative = negative ^ raw.starts_with('-');
                let unsigned = kind.starts_with('u');
                let limit = int_limit(kind).unwrap_or(0);
                let fits = if negative {
                    !unsigned && magnitude <= limit + 1
                } else {
                    magnitude <= limit
                };
                if !fits {
                    return fail(
                        self,
                        format!("integer pattern `{text}` does not fit {kind}"),
                    );
                }
                let value = if negative && magnitude != 0 {
                    format!("-{magnitude}")
                } else {
                    magnitude.to_string()
                };
                MatchPattern::Literal(PatternLiteral::Integer(value))
            }
            ExprKind::Bool(value) if *expected == BOOL => {
                MatchPattern::Literal(PatternLiteral::Bool(*value))
            }
            ExprKind::CharLiteral(value) if *expected == Ty::Primitive("char") => {
                MatchPattern::Literal(PatternLiteral::Char(*value))
            }
            ExprKind::StringLiteral(value) if *expected == Ty::String => {
                MatchPattern::Literal(PatternLiteral::String(value.clone()))
            }
            _ => {
                let kind = match &core.kind {
                    ExprKind::Bool(_) => "bool",
                    ExprKind::CharLiteral(_) => "char",
                    _ => "string",
                };
                fail(
                    self,
                    format!(
                        "pattern `{text}` is a {kind} literal, but the value being matched has type '{}'",
                        name(expected)
                    ),
                )
            }
        }
    }
    fn enable_pattern_mutation(&mut self) {
        // Only the newly opened arm scope is affected. A borrowed aggregate
        // stays a read-only loan even when a copied sibling can be modified.
        for binding in self.scopes.last_mut().unwrap().values_mut() {
            if matches!(binding.ty, Ty::Reference { .. }) {
                continue;
            }
            binding.mutable = true;
            if let (Some(facts), Some(id)) = (&mut self.facts, binding.id) {
                facts.locals[id.0 as usize].mutable = true;
            }
        }
    }

    /// Check one pattern against the type it matches and register its
    /// bindings in the current arm scope. Errors set `tainted` and yield `_`.
    fn check_pattern(
        &mut self,
        pattern: &Pattern,
        expected: &Ty,
        borrowed: bool,
        top_level: bool,
        names: &mut Vec<String>,
        tainted: &mut bool,
    ) -> MatchPattern {
        if let Ty::Box(_) = expected {
            // A refutable pattern sees through a box to the value it holds; a
            // binding or `_` takes the box itself.
            let (inside, _) = peel_boxes(expected.clone());
            let refutable = match &pattern.kind {
                PatternKind::Wildcard => false,
                PatternKind::Binding(binding) => {
                    let path = std::slice::from_ref(binding);
                    let context = matches!(inside, Ty::Enum(..)).then_some(&inside);
                    self.contextual_variant(path, pattern.span, context)
                        .is_some()
                        || self.prelude_variant(path).is_some()
                }
                PatternKind::Constant { path, .. } => {
                    let context = matches!(inside, Ty::Enum(..)).then_some(&inside);
                    path.len() == 1
                        && (self
                            .contextual_variant(path, pattern.span, context)
                            .is_some()
                            || self.prelude_variant(path).is_some())
                }
                PatternKind::Or(_) => false,
                _ => true,
            };
            if refutable {
                if !borrowed {
                    let nested =
                        self.check_pattern(pattern, &inside, false, top_level, names, tainted);
                    let option = self.table.instantiate_enum(
                        registry::by_id(registry::TemplateId::Option),
                        vec![ResolvedArgument::Type(inside.clone())],
                        pattern.span,
                    );
                    if let Some(option) = ir_type(&option) {
                        return MatchPattern::Unbox(option, Box::new(nested));
                    }
                    *tainted = true;
                    return MatchPattern::Wildcard;
                }
                return self.check_pattern(pattern, &inside, borrowed, top_level, names, tainted);
            }
        }
        match &pattern.kind {
            PatternKind::Wildcard => MatchPattern::Wildcard,
            PatternKind::At {
                binding,
                pattern: nested,
            } => {
                if !borrowed && !matches!(expected, Ty::Primitive(_)) {
                    self.error(
                        17,
                        pattern.span,
                        "an `@` binding on an owned non-primitive value needs an in-place match",
                    );
                    *tainted = true;
                    return MatchPattern::Wildcard;
                }
                if names.contains(binding) {
                    self.error(
                        30,
                        pattern.span,
                        format!("binding '{binding}' is introduced more than once in the pattern"),
                    );
                    *tainted = true;
                }
                names.push(binding.clone());
                let addr = pattern as *const Pattern as usize;
                let bound_ty = if borrowed
                    && matches!(
                        expected,
                        Ty::String
                            | Ty::List(..)
                            | Ty::Box(_)
                            | Ty::Array(..)
                            | Ty::Struct(..)
                            | Ty::Tuple(..)
                            | Ty::Enum(..)
                    ) {
                    Ty::Reference {
                        access: IrAccess::Borrow,
                        inner: Box::new(expected.clone()),
                        origin: ReferenceOrigin::Binding(addr),
                    }
                } else {
                    expected.clone()
                };
                let local = self.register_local(
                    binding,
                    &bound_ty,
                    false,
                    IrAccess::Owned,
                    pattern.span,
                    addr,
                );
                self.scopes.last_mut().unwrap().insert(
                    binding.clone(),
                    Binding {
                        closure: None,
                        ty: bound_ty,
                        mutable: false,
                        access: IrAccess::Owned,
                        id: local,
                        origin: addr,
                    },
                );
                let nested = self.check_pattern(nested, expected, borrowed, false, names, tainted);
                MatchPattern::At(local, Box::new(nested))
            }
            PatternKind::Binding(binding) => {
                let path = std::slice::from_ref(binding);
                let enum_context = matches!(expected, Ty::Enum(..)).then_some(expected);
                if self
                    .contextual_variant(path, pattern.span, enum_context)
                    .is_some()
                    || self.prelude_variant(path).is_some()
                {
                    return self.check_variant_pattern(
                        pattern,
                        path,
                        &[],
                        expected,
                        borrowed,
                        names,
                        tainted,
                    );
                }
                // A whole enum or tuple is matched by its variants or parts;
                // a lone binding there would take the scrutinee itself.
                if top_level && matches!(expected, Ty::Enum(..) | Ty::Tuple(..)) {
                    self.error(
                        30,
                        pattern.span,
                        format!(
                            "'{binding}' is not an enum variant pattern; a binding cannot take a whole enum or tuple here, write `_` to match anything"
                        ),
                    );
                    *tainted = true;
                    return MatchPattern::Wildcard;
                }
                if names.contains(binding) {
                    self.error(
                        30,
                        pattern.span,
                        format!("binding '{binding}' is introduced more than once in the pattern"),
                    );
                    *tainted = true;
                }
                names.push(binding.clone());
                let addr = pattern as *const Pattern as usize;
                // A borrowing match binds primitives by copy and every
                // aggregate payload as a read-only reference to it.
                let bound_ty = if borrowed
                    && matches!(
                        expected,
                        Ty::String
                            | Ty::List(..)
                            | Ty::Box(_)
                            | Ty::Array(..)
                            | Ty::Struct(..)
                            | Ty::Tuple(..)
                            | Ty::Enum(..)
                    ) {
                    Ty::Reference {
                        access: IrAccess::Borrow,
                        inner: Box::new(expected.clone()),
                        origin: ReferenceOrigin::Binding(addr),
                    }
                } else {
                    expected.clone()
                };
                let mutable = !borrowed && matches!(expected, Ty::Function(_, _, true, _));
                let local = self.register_local(
                    binding,
                    &bound_ty,
                    mutable,
                    IrAccess::Owned,
                    pattern.span,
                    addr,
                );
                self.scopes.last_mut().unwrap().insert(
                    binding.clone(),
                    Binding {
                        closure: None,
                        ty: bound_ty,
                        mutable,
                        access: IrAccess::Owned,
                        id: local,
                        origin: addr,
                    },
                );
                MatchPattern::Bind(local)
            }
            PatternKind::Variant { path, slots } => {
                if let [marker] = path.as_slice() {
                    let marker = if marker == COALESCE {
                        TRY_OK
                    } else {
                        marker.as_str()
                    };
                    if marker == TRY_OK || marker == TRY_ERR {
                        return self.check_try_pattern(
                            pattern, marker, slots, expected, borrowed, names, tainted,
                        );
                    }
                }
                self.check_variant_pattern(pattern, path, slots, expected, borrowed, names, tainted)
            }
            PatternKind::Struct { ty, fields, rest } => {
                let resolved = self.type_path(ty);
                let (Ty::Struct(pattern_id, _), Ty::Struct(expected_id, _)) = (&resolved, expected)
                else {
                    if !matches!(resolved, Ty::Error) && !matches!(expected, Ty::Error | Ty::Never)
                    {
                        self.error(
                            30,
                            pattern.span,
                            format!(
                                "struct pattern '{}' does not match value of type '{}'",
                                ty.path.join("::"),
                                name(expected)
                            ),
                        );
                    }
                    *tainted = true;
                    for field in fields {
                        self.check_pattern(
                            &field.pattern,
                            &Ty::Error,
                            borrowed,
                            false,
                            names,
                            tainted,
                        );
                    }
                    return MatchPattern::Wildcard;
                };
                if pattern_id != expected_id {
                    self.error(
                        30,
                        pattern.span,
                        format!(
                            "struct pattern '{}' does not match value of type '{}'",
                            ty.path.join("::"),
                            name(expected)
                        ),
                    );
                    *tainted = true;
                }
                let table = Rc::clone(&self.table);
                let definition = table.info(*expected_id);
                let mut checked = vec![None; definition.fields.len()];
                let mut seen = HashSet::new();
                for field in fields {
                    let Some(index) = definition
                        .fields
                        .iter()
                        .position(|declared| declared.name == field.field)
                    else {
                        self.error(
                            30,
                            field.span,
                            format!(
                                "struct '{}' has no field '{}'",
                                definition.name, field.field
                            ),
                        );
                        *tainted = true;
                        self.check_pattern(
                            &field.pattern,
                            &Ty::Error,
                            borrowed,
                            false,
                            names,
                            tainted,
                        );
                        continue;
                    };
                    if !seen.insert(index) {
                        self.error(
                            30,
                            field.span,
                            format!(
                                "field '{}' appears more than once in the struct pattern",
                                field.field
                            ),
                        );
                        *tainted = true;
                    }
                    let declared = &definition.fields[index];
                    if !declared.visible_in(&self.module) {
                        self.error(
                            30,
                            field.span,
                            format!("field '{}' is private in this module", field.field),
                        );
                        *tainted = true;
                    }
                    let fact = self.check_pattern(
                        &field.pattern,
                        &declared.ty,
                        borrowed,
                        false,
                        names,
                        tainted,
                    );
                    checked[index] = Some(fact);
                }
                if !*rest && seen.len() != definition.fields.len() {
                    let missing: Vec<_> = definition
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| !seen.contains(index))
                        .map(|(_, field)| field.name.as_str())
                        .collect();
                    self.error(
                        30,
                        pattern.span,
                        format!(
                            "struct pattern must mention every field without `..`; missing {}",
                            missing.join(", ")
                        ),
                    );
                    *tainted = true;
                }
                MatchPattern::Tuple(
                    checked
                        .into_iter()
                        .map(|pattern| pattern.unwrap_or(MatchPattern::Wildcard))
                        .collect(),
                )
            }
            PatternKind::Literal(literal) => {
                self.check_literal_pattern(literal, expected, pattern.span, tainted)
            }
            PatternKind::Range {
                start,
                end,
                inclusive,
            } => {
                if !integer(expected) {
                    self.error(30, pattern.span, "range patterns require an integer value");
                    *tainted = true;
                    return MatchPattern::Wildcard;
                }
                let low_pattern = self.check_literal_pattern(start, expected, start.span, tainted);
                let high_pattern = self.check_literal_pattern(end, expected, end.span, tainted);
                let (
                    MatchPattern::Literal(PatternLiteral::Integer(low)),
                    MatchPattern::Literal(PatternLiteral::Integer(high)),
                ) = (low_pattern, high_pattern)
                else {
                    if !*tainted {
                        self.error(30, pattern.span, "range bounds must be integer literals");
                        *tainted = true;
                    }
                    return MatchPattern::Wildcard;
                };
                let (Ok(low), Ok(mut high)) = (low.parse::<i128>(), high.parse::<i128>()) else {
                    self.error(
                        30,
                        pattern.span,
                        "range bounds are outside the supported integer range",
                    );
                    *tainted = true;
                    return MatchPattern::Wildcard;
                };
                if !inclusive {
                    high -= 1;
                }
                if low > high {
                    self.error(
                        30,
                        pattern.span,
                        "range pattern start must not exceed its end",
                    );
                    *tainted = true;
                    return MatchPattern::Wildcard;
                }
                MatchPattern::Range { low, high }
            }
            PatternKind::Constant { path, value } => {
                // A lone name that is a variant of the matched enum is that
                // variant; otherwise it is the constant's value.
                if path.len() == 1 {
                    let enum_context = matches!(expected, Ty::Enum(..)).then_some(expected);
                    if self
                        .contextual_variant(path, pattern.span, enum_context)
                        .is_some()
                        || self.prelude_variant(path).is_some()
                    {
                        return self.check_variant_pattern(
                            pattern,
                            path,
                            &[],
                            expected,
                            borrowed,
                            names,
                            tainted,
                        );
                    }
                }
                if matches!(
                    value.kind,
                    ExprKind::Call { .. } | ExprKind::Struct { .. } | ExprKind::Path(_)
                ) {
                    let structural = structural_pattern((**value).clone());
                    return self.check_pattern(
                        &structural,
                        expected,
                        borrowed,
                        top_level,
                        names,
                        tainted,
                    );
                }
                self.check_literal_pattern(value, expected, pattern.span, tainted)
            }
            PatternKind::Or(alternatives) => {
                self.check_or_pattern(alternatives, expected, borrowed, top_level, names, tainted)
            }
            PatternKind::Tuple(elements) => {
                let mut field_types: Option<Vec<Ty>> = None;
                match expected {
                    Ty::Tuple(id, ..) => {
                        let fields = self.table.info(*id).fields;
                        if fields.len() == elements.len() {
                            field_types =
                                Some(fields.iter().map(|field| field.ty.clone()).collect());
                        } else {
                            self.error(
                                30,
                                pattern.span,
                                format!(
                                    "tuple pattern has {} element(s) but the matched tuple has {}",
                                    elements.len(),
                                    fields.len()
                                ),
                            );
                            *tainted = true;
                        }
                    }
                    Ty::Error | Ty::Never => *tainted = true,
                    other => {
                        self.error(
                            30,
                            pattern.span,
                            format!(
                                "a tuple pattern cannot match a value of type '{}'",
                                name(other)
                            ),
                        );
                        *tainted = true;
                    }
                }
                let args = elements
                    .iter()
                    .enumerate()
                    .map(|(index, element)| {
                        let element_ty = field_types
                            .as_ref()
                            .map_or(Ty::Error, |types| types[index].clone());
                        self.check_pattern(element, &element_ty, borrowed, false, names, tainted)
                    })
                    .collect();
                if field_types.is_some() {
                    MatchPattern::Tuple(args)
                } else {
                    MatchPattern::Wildcard
                }
            }
        }
    }
    /// `p | q`: every alternative must bind the same names with the same
    /// types. Later alternatives are rewritten onto the first one's locals,
    /// so the arm body sees one binding per name.
    #[allow(clippy::too_many_arguments)]
    fn check_or_pattern(
        &mut self,
        alternatives: &[Pattern],
        expected: &Ty,
        borrowed: bool,
        top_level: bool,
        names: &mut Vec<String>,
        tainted: &mut bool,
    ) -> MatchPattern {
        let base_names = names.clone();
        let mut checked = Vec::new();
        let mut first: Option<HashMap<String, Binding>> = None;
        let mut map: HashMap<String, Option<LocalId>> = HashMap::new();
        for alternative in alternatives {
            let locals_before = self.facts.as_ref().map_or(0, |facts| facts.locals.len());
            self.scopes.push(HashMap::new());
            let mut alternative_names = base_names.clone();
            let mut checked_one = self.check_pattern(
                alternative,
                expected,
                borrowed,
                top_level,
                &mut alternative_names,
                tainted,
            );
            let scope = self.scopes.pop().expect("alternative scope");
            match &first {
                None => {
                    *names = alternative_names;
                    map = scope
                        .iter()
                        .map(|(name, binding)| (name.clone(), binding.id))
                        .collect();
                    self.scopes
                        .last_mut()
                        .expect("arm scope")
                        .extend(scope.clone());
                    first = Some(scope);
                }
                Some(expected_scope) => {
                    let mut missing: Vec<&String> = expected_scope
                        .keys()
                        .filter(|name| !scope.contains_key(*name))
                        .collect();
                    let mut extra: Vec<&String> = scope
                        .keys()
                        .filter(|name| !expected_scope.contains_key(*name))
                        .collect();
                    missing.sort();
                    extra.sort();
                    if let Some(name) = missing.first().or(extra.first()) {
                        self.error(
                            30,
                            alternative.span,
                            format!(
                                "or-pattern alternatives must bind the same names: '{name}' is not bound by every alternative"
                            ),
                        );
                        *tainted = true;
                    }
                    for (name, binding) in &scope {
                        if let Some(first_binding) = expected_scope.get(name) {
                            if !same_binding_type(&binding.ty, &first_binding.ty) {
                                self.error(
                                    30,
                                    alternative.span,
                                    format!(
                                        "or-pattern alternatives must bind '{name}' with the same type: {} and {}",
                                        name_of(&first_binding.ty),
                                        name_of(&binding.ty)
                                    ),
                                );
                                *tainted = true;
                            }
                        }
                    }
                    // Reuse the first alternative's locals and drop this
                    // alternative's own.
                    if let Some(facts) = self.facts.as_mut() {
                        checked_one.rebind(&facts.locals, &map);
                        facts.locals.truncate(locals_before);
                    }
                }
            }
            checked.push(checked_one);
        }
        MatchPattern::Or(checked)
    }
    /// A `try` marker pattern: `$try_ok` is `Ok`/`Some` and `$try_err` is
    /// `Err`/`None`, chosen by the built-in enum of the scrutinee.
    #[allow(clippy::too_many_arguments)]
    fn check_try_pattern(
        &mut self,
        pattern: &Pattern,
        marker: &str,
        slots: &[Pattern],
        expected: &Ty,
        borrowed: bool,
        names: &mut Vec<String>,
        tainted: &mut bool,
    ) -> MatchPattern {
        let template = match expected {
            Ty::Enum(id, _) => self.table.enum_template(*id).map(|template| template.id),
            _ => None,
        };
        let (variant, slots): (&str, Vec<Pattern>) = match (template, marker == TRY_OK) {
            (Some(registry::TemplateId::Result), true) => ("Ok", slots.to_vec()),
            (Some(registry::TemplateId::Result), false) => {
                let slots = if slots.is_empty() {
                    vec![Pattern {
                        span: pattern.span,
                        kind: PatternKind::Wildcard,
                    }]
                } else {
                    slots.to_vec()
                };
                ("Err", slots)
            }
            (Some(registry::TemplateId::Option), true) => ("Some", slots.to_vec()),
            (Some(registry::TemplateId::Option), false) => {
                if !slots.is_empty() {
                    self.error(
                        30,
                        pattern.span,
                        "`try` on an optional value has no error to bind; write `else { ... }` without a name",
                    );
                    *tainted = true;
                }
                ("None", Vec::new())
            }
            _ => {
                // Non-enum scrutinees are reported by `match_expr`.
                if marker == TRY_OK && matches!(expected, Ty::Enum(..)) {
                    self.error(
                        29,
                        pattern.span,
                        format!(
                            "`try` requires a `T ! E` or `T?` value, found {}",
                            name(expected)
                        ),
                    );
                }
                *tainted = true;
                for slot in slots {
                    self.check_pattern(slot, &Ty::Error, borrowed, false, names, tainted);
                }
                return MatchPattern::Wildcard;
            }
        };
        let path = [variant.to_string()];
        self.check_variant_pattern(pattern, &path, &slots, expected, borrowed, names, tainted)
    }
    #[allow(clippy::too_many_arguments)]
    fn check_variant_pattern(
        &mut self,
        pattern: &Pattern,
        path: &[String],
        slots: &[Pattern],
        expected: &Ty,
        borrowed: bool,
        names: &mut Vec<String>,
        tainted: &mut bool,
    ) -> MatchPattern {
        let table = Rc::clone(&self.table);
        let span = pattern.span;
        let expected_enum = matches!(expected, Ty::Enum(..)).then_some(expected);
        // Compiler-generated arms select the checked outcome's intrinsic
        // variants even when a local shadows Some, None, Ok or Err.
        let contextual = match (&pattern.kind, expected) {
            (PatternKind::Variant { path: marker, .. }, Ty::Enum(id, _)) if matches!(marker.as_slice(), [m] if m == COALESCE || m == TRY_OK || m == TRY_ERR) =>
            {
                let index = table
                    .info(*id)
                    .variants
                    .iter()
                    .position(|v| v.name == path[0]);
                Some((expected.clone(), index.map(|i| i as u32)))
            }
            _ => self.contextual_variant(path, span, expected_enum),
        };
        let resolved = if contextual.is_some() {
            contextual
        } else if let Some((template, _)) = self.prelude_variant(path) {
            self.error(
                30,
                span,
                format!(
                    "pattern '{}' belongs to {}, but the value being matched has type '{}'",
                    path[0],
                    template.name,
                    name(expected)
                ),
            );
            None
        } else {
            self.error(
                30,
                span,
                format!("'{}' does not name an enum variant", path.join("::")),
            );
            None
        };
        let mut declared_payload: Option<Vec<Ty>> = None;
        let mut selected: Option<u32> = None;
        if let Some((Ty::Enum(pattern_enum, pattern_name), variant)) = &resolved {
            let pattern_info = table.info(*pattern_enum);
            match expected {
                Ty::Enum(expected_enum, _) if expected_enum != pattern_enum => {
                    self.error(
                        30,
                        span,
                        format!(
                            "pattern '{}' belongs to enum '{}', but the value being matched has type '{}'",
                            path.join("::"),
                            pattern_name,
                            name(expected)
                        ),
                    );
                }
                Ty::Enum(..) => match variant {
                    None => self.error(
                        30,
                        span,
                        format!(
                            "enum '{}' has no variant '{}'",
                            pattern_info.name,
                            path[path.len() - 1]
                        ),
                    ),
                    Some(variant) => {
                        let declared = &pattern_info.variants[*variant as usize];
                        selected = Some(*variant);
                        declared_payload = Some(declared.payload.clone());
                        if slots.len() != declared.payload.len() {
                            self.error(
                                30,
                                span,
                                format!(
                                    "variant '{}::{}' has {} payload value(s) but the pattern binds {}; bind each one by name or `_`",
                                    pattern_info.name,
                                    declared.name,
                                    declared.payload.len(),
                                    slots.len()
                                ),
                            );
                        }
                    }
                },
                Ty::Error | Ty::Never => {}
                other => self.error(
                    30,
                    span,
                    format!(
                        "pattern '{}' belongs to enum '{}', but the value being matched has type '{}'",
                        path.join("::"),
                        pattern_name,
                        name(other)
                    ),
                ),
            }
        }
        if selected.is_none() || declared_payload.as_ref().map(Vec::len) != Some(slots.len()) {
            *tainted = true;
        }
        let args = slots
            .iter()
            .enumerate()
            .map(|(index, slot)| {
                let slot_ty = declared_payload
                    .as_ref()
                    .and_then(|payload| payload.get(index))
                    .cloned()
                    .unwrap_or(Ty::Error);
                self.check_pattern(slot, &slot_ty, borrowed, false, names, tainted)
            })
            .collect();
        match selected {
            Some(variant) => MatchPattern::Variant { variant, args },
            None => MatchPattern::Wildcard,
        }
    }
    fn bound_constructor(&self, name: &str, ty: &Ty) -> Option<(FunctionId, Ty)> {
        let evidence = self.generic_evidence.iter().find(|e| {
            e.parameter == name
                && e.interface == "core::ops::Construct"
                && &e.candidate.target == ty
        })?;
        let key = evidence.candidate.constructor.as_ref()?;
        let signature = self.qualified_functions.get(key)?;
        if !matches!(signature,Ty::Function(params,result,..) if params.is_empty() && result.as_ref()==ty)
        {
            return None;
        }
        Some((*self.qualified_function_ids.get(key)?, signature.clone()))
    }

    fn expr_impl(
        &mut self,
        owner: Option<u32>,
        expr: &Expr,
        expected: Option<&Ty>,
        id: Option<ExprId>,
        core_method: &mut Option<memobits_core::Method>,
        string_method: &mut Option<StrOp>,
        builtin_method: &mut Option<BuiltinMethod>,
    ) -> Ty {
        match &expr.kind {
            ExprKind::Call {
                callee,
                type_arguments,
                arguments,
                interface: None,
                ..
            } if matches!(&callee.kind, ExprKind::Path(path)
            if (path.len() == 1 && self.generic_functions.contains_key(&path[0]))
                || (path.len() > 1 && {
                    let expanded = self.qualified_function_path(path);
                    self.generic_functions
                        .contains_key(expanded.strip_prefix("self::").unwrap_or(&expanded))
                })) =>
            {
                self.generic_identity_call(expr, callee, type_arguments, arguments, expected, owner)
            }
            ExprKind::Path(path)
                if self.contextual_variant(path, expr.span, expected).is_some() =>
            {
                let (enum_ty, variant) = self
                    .contextual_variant(path, expr.span, expected)
                    .expect("checked variant path");
                self.unit_variant(expr, id, path, enum_ty, variant)
            }
            ExprKind::Call {
                callee, arguments, ..
            } if matches!(&callee.kind, ExprKind::Path(path)
                    if self.contextual_variant(path, callee.span, expected).is_some()) =>
            {
                let ExprKind::Path(path) = &callee.kind else {
                    unreachable!("checked variant callee")
                };
                let (enum_ty, variant) = self
                    .contextual_variant(path, callee.span, expected)
                    .expect("checked variant path");
                self.variant_call(expr, id, arguments, enum_ty, variant)
            }
            ExprKind::Array(elements) => {
                if self.lowering && !self.array_allowed(expr) {
                    self.error(
                        17,
                        expr.span,
                        "array literals must be used as an owned value (binding initializer, assignment, argument, element, result or branch value)",
                    );
                }
                if let Some(list @ Ty::List(element)) = expected {
                    // Elements evaluate once, in written order, and move in.
                    for item in elements {
                        let actual = self.aggregate_slot(item, Some(element), None);
                        if matches!(actual, Ty::Reference { .. }) {
                            self.error(17, item.span, "List elements cannot be references");
                        }
                        self.ensure(&actual, element, item.span);
                    }
                    self.check_list_element_support(element, expr.span);
                    return list.clone();
                }
                let mut element_ty = match expected {
                    Some(Ty::Array(element, _)) => Some(element.as_ref().clone()),
                    _ => None,
                };
                let mut diverges = false;
                for element in elements {
                    let actual = self.aggregate_slot(element, element_ty.as_ref(), None);
                    diverges |= actual == Ty::Never;
                    if matches!(actual, Ty::Reference { .. }) {
                        self.error(17, element.span, "array elements cannot be references yet");
                    }
                    if let Some(want) = &element_ty {
                        self.ensure(&actual, want, element.span);
                    } else if !matches!(actual, Ty::Error | Ty::Never) {
                        element_ty = Some(actual);
                    }
                }
                let Some(element) = element_ty else {
                    if diverges {
                        // A checked non-empty initializer without a value
                        // type exits before an array can be constructed.
                        return Ty::Never;
                    }
                    self.error(
                        2,
                        expr.span,
                        "cannot infer empty array element type; add an Array annotation",
                    );
                    return Ty::Error;
                };
                self.check_element_support(&element, expr.span);
                match u32::try_from(elements.len()) {
                    Ok(count) => Ty::Array(Box::new(element), count),
                    Err(_) => {
                        self.error(
                            8,
                            expr.span,
                            "array length exceeds implementation limit u32::MAX",
                        );
                        Ty::Error
                    }
                }
            }
            ExprKind::Tuple(elements) => {
                let labeled = elements
                    .iter()
                    .filter(|element| element.label.is_some())
                    .count();
                let mut seen = HashSet::new();
                let expected_fields = match expected {
                    Some(Ty::Tuple(id, _, aliases)) => {
                        let info = self.table.info(*id);
                        (info.module == "\0tuple").then_some((info.fields, aliases.clone()))
                    }
                    _ => None,
                };
                if let Some((fields, aliases)) = expected_fields {
                    if fields.len() != elements.len() {
                        self.error(2, expr.span, "tuple arity does not match its expected type");
                        return Ty::Error;
                    }
                    for (position, element) in elements.iter().enumerate() {
                        let index = if let Some(label) = &element.label {
                            aliases
                                .labels
                                .iter()
                                .position(|alias| alias.as_deref() == Some(label))
                        } else {
                            (labeled == 0).then_some(position)
                        };
                        let Some(index) = index else {
                            self.error(
                                2,
                                element.span,
                                format!(
                                    "unknown tuple label '{}'",
                                    element.label.as_deref().unwrap_or("")
                                ),
                            );
                            continue;
                        };
                        if !seen.insert(index) {
                            self.error(2, element.span, "duplicate tuple initializer label");
                            continue;
                        }
                        let field = &fields[index];
                        let field_ty =
                            with_tuple_aliases(field.ty.clone(), aliases.nested[index].as_deref());
                        let actual = self.aggregate_slot(&element.value, Some(&field_ty), None);
                        self.ensure(&actual, &field_ty, element.value.span);
                    }
                    if seen.len() != fields.len() {
                        self.error(2, expr.span, "tuple initializer must provide every element");
                    }
                    if let Some(facts) = &mut self.facts {
                        facts.tuple_initializers.push(TupleInitializerFact {
                            node_addr: expr as *const Expr as usize,
                            slots: elements
                                .iter()
                                .map(|element| {
                                    if let Some(label) = &element.label {
                                        aliases
                                            .labels
                                            .iter()
                                            .position(|alias| alias.as_deref() == Some(label))
                                            .unwrap_or(0)
                                            as u32
                                    } else {
                                        elements
                                            .iter()
                                            .position(|candidate| std::ptr::eq(candidate, element))
                                            .unwrap_or(0)
                                            as u32
                                    }
                                })
                                .collect(),
                        });
                    }
                    expected.cloned().unwrap_or(Ty::Error)
                } else {
                    if labeled != 0 && labeled != elements.len() {
                        self.error(
                            2,
                            expr.span,
                            "tuple elements must be either all labeled or all positional",
                        );
                        return Ty::Error;
                    }
                    if labeled != 0 {
                        let mut seen_labels = HashSet::new();
                        for element in elements {
                            let label = element.label.as_deref().expect("all elements are labeled");
                            if !seen_labels.insert(label) {
                                self.error(
                                    2,
                                    element.span,
                                    format!("duplicate tuple initializer label '{label}'"),
                                );
                                return Ty::Error;
                            }
                        }
                    }
                    let element_types = elements
                        .iter()
                        .map(|element| {
                            let actual = self.aggregate_slot(&element.value, None, None);
                            (element.label.clone(), actual)
                        })
                        .collect::<Vec<_>>();
                    if element_types.iter().any(|(_, ty)| *ty == Ty::Error) {
                        return Ty::Error;
                    }
                    let has_embedded_reference = element_types
                        .iter()
                        .any(|(_, ty)| self.contains_reference(ty, &mut HashSet::new()));
                    if has_embedded_reference {
                        self.error(17, expr.span, "tuple elements cannot contain direct or nested references until embedded tuple loans are supported");
                        return Ty::Error;
                    }
                    if element_types.iter().any(|(_, ty)| *ty == Ty::Never) {
                        return Ty::Never;
                    }
                    match self.table.instantiate_tuple(element_types, expr.span) {
                        Ok(ty) => ty,
                        Err(failure) => {
                            self.error(failure.code, failure.span, failure.message);
                            Ty::Error
                        }
                    }
                }
            }
            ExprKind::RepeatArray { value, count } => {
                if self.lowering && !self.array_allowed(expr) {
                    self.error(
                        17,
                        expr.span,
                        "array repetition must be used as an owned value (binding initializer, assignment, argument, element, result or branch value)",
                    );
                }
                let context = match expected {
                    Some(Ty::Array(element, _)) => Some(element.as_ref()),
                    _ => None,
                };
                // Check the expression exactly once, even for a zero count. Runtime
                // repetition and ownership are deliberately gated from typed IR.
                self.allow_array_value(value);
                let element = self.expr(value, context);
                self.reject_extraction(value, &element);
                if matches!(element, Ty::Reference { .. }) {
                    self.error(17, value.span, "array elements cannot be references yet");
                }
                if self.lowering && matches!(element, Ty::Never) && context.is_none() {
                    self.error(
                        2,
                        expr.span,
                        "cannot infer repeated element type; add an Array annotation",
                    );
                }
                self.check_element_support(&element, expr.span);
                let checked_element = if matches!(element, Ty::Never) {
                    context.unwrap_or(&element)
                } else {
                    &element
                };
                if self.lowering
                    && self.contains_string_owner(&element, &mut HashSet::new())
                    && !matches!(value.kind, ExprKind::StringLiteral(_))
                {
                    self.error(
                        17,
                        value.span,
                        "`[value; N]` would copy a String-owning element; owners are moved, never copied, so list each element in an array literal or build the array from separate named owners",
                    );
                } else if self.contains_function(checked_element, &mut HashSet::new()) {
                    self.error(
                        17,
                        value.span,
                        "`[value; N]` would copy a function-owning element; function values are move-only, so list each element in an array literal or build the array from separate values",
                    );
                }
                let count = self.array_count(count);
                if let Some(context) = context {
                    if !matches!(element, Ty::Never | Ty::Error) {
                        self.ensure(&element, context, value.span);
                    }
                }
                match count {
                    Some(count) => {
                        let element = if matches!(element, Ty::Never) {
                            context.cloned().unwrap_or(Ty::Never)
                        } else {
                            element
                        };
                        Ty::Array(Box::new(element), count)
                    }
                    None => Ty::Error,
                }
            }
            ExprKind::ConstArray(inner) => {
                self.allow_array_value(inner);
                self.expr(inner, expected)
            }
            ExprKind::Index { base, index } => {
                if self.lowering {
                    match &base.kind {
                        ExprKind::Path(path) if path.len() == 1 => {
                            self.index_base = base.as_ref() as *const Expr as usize;
                        }
                        // A row, field or element of a projection chain; its own
                        // arm marks the root.
                        ExprKind::Index { .. } | ExprKind::Field { .. } => {}
                        ExprKind::Call { .. } | ExprKind::Array(_) | ExprKind::RepeatArray { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_) => self.allow_array_value(base),
                        ExprKind::ConstArray(inner) => {
                            self.allow_array_value(inner);
                        }
                        _ => self.error(
                            17,
                            base.span,
                            "indexing is supported on named local arrays and projections of them only; bind the array to a local first",
                        ),
                    }
                }
                let base_ty = self.expr(base, None);
                if self.lowering
                    && matches!(
                        base.kind,
                        ExprKind::Call { .. }
                            | ExprKind::If { .. }
                            | ExprKind::Match { .. }
                            | ExprKind::Block(_)
                    )
                    && matches!(base_ty, Ty::Reference { .. })
                {
                    self.error(
                        17,
                        base.span,
                        "indexing a temporary call result requires an owned collection",
                    );
                }
                let index_ty = self.expr(index, None);
                if !integer(&index_ty) && !matches!(index_ty, Ty::Never | Ty::Error) {
                    self.error(7, index.span, "array index must be an integer");
                }
                // An array reference (`borrow`/`share` parameter or binding)
                // indexes like its owner.
                let base_ty = match base_ty {
                    Ty::Reference { inner, .. }
                        if matches!(inner.as_ref(), Ty::Array(..) | Ty::List(_) | Ty::Box(_)) =>
                    {
                        *inner
                    }
                    other => other,
                };
                // A box lends its value: `b[i]` indexes the boxed array or List.
                let mut base_ty = base_ty;
                while let Ty::Box(inner) = base_ty {
                    base_ty = *inner;
                }
                let result = match base_ty {
                    Ty::List(element) => *element,
                    Ty::Array(element, count) => {
                        if let Some(value) = constant_index(index) {
                            if value < 0 || value >= i128::from(count) {
                                let plain_literal = match &index.kind {
                                    ExprKind::Number(_) => true,
                                    ExprKind::Unary { operator, operand } => {
                                        operator == "-"
                                            && matches!(operand.kind, ExprKind::Number(_))
                                    }
                                    _ => false,
                                };
                                let written = if plain_literal {
                                    literal_text(index)
                                } else {
                                    value.to_string()
                                };
                                self.error(8, index.span, format!("constant array index {written} is out of bounds for length {count}"));
                            }
                        }
                        *element
                    }
                    Ty::Never | Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            7,
                            base.span,
                            format!(
                                "indexing requires an Array or List value, found {}",
                                name(&other)
                            ),
                        );
                        Ty::Error
                    }
                };
                result
            }
            ExprKind::Number(raw) => {
                let float_literal = raw.is_float();
                let chosen = if let Some(suffix) = raw.suffix {
                    Ty::Primitive(suffix)
                } else if let Some(want) = expected {
                    if (float_literal && floating(want)) || (!float_literal && integer(want)) {
                        want.clone()
                    } else {
                        if float_literal {
                            F64
                        } else {
                            I32
                        }
                    }
                } else if float_literal {
                    F64
                } else {
                    I32
                };
                if let Ty::Primitive(kind) = chosen {
                    let cleaned = raw.replace('_', "");
                    if integer(&chosen) {
                        let limit = int_limit(kind);
                        if cleaned
                            .parse::<u128>()
                            .ok()
                            .zip(limit)
                            .is_none_or(|(n, max)| n > max)
                        {
                            self.error(
                                8,
                                expr.span,
                                format!("integer literal does not fit {kind}"),
                            );
                        }
                    } else if cleaned.parse::<f64>().is_err() {
                        self.error(8, expr.span, "invalid floating-point literal");
                    }
                }
                chosen
            }
            ExprKind::TypedNumber { ty, .. } => self.type_path(ty),
            ExprKind::EmbeddedBytes(_) => Ty::EmbeddedBytes,
            ExprKind::StringLiteral(_) => Ty::String,
            ExprKind::Interpolation(parts) => {
                for part in parts {
                    let (value, format) = match part {
                        InterpolationPart::Value(value) => (value, None),
                        InterpolationPart::FormattedValue(value, format) => (value, Some(format)),
                        InterpolationPart::Text(_) => continue,
                    };
                    self.allow_array_value(value);
                    let previous = self
                        .concat_destination
                        .replace(value as *const Expr as usize);
                    let ty = read_type(self.expr(value, None));
                    self.concat_destination = previous;
                    match &ty {
                        Ty::String | Ty::Error | Ty::Never => {}
                        Ty::Primitive(kind)
                            if integer(&ty) || matches!(*kind, "bool" | "char" | "f32" | "f64") => {}
                        _ => self.error(
                            17,
                            value.span,
                            format!(
                                "cannot interpolate a value of type '{}'; string interpolation supports integers, floats, bool, char and string",
                                name(&ty)
                            ),
                        ),
                    }
                    if format.is_some_and(|format| {
                        format.radix != memobits_syntax::InterpolationRadix::Decimal
                    }) && !integer(&ty)
                    {
                        self.error(
                            17,
                            value.span,
                            "binary, octal and hexadecimal interpolation require an integer value",
                        );
                    }
                    if format.is_some_and(|format| format.precision.is_some())
                        && !matches!(&ty, Ty::Primitive("f32" | "f64"))
                    {
                        self.error(
                            17,
                            value.span,
                            "interpolation precision requires an f32 or f64 value",
                        );
                    }
                }
                Ty::String
            }
            ExprKind::CharLiteral(_) => Ty::Primitive("char"),
            ExprKind::Bool(_) => BOOL,
            ExprKind::Path(path) => {
                // `Type::name` names an associated function, declared in this
                // module as a function called `Type::name`.
                let associated;
                let path = if let Some(key) = self.associated_key(path) {
                    associated = [key];
                    &associated[..]
                } else {
                    path
                };
                if let Some((function, signature)) = self
                    .generic_path_targets
                    .get(&(expr as *const Expr as usize))
                    .cloned()
                {
                    if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                        facts.path_uses.push(PathUse {
                            expression,
                            target: PathTarget::Function(function),
                            access: None,
                        });
                    }
                    return signature;
                }
                if let Some((template, variant)) = self.prelude_variant(path) {
                    return self.infer_variant(expr, id, template, variant, None, expected);
                }
                if path.len() == 1 && self.lookup(&path[0]).is_none() {
                    if let Some(value) = self.generic_consts.get(&path[0]).copied() {
                        if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                            facts.path_uses.push(PathUse {
                                expression,
                                target: PathTarget::Const(value),
                                access: None,
                            });
                        }
                        return Ty::Primitive("u32");
                    }
                }
                if path.len() == 1 {
                    if self.lookup(&path[0]).is_none() && !self.functions.contains_key(&path[0]) {
                        if let Some(template) = self.generic_functions.get(&path[0]).cloned() {
                            return self.generic_function_value(expr, id, template, expected);
                        }
                    }
                } else {
                    let expanded = self.qualified_function_path(path);
                    let key = expanded.strip_prefix("self::").unwrap_or(&expanded);
                    if let Some(template) = self.generic_functions.get(key).cloned() {
                        return self.generic_function_value(expr, id, template, expected);
                    }
                    if let (Some(facts), Some(expression), Some(function)) = (
                        self.facts.as_mut(),
                        id,
                        self.qualified_function_ids.get(key).copied(),
                    ) {
                        facts.path_uses.push(PathUse {
                            expression,
                            target: PathTarget::Function(function),
                            access: None,
                        });
                    }
                    let ty = self
                        .qualified_functions
                        .get(key)
                        .cloned()
                        .unwrap_or_else(|| {
                            self.error(
                                9,
                                expr.span,
                                format!(
                                    "unresolved or unsupported qualified function '{expanded}'"
                                ),
                            );
                            Ty::Error
                        });
                    return ty;
                }
                if let Some(binding) = self.lookup(&path[0]).cloned() {
                    if binding.closure.is_some()
                        && !self.closure_uses.contains(&(expr as *const Expr as usize))
                    {
                        self.error(
                            17,
                            expr.span,
                            format!(
                                "'{}' is a closure that captures variables and is second-class: it can only be called or passed to a `borrow fn` / `share fn` parameter",
                                path[0]
                            ),
                        );
                    }
                    if let Some((facts, expression, local)) =
                        self.facts.as_mut().zip(id).and_then(|(facts, expression)| {
                            binding.id.map(|local| (facts, expression, local))
                        })
                    {
                        facts.path_uses.push(PathUse {
                            expression,
                            target: PathTarget::Local(local),
                            access: Some(binding.access),
                        });
                    }
                    if self.lowering
                        && matches!(
                            binding.ty,
                            Ty::String
                                | Ty::Array(..)
                                | Ty::Struct(..)
                                | Ty::Tuple(..)
                                | Ty::Enum(..)
                        )
                        && self.index_base != expr as *const Expr as usize
                        && !self.array_allowed(expr)
                        && !matches!(&binding.ty, Ty::Tuple(id, ..)
                            if self.table.info(*id).fields.is_empty())
                    {
                        self.error(
                            17,
                            expr.span,
                            "whole arrays and structs can only be moved into a binding, assignment, argument, element, result or branch value, or indexed or read by field",
                        );
                    }
                    return binding.ty;
                }
                if let Some(ty) = self.functions.get(&path[0]).cloned() {
                    if let Some((facts, expression, function)) =
                        self.facts.as_mut().zip(id).and_then(|(facts, expression)| {
                            self.function_ids
                                .get(&path[0])
                                .copied()
                                .map(|function| (facts, expression, function))
                        })
                    {
                        facts.path_uses.push(PathUse {
                            expression,
                            target: PathTarget::Function(function),
                            access: None,
                        });
                    }
                    return ty;
                }
                let mut issue = diagnostic(5, expr.span, format!("unresolved name '{}'", path[0]));
                if self.table.has_variant_named(&path[0]) {
                    issue.help = Some(format!(
                        "qualify the variant as Type::{} or supply the expected enum type",
                        path[0]
                    ));
                }
                self.diagnostics.push(issue);
                Ty::Error
            }
            ExprKind::Unary { operator, operand } => {
                // A leading minus is part of a floating literal's contextual
                // type. Checking the unsigned magnitude without context would
                // default it to f64 before the surrounding f32 can apply.
                if operator == "-" {
                    if let ExprKind::Number(raw) = &operand.kind {
                        if raw.is_float() {
                            let chosen = raw.suffix.map(Ty::Primitive).unwrap_or_else(|| {
                                expected.filter(|ty| floating(ty)).cloned().unwrap_or(F64)
                            });
                            // Check the magnitude under the same context so it
                            // gets a type fact for lowering as well as the
                            // unary expression receiving that type.
                            self.expr(operand, Some(&chosen));
                            return chosen;
                        }
                    }
                }
                if operator == "-" {
                    if let ExprKind::Number(raw) = &operand.kind {
                        if !raw.is_float() {
                            let chosen = raw.suffix.map(Ty::Primitive).unwrap_or_else(|| {
                                expected.filter(|t| integer(t)).cloned().unwrap_or(I32)
                            });
                            if let Ty::Primitive(kind) = chosen {
                                if !kind.starts_with('u') {
                                    let value = raw.replace('_', "").parse::<u128>();
                                    if value
                                        .ok()
                                        .zip(int_limit(kind))
                                        .is_none_or(|(n, max)| n > max + 1)
                                    {
                                        self.error(
                                            8,
                                            expr.span,
                                            format!("integer literal does not fit {kind}"),
                                        );
                                    }
                                    return Ty::Primitive(kind);
                                }
                            }
                        }
                    }
                }
                if let Some(op_iface) = unary_overload(operator.as_str()) {
                    self.allow_array_value(operand);
                    let operand_ty = read_type(self.expr(operand, None));
                    if matches!(operand_ty, Ty::Struct(..) | Ty::Enum(..)) {
                        let interface = qualified_interface(
                            &self.module,
                            &self.imports,
                            &Type {
                                span: expr.span,
                                path: vec!["core".into(), "ops".into(), op_iface.interface.into()],
                                arguments: Vec::new(),
                            },
                        );
                        let forwarded = self.generic_evidence.iter().find(|evidence| {
                            evidence.interface == interface
                                && evidence.candidate.target == operand_ty
                        });
                        let matching = if let Some(evidence) = forwarded {
                            vec![evidence.candidate.clone()]
                        } else {
                            self.extension_candidates
                                .iter()
                                .filter(|candidate| {
                                    candidate.interface.as_deref() == Some(interface.as_str())
                                        && candidate.target == operand_ty
                                        && candidate.methods.contains_key(op_iface.method)
                                })
                                .cloned()
                                .collect::<Vec<_>>()
                        };
                        let applicable = matching
                            .iter()
                            .filter(|candidate| {
                                candidate.visible
                                    && (candidate.local
                                        || candidate.public_methods.contains(op_iface.method))
                            })
                            .cloned()
                            .collect::<Vec<_>>();
                        if applicable.len() > 1 {
                            self.error(
                                7,
                                expr.span,
                                format!(
                                    "ambiguous {} implementation for `{operator}`",
                                    op_iface.display
                                ),
                            );
                            return Ty::Error;
                        }
                        if let Some(candidate) = applicable.first() {
                            let (receiver_access, parameters, result, _, function) =
                                candidate.methods.get(op_iface.method).cloned().unwrap();
                            if receiver_access != Access::Owned || !parameters.is_empty() {
                                self.error(
                                    7,
                                    expr.span,
                                    "Neg requires an owned receiver and no operands",
                                );
                                return Ty::Error;
                            }
                            if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                                let signature = match ir_scalar_function(&Ty::Function(
                                    vec![FunctionParameter {
                                        access: IrAccess::Owned,
                                        reassignable: false,
                                        ty: operand_ty.clone(),
                                    }],
                                    Box::new(result.clone()),
                                    false,
                                    None,
                                )) {
                                    Some(IrType::Function(signature)) => signature,
                                    _ => return Ty::Error,
                                };
                                facts.selected_operators.push(SelectedCall {
                                    expression,
                                    function,
                                    receiver_access,
                                    signature,
                                });
                            }
                            return result;
                        }
                        self.error(
                            7,
                            expr.span,
                            if matching.is_empty() {
                                "no visible Neg implementation for this operand type"
                            } else {
                                "matching Neg implementation is private or inactive"
                            },
                        );
                        return Ty::Error;
                    }
                    if operand_ty == Ty::Never {
                        return Ty::Never;
                    }
                    if numeric(&operand_ty) {
                        if matches!(operand_ty, Ty::Primitive("u8" | "u16" | "u32" | "u64")) {
                            self.error(7, expr.span, "negation requires a signed numeric type");
                            return Ty::Error;
                        }
                        return operand_ty;
                    }
                    if operand_ty != Ty::Error {
                        self.error(
                            7,
                            expr.span,
                            "negation requires a signed numeric type or Neg implementation",
                        );
                    }
                    return Ty::Error;
                }
                let wanted = if operator == "!" {
                    Some(&BOOL)
                } else if operator == "~" {
                    // Untyped literal operands keep the bitwise hashing default.
                    expected.filter(|t| integer(t)).or_else(|| {
                        memobits_syntax::numeric::is_literal_tree(operand).then_some(&U32)
                    })
                } else {
                    expected.filter(|t| numeric(t))
                };
                let ty = read_type(self.expr(operand, wanted));
                if ty == Ty::Never {
                    return Ty::Never;
                }
                match operator.as_str() {
                    "~" if integer(&ty) => ty,
                    "~" => {
                        if ty != Ty::Error {
                            self.error(
                                7,
                                expr.span,
                                format!("`~` requires an integer, found {}", name(&ty)),
                            );
                        }
                        Ty::Error
                    }
                    "!" => {
                        self.ensure(&ty, &BOOL, operand.span);
                        BOOL
                    }
                    "+" | "-" if numeric(&ty) => ty,
                    "+" | "-" => {
                        if ty != Ty::Error {
                            self.error(7, expr.span, "unary arithmetic requires a number");
                        }
                        Ty::Error
                    }
                    _ => {
                        self.error(
                            7,
                            expr.span,
                            format!("unsupported unary operator '{operator}'"),
                        );
                        Ty::Error
                    }
                }
            }
            ExprKind::Propagate(inner) => {
                self.allow_array_value(inner);
                let inner_ty = self.expr(inner, None);
                let borrowed = matches!(inner_ty, Ty::Reference { .. });
                let inner_ty = read_type(inner_ty);
                let (template, id) = match &inner_ty {
                    Ty::Enum(id, _) => (self.table.enum_template(*id).map(|t| t.id), Some(*id)),
                    _ => (None, None),
                };
                if matches!(
                    template,
                    Some(registry::TemplateId::Option | registry::TemplateId::Result)
                ) {
                    if borrowed {
                        self.error(17, inner.span, "postfix `?` needs an owned Option or Result; use a pattern binding with else to keep a borrowed payload");
                        return Ty::Error;
                    }
                    self.reject_extraction(inner, &inner_ty);
                }
                match (template, id) {
                    (Some(registry::TemplateId::Option), Some(id)) => {
                        let ret_template = match &self.result {
                            Ty::Enum(ret_id, _) => self.table.enum_template(*ret_id).map(|t| t.id),
                            _ => None,
                        };
                        if ret_template != Some(registry::TemplateId::Option) {
                            if self.result != Ty::Error {
                                self.error(
                                    7,
                                    expr.span,
                                    format!(
                                        "`?` on `{}` requires the enclosing function to return an `Option` type, found {}",
                                        name(&inner_ty),
                                        name(&self.result)
                                    ),
                                );
                            }
                            return Ty::Error;
                        }
                        let info = self.table.info(id);
                        info.variants[0].payload[0].clone()
                    }
                    (Some(registry::TemplateId::Result), Some(id)) => {
                        let ret_err = match &self.result {
                            Ty::Enum(ret_id, _)
                                if self.table.enum_template(*ret_id).map(|t| t.id)
                                    == Some(registry::TemplateId::Result) =>
                            {
                                let ret_info = self.table.info(*ret_id);
                                Some(ret_info.variants[1].payload[0].clone())
                            }
                            _ => None,
                        };
                        let Some(ret_err) = ret_err else {
                            if self.result != Ty::Error {
                                self.error(
                                    7,
                                    expr.span,
                                    format!(
                                        "`?` on `{}` requires the enclosing function to return a `Result` type, found {}",
                                        name(&inner_ty),
                                        name(&self.result)
                                    ),
                                );
                            }
                            return Ty::Error;
                        };
                        let info = self.table.info(id);
                        let err_ty = info.variants[1].payload[0].clone();
                        let ok_ty = info.variants[0].payload[0].clone();
                        self.ensure(&err_ty, &ret_err, expr.span);
                        ok_ty
                    }
                    _ => {
                        if !matches!(inner_ty, Ty::Never | Ty::Error) {
                            self.error(
                                29,
                                expr.span,
                                format!(
                                    "`?` requires a `T ! E` or `T?` value, found {}",
                                    name(&inner_ty)
                                ),
                            );
                        }
                        Ty::Error
                    }
                }
            }
            ExprKind::Cast { value, target } => {
                // A primitive read through a reference (a borrow parameter or a
                // captured variable) is cast by value.
                let source = match self.expr(value, None) {
                    Ty::Reference { inner, .. } if matches!(*inner, Ty::Primitive(_)) => *inner,
                    other => other,
                };
                let target = self.type_path(target);
                if (numeric(&source) && numeric(&target))
                    || (source == Ty::Primitive("char") && target == U32)
                {
                    target
                } else {
                    let message = if target == Ty::Primitive("char") {
                        "numeric casts require an integer or floating-point source and target (or `char as u32`); use `char::from_u32(...)` to convert a `u32` to `char?`"
                    } else {
                        "numeric casts require an integer or floating-point source and target (or `char as u32`)"
                    };
                    self.error(7, expr.span, message);
                    Ty::Error
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if operator == "in" => {
                self.allow_array_value(right);
                let value = (right.kind.is_range() && !untyped_range_literal(left))
                    .then(|| read_type(self.expr(left, None)));
                let hint = match (&value, &right.kind) {
                    (Some(ty), ExprKind::Binary { operator, .. })
                        if integer(ty) && right.kind.is_range() =>
                    {
                        Some(self.table.instantiate_range(
                            ty.clone(),
                            operator == "..=",
                            right.span,
                        ))
                    }
                    _ => None,
                };
                let (range, boxed) = peel_boxes(read_type(self.expr(right, hint.as_ref())));
                let element = match &range {
                    Ty::Struct(id, _) if !boxed => {
                        self.table.range(*id).map(|(element, _)| element)
                    }
                    Ty::Array(element, _)
                        if (numeric(element) || **element == BOOL)
                            && (!boxed || self.list_read_receiver(right)) =>
                    {
                        Some((**element).clone())
                    }
                    Ty::List(element)
                        if matches!(**element, Ty::Primitive(kind) if kind != "Unit")
                            && self.list_read_receiver(right) =>
                    {
                        Some((**element).clone())
                    }
                    _ => None,
                };
                let value = value.unwrap_or_else(|| read_type(self.expr(left, element.as_ref())));
                if let Some(element) = element {
                    self.ensure(&value, &element, left.span);
                } else if !matches!(range, Ty::Error | Ty::Never) {
                    self.error(17, right.span, "membership requires an integer range, a numeric or boolean array, or a searchable primitive List");
                }
                if range == Ty::Never || value == Ty::Never {
                    Ty::Never
                } else {
                    BOOL
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if matches!(operator.as_str(), ".." | "..=") => {
                let hint = match expected {
                    Some(Ty::Struct(id, _)) => self.table.range(*id).map(|(element, _)| element),
                    _ => None,
                };
                let element = self.range_bounds_type(left, right, hint.as_ref());
                if element == Ty::Error {
                    Ty::Error
                } else {
                    self.table
                        .instantiate_range(element, operator == "..=", expr.span)
                }
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                if matches!(
                    operator.as_str(),
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "&"
                        | "^"
                        | "|"
                        | "<<"
                        | ">>"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                ) {
                    if !matches!(&left.kind, ExprKind::Path(path) if path.len() > 1)
                        || self.is_unit_variant_path(left)
                    {
                        self.allow_array_value(left);
                    }
                    if !matches!(&right.kind, ExprKind::Path(path) if path.len() > 1)
                        || self.is_unit_variant_path(right)
                    {
                        self.allow_array_value(right);
                    }
                }
                let operand_diagnostics_start = self.diagnostics.len();
                let bool_op = matches!(operator.as_str(), "&&" | "||");
                let shift_op = matches!(operator.as_str(), "<<" | ">>");
                let bit_op = matches!(operator.as_str(), "&" | "^" | "|" | "<<" | ">>");
                let int_expected = expected.filter(|t| integer(t));
                let expected_num = if bit_op {
                    // Untyped literal expressions keep the hashing default.
                    int_expected
                        .or_else(|| memobits_syntax::numeric::is_literal_tree(left).then_some(&U32))
                } else {
                    expected.filter(|t| numeric(t))
                };
                let left_is_literal = matches!(&left.kind, ExprKind::Number(raw) if raw.suffix.is_none())
                    || matches!(&left.kind, ExprKind::Unary { operator, operand }
                            if (operator == "+" || operator == "-")
                                && matches!(&operand.kind, ExprKind::Number(raw) if raw.suffix.is_none()));
                let equality = matches!(operator.as_str(), "==" | "!=");
                let (left_ty, right_ty) = if equality && self.unbound_variant_name(left) {
                    let right_ty = read_type(self.expr(right, None));
                    let left_ty = read_type(self.expr(left, Some(&right_ty)));
                    (left_ty, right_ty)
                } else if !bool_op
                    && !shift_op
                    && (if bit_op { int_expected } else { expected_num }).is_none()
                    && left_is_literal
                {
                    // Resolve the right operand once, then use its numeric type
                    // to constrain a literal on the left.
                    let right_hint = (bit_op && memobits_syntax::numeric::is_literal_tree(right))
                        .then_some(&U32);
                    let right_ty = read_type(self.expr(right, right_hint));
                    let left_ty = read_type(self.expr(left, Some(&right_ty)));
                    (left_ty, right_ty)
                } else {
                    let left_ty = read_type(
                        self.expr(left, if bool_op { Some(&BOOL) } else { expected_num }),
                    );
                    let overloaded_arithmetic =
                        matches!(
                            operator.as_str(),
                            "+" | "-" | "*" | "/" | "%" | "&" | "^" | "|" | "<<" | ">>"
                        ) && matches!(left_ty, Ty::Struct(..) | Ty::Enum(..));
                    let overloaded_equality = matches!(operator.as_str(), "==" | "!=")
                        && matches!(left_ty, Ty::Struct(..) | Ty::Enum(..));
                    let right_ty = read_type(self.expr(
                        right,
                        if bool_op {
                            Some(&BOOL)
                        } else if equality
                            && matches!(left_ty, Ty::Enum(..))
                            && self.unbound_variant_name(right)
                        {
                            Some(&left_ty)
                        } else if overloaded_arithmetic || overloaded_equality {
                            None
                        } else if shift_op {
                            Some(&U32)
                        } else {
                            Some(&left_ty)
                        },
                    ));
                    (left_ty, right_ty)
                };
                if left_ty == Ty::Never || (right_ty == Ty::Never && !bool_op) {
                    return Ty::Never;
                }
                if matches!(operator.as_str(), "+" | "-" | "*" | "/" | "%")
                    && (matches!(left_ty, Ty::Array(..)) || matches!(right_ty, Ty::Array(..)))
                {
                    self.error(
                        17,
                        expr.span,
                        "arrays do not support user-defined arithmetic",
                    );
                    return Ty::Error;
                }
                if matches!(left_ty, Ty::Struct(..) | Ty::Enum(..)) && left_ty != Ty::Error {
                    if let Some(op_iface) = binary_overload(operator.as_str()) {
                        let interface_name = op_iface.interface;
                        let method_name = op_iface.method;
                        let operator_name = op_iface.display;
                        let add_interface = qualified_interface(
                            &self.module,
                            &self.imports,
                            &Type {
                                span: expr.span,
                                path: vec![
                                    "core".to_owned(),
                                    "ops".to_owned(),
                                    interface_name.to_owned(),
                                ],
                                arguments: Vec::new(),
                            },
                        );
                        let forwarded = self.generic_evidence.iter().find(|evidence| {
                            evidence.interface == add_interface
                                && evidence.candidate.target == left_ty
                        });
                        let matching = if let Some(evidence) = forwarded {
                            vec![evidence.candidate.clone()]
                        } else {
                            self.extension_candidates
                                .iter()
                                .filter(|candidate| {
                                    candidate.interface.as_deref() == Some(add_interface.as_str())
                                        && candidate.target == left_ty
                                        && candidate.methods.contains_key(method_name)
                                })
                                .cloned()
                                .collect::<Vec<_>>()
                        };
                        let applicable = matching
                            .iter()
                            .filter(|candidate| {
                                candidate.visible
                                    && (candidate.local
                                        || candidate.public_methods.contains(method_name))
                            })
                            .cloned()
                            .collect::<Vec<_>>();
                        if applicable.len() > 1 {
                            self.error(
                                7,
                                expr.span,
                                format!(
                                    "ambiguous {operator_name} implementation for `{operator}`"
                                ),
                            );
                            return Ty::Error;
                        }
                        if let Some(candidate) = applicable.first() {
                            let (receiver_access, parameters, result, _, function) =
                                candidate.methods.get(method_name).cloned().unwrap();
                            if receiver_access != Access::Owned
                                || parameters.len() != 1
                                || parameters[0].access != IrAccess::Owned
                                || parameters[0].ty != right_ty
                            {
                                self.error(7, expr.span, format!("{operator_name} requires an owned receiver and an owned operand matching its associated Rhs"));
                                return Ty::Error;
                            }
                            if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                                let signature = match ir_scalar_function(&Ty::Function(
                                    vec![
                                        FunctionParameter {
                                            access: IrAccess::Owned,
                                            reassignable: false,
                                            ty: left_ty.clone(),
                                        },
                                        parameters[0].clone(),
                                    ],
                                    Box::new(result.clone()),
                                    false,
                                    None,
                                )) {
                                    Some(IrType::Function(signature)) => signature,
                                    _ => return Ty::Error,
                                };
                                facts.selected_operators.push(SelectedCall {
                                    expression,
                                    function,
                                    receiver_access,
                                    signature,
                                });
                            }
                            return result;
                        }
                        self.error(
                            7,
                            expr.span,
                            if matching.is_empty() {
                                format!(
                                "no visible {operator_name} implementation for this operand type"
                            )
                            } else {
                                format!(
                                "matching {operator_name} implementation is private or inactive"
                            )
                            },
                        );
                        return Ty::Error;
                    }
                }
                if matches!(operator.as_str(), "==" | "!=")
                    && matches!(left_ty, Ty::Struct(..) | Ty::Enum(..))
                    && left_ty != Ty::Error
                {
                    let interface_key = qualified_interface(
                        &self.module,
                        &self.imports,
                        &Type {
                            span: expr.span,
                            path: vec!["core".into(), "ops".into(), "PartialEq".into()],
                            arguments: Vec::new(),
                        },
                    );
                    let matching = self
                        .generic_evidence
                        .iter()
                        .find(|evidence| {
                            evidence.interface == interface_key
                                && evidence.candidate.target == left_ty
                        })
                        .map(|evidence| vec![evidence.candidate.clone()])
                        .unwrap_or_else(|| {
                            self.extension_candidates
                                .iter()
                                .filter(|candidate| {
                                    candidate.interface.as_deref() == Some(interface_key.as_str())
                                        && candidate.target == left_ty
                                        && candidate.methods.contains_key("eq")
                                })
                                .cloned()
                                .collect()
                        });
                    let applicable = matching
                        .iter()
                        .filter(|candidate| {
                            candidate.visible
                                && (candidate.local || candidate.public_methods.contains("eq"))
                        })
                        .cloned()
                        .collect::<Vec<_>>();
                    if applicable.len() > 1 {
                        self.error(
                            7,
                            expr.span,
                            format!("ambiguous PartialEq implementation for `{operator}`"),
                        );
                        return Ty::Error;
                    }
                    if let Some(candidate) = applicable.first() {
                        let (receiver_access, parameters, result, _, function) =
                            candidate.methods.get("eq").cloned().unwrap();
                        if receiver_access != Access::Borrow
                            || parameters.len() != 1
                            || parameters[0].access != IrAccess::Owned
                            || parameters[0].ty != right_ty
                            || result != BOOL
                        {
                            self.error(7, expr.span, "PartialEq requires a borrowed receiver, an owned matching operand, and Bool result");
                            return Ty::Error;
                        }
                        if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                            let signature = match ir_scalar_function(&Ty::Function(
                                vec![
                                    FunctionParameter {
                                        access: IrAccess::Borrow,
                                        reassignable: false,
                                        ty: left_ty.clone(),
                                    },
                                    parameters[0].clone(),
                                ],
                                Box::new(BOOL),
                                false,
                                None,
                            )) {
                                Some(IrType::Function(signature)) => signature,
                                _ => return Ty::Error,
                            };
                            facts.selected_operators.push(SelectedCall {
                                expression,
                                function,
                                receiver_access,
                                signature,
                            });
                            if operator == "!=" {
                                facts.negated_operators.push(expression);
                            }
                        }
                        return BOOL;
                    }
                    if let (true, Ty::Enum(enum_id, _)) = (matching.is_empty(), &left_ty) {
                        if right_ty == left_ty && self.is_payload_free_enum(*enum_id) {
                            if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                                facts.enum_equalities.push(expression);
                            }
                            return BOOL;
                        }
                    }
                    self.error(
                        7,
                        expr.span,
                        if matching.is_empty() {
                            if matches!(left_ty, Ty::Enum(..)) {
                                "enums without a visible PartialEq implementation cannot be compared with `==` or `!=`; use `match` to inspect the variant"
                            } else {
                                "no visible PartialEq implementation for this operand type"
                            }
                        } else {
                            "matching PartialEq implementation is private or inactive"
                        },
                    );
                    if matching.is_empty() && matches!(left_ty, Ty::Enum(..)) {
                        self.prioritize_enum_equality_error(operand_diagnostics_start, left, right);
                    }
                    return Ty::Error;
                }
                if matches!(operator.as_str(), "==" | "!=")
                    && matches!(right_ty, Ty::Enum(..))
                    && !matches!(left_ty, Ty::Enum(..))
                {
                    self.error(
                        7,
                        expr.span,
                        "enum equality requires a visible `PartialEq` implementation on the left operand; use `match` to inspect the variant",
                    );
                    if left_ty != Ty::Error {
                        self.prioritize_enum_equality_error(operand_diagnostics_start, left, right);
                    }
                    return BOOL;
                }
                if let Some(op_iface) =
                    comparison_overload(operator.as_str()).filter(|op| op.interface == "PartialOrd")
                {
                    if matches!(left_ty, Ty::Struct(..) | Ty::Enum(..)) && left_ty != Ty::Error {
                        let method_name = op_iface.method;
                        let interface_key = qualified_interface(
                            &self.module,
                            &self.imports,
                            &Type {
                                span: expr.span,
                                path: vec!["core".into(), "ops".into(), op_iface.interface.into()],
                                arguments: Vec::new(),
                            },
                        );
                        let matching = self
                            .generic_evidence
                            .iter()
                            .find(|evidence| {
                                evidence.interface == interface_key
                                    && evidence.candidate.target == left_ty
                            })
                            .map(|evidence| vec![evidence.candidate.clone()])
                            .unwrap_or_else(|| {
                                self.extension_candidates
                                    .iter()
                                    .filter(|candidate| {
                                        candidate.interface.as_deref()
                                            == Some(interface_key.as_str())
                                            && candidate.target == left_ty
                                            && candidate.methods.contains_key(method_name)
                                    })
                                    .cloned()
                                    .collect()
                            });
                        let applicable = matching
                            .iter()
                            .filter(|candidate| {
                                candidate.visible
                                    && (candidate.local
                                        || candidate.public_methods.contains(method_name))
                            })
                            .cloned()
                            .collect::<Vec<_>>();
                        if applicable.len() > 1 {
                            self.error(
                                7,
                                expr.span,
                                format!("ambiguous PartialOrd implementation for `{operator}`"),
                            );
                            return Ty::Error;
                        }
                        if let Some(candidate) = applicable.first() {
                            let (receiver_access, parameters, result, _, function) =
                                candidate.methods.get(method_name).cloned().unwrap();
                            if receiver_access != Access::Borrow
                                || parameters.len() != 1
                                || parameters[0].access != IrAccess::Owned
                                || parameters[0].ty != right_ty
                                || result != BOOL
                            {
                                self.error(7, expr.span, "PartialOrd requires a borrowed receiver, an owned matching operand, and Bool result");
                                return Ty::Error;
                            }
                            if let Some((facts, expression)) = self.facts.as_mut().zip(id) {
                                let signature = match ir_scalar_function(&Ty::Function(
                                    vec![
                                        FunctionParameter {
                                            access: IrAccess::Borrow,
                                            reassignable: false,
                                            ty: left_ty.clone(),
                                        },
                                        parameters[0].clone(),
                                    ],
                                    Box::new(BOOL),
                                    false,
                                    None,
                                )) {
                                    Some(IrType::Function(signature)) => signature,
                                    _ => return Ty::Error,
                                };
                                facts.selected_operators.push(SelectedCall {
                                    expression,
                                    function,
                                    receiver_access,
                                    signature,
                                });
                            }
                            return BOOL;
                        }
                        self.error(
                            7,
                            expr.span,
                            if matching.is_empty() {
                                "no visible PartialOrd implementation for this operand type"
                            } else {
                                "matching PartialOrd implementation is private or inactive"
                            },
                        );
                        return Ty::Error;
                    }
                }
                match operator.as_str() {
                    "&&" | "||" => {
                        self.ensure(&left_ty, &BOOL, left.span);
                        self.ensure(&right_ty, &BOOL, right.span);
                        BOOL
                    }
                    "&" | "^" | "|" => {
                        if !integer(&left_ty) && left_ty != Ty::Error {
                            self.error(7, left.span, "bitwise operators require integers");
                        }
                        self.ensure(&right_ty, &left_ty, right.span);
                        if integer(&left_ty) {
                            left_ty
                        } else {
                            Ty::Error
                        }
                    }
                    "<<" | ">>" => {
                        if !integer(&left_ty) && left_ty != Ty::Error {
                            self.error(7, left.span, "shift requires integers");
                        }
                        self.ensure(&right_ty, &U32, right.span);
                        if integer(&left_ty) {
                            left_ty
                        } else {
                            Ty::Error
                        }
                    }
                    "+" | "-" | "*" | "/" | "%" => {
                        if !numeric(&left_ty) && left_ty != Ty::Error {
                            self.error(7, left.span, "arithmetic requires numbers");
                        }
                        if operator == "%" && !integer(&left_ty) && left_ty != Ty::Error {
                            self.error(7, expr.span, "remainder requires integers");
                        }
                        self.ensure(&right_ty, &left_ty, right.span);
                        if numeric(&left_ty) {
                            left_ty
                        } else {
                            Ty::Error
                        }
                    }
                    "<" | "<=" | ">" | ">=" => {
                        if !numeric(&left_ty) && left_ty != Ty::Error {
                            self.error(7, left.span, "ordering requires numbers");
                        }
                        self.ensure(&right_ty, &left_ty, right.span);
                        BOOL
                    }
                    "==" | "!=" => {
                        if matches!(left_ty, Ty::Enum(..)) {
                            self.error(
                                7,
                                left.span,
                                "enums cannot be compared with `==` or `!=` yet; use `match` to inspect the variant",
                            );
                        } else if matches!(left_ty, Ty::Function(..)) {
                            self.error(
                                7,
                                left.span,
                                "function values cannot be compared with `==` or `!=`; they have no equality",
                            );
                        } else if !numeric(&left_ty)
                            && left_ty != BOOL
                            && left_ty != Ty::Primitive("char")
                            && left_ty != Ty::Error
                        {
                            self.error(7, left.span, "equality requires numeric or Bool operands");
                        }
                        self.ensure(&right_ty, &left_ty, right.span);
                        BOOL
                    }
                    _ => {
                        self.error(
                            7,
                            expr.span,
                            format!("unsupported binary operator '{operator}'"),
                        );
                        Ty::Error
                    }
                }
            }
            ExprKind::Call {
                callee,
                type_arguments,
                arguments,
                interface,
                ..
            } => {
                if let Some(interface) = interface {
                    return self.interface_selected_call(
                        expr,
                        id,
                        callee,
                        type_arguments,
                        arguments,
                        interface,
                        expected,
                    );
                }
                if let ExprKind::Path(path) = &callee.kind {
                    if let [marker, parameter, interface @ .., member] = path.as_slice() {
                        if marker == memobits_syntax::BOUND_CONSTANT {
                            let key = self.projection_key(interface, expr.span);
                            let function = self
                                .generic_evidence
                                .iter()
                                .find(|e| e.parameter == *parameter && e.interface == key)
                                .and_then(|e| {
                                    let name = memobits_syntax::interface_constant_accessor(
                                        e.candidate.span.start,
                                        member,
                                    );
                                    let path = format!("{}::{name}", e.candidate.module);
                                    Some((
                                        *self.qualified_function_ids.get(&path)?,
                                        self.qualified_functions.get(&path)?.clone(),
                                    ))
                                });
                            let Some(function) = function else {
                                self.error(7,expr.span,format!("no bound supplies interface constant '{parameter}::{key}::{member}'"));
                                return Ty::Error;
                            };
                            self.generic_path_targets
                                .insert(&**callee as *const Expr as usize, function);
                        }
                    }
                    let self_type = path
                        .first()
                        .is_some_and(|part| part == memobits_syntax::SELF_CONSTRUCTOR);
                    let target = if self_type {
                        &path[1..]
                    } else {
                        path.as_slice()
                    };
                    if let [name] = target {
                        if !self_type && self.lookup(name).is_none() {
                            if let Some(ty) = self.generic_types.get(name) {
                                let constructor = self.bound_constructor(name, ty);
                                let Some(function) = constructor else {
                                    self.error(7,expr.span,format!("'{name}()' requires a core::ops::Construct bound and implementation"));
                                    return Ty::Error;
                                };
                                self.generic_path_targets
                                    .insert(&**callee as *const Expr as usize, function);
                            }
                        }
                    }
                    let shadowed = !self_type
                        && matches!(target, [name] if self.lookup(name).is_some() || self.functions.contains_key(name) || self.generic_types.contains_key(name) || self.generic_consts.contains_key(name));
                    if !shadowed {
                        if let Some(ty) = self.table.bodyless_type(&self.module, target) {
                            if !arguments.is_empty() || !type_arguments.is_empty() {
                                for argument in arguments {
                                    self.expr(argument, None);
                                }
                                self.error(
                                    10,
                                    expr.span,
                                    "a bodyless constructor takes no arguments or type arguments",
                                );
                                return Ty::Error;
                            }
                            if let Some((facts, id)) = self.facts.as_mut().zip(id) {
                                facts.bodyless_constructors.push(id);
                            }
                            return ty;
                        }
                    }
                    if self_type {
                        self.error(23, expr.span, "Self() requires a bodyless nominal type");
                        return Ty::Error;
                    }
                    if let [name] = path.as_slice() {
                        // Generated polling must still move out the state when
                        // a source declaration shadows the replace intrinsic.
                        if name == memobits_syntax::TASK_REPLACE {
                            return self.explicit_replace(expr.span, arguments, id);
                        }
                        if let Some(intrinsic) = intrinsics::lookup_unqualified(name) {
                            if self.lookup(name).is_none()
                                && !self.functions.contains_key(name)
                                && !self.imports.contains_key(name)
                            {
                                return match intrinsic {
                                    IntrinsicId::Drop => {
                                        self.explicit_drop(expr.span, arguments, id)
                                    }
                                    IntrinsicId::Replace => {
                                        self.explicit_replace(expr.span, arguments, id)
                                    }
                                    IntrinsicId::Swap => {
                                        self.explicit_swap(expr.span, arguments, id)
                                    }
                                    IntrinsicId::Unbox => {
                                        self.explicit_unbox(expr.span, arguments, id)
                                    }
                                    IntrinsicId::Assert => {
                                        self.explicit_assert(expr.span, arguments, id)
                                    }
                                    IntrinsicId::BoxNew | IntrinsicId::CharFromU32 => {
                                        unreachable!("non-unqualified intrinsic")
                                    }
                                };
                            }
                        }
                    }
                    if path.len() == 2
                        && intrinsics::lookup_associated(&path[0], &path[1]).is_some()
                        && self.lookup(&path[0]).is_none()
                        && !self.imports.contains_key(&path[0])
                    {
                        return self.builtin_associated_call(expr, id, path, arguments);
                    }
                    if memobits_syntax::templates::is_list_with_capacity_path(path)
                        && self.lookup("List").is_none()
                        && self
                            .imports
                            .get("List")
                            .is_none_or(|path| path == "alloc::List")
                        && !self.functions.contains_key("List")
                    {
                        let Some(Ty::List(element)) = expected else {
                            for argument in arguments {
                                self.expr(argument, None);
                            }
                            self.error(
                                7,
                                expr.span,
                                "List::with_capacity needs an expected List<T> type; annotate the destination",
                            );
                            return Ty::Error;
                        };
                        if arguments.len() != 1 {
                            self.error(10, expr.span, "with_capacity() expects one capacity");
                            for argument in arguments {
                                self.expr(argument, None);
                            }
                            return Ty::Error;
                        }
                        let expected_capacity = Ty::Primitive("u32");
                        let capacity =
                            read_type(self.expr(&arguments[0], Some(&expected_capacity)));
                        self.ensure(&capacity, &expected_capacity, arguments[0].span);
                        let ty = if capacity == Ty::Never {
                            Ty::Never
                        } else {
                            Ty::List(element.clone())
                        };
                        if ty != Ty::Error {
                            if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
                                facts.list_with_capacity.push(expression);
                            }
                        }
                        return ty;
                    }
                    if path.as_slice() == ["Box"]
                        && self.lookup("Box").is_none()
                        && !self.functions.contains_key("Box")
                        && self
                            .imports
                            .get("Box")
                            .is_none_or(|path| path == "alloc::Box")
                        && !self.table.has_box_nominal(&self.module)
                    {
                        return self.box_constructor(expr, arguments, id, expected);
                    }
                    if let Some((template, variant)) = self.prelude_variant(path) {
                        return self.infer_variant(
                            expr,
                            id,
                            template,
                            variant,
                            Some(arguments),
                            expected,
                        );
                    }
                }
                if let ExprKind::Field { base, name } = &callee.kind {
                    let mut checked_float_receiver = None;
                    if let Some(operation) = memobits_core::float::FloatOperation::resolve(name) {
                        let hint = expected.filter(|ty| {
                            (floating(ty) && !operation.predicate())
                                || (integer(ty)
                                    && memobits_core::CoreRegistry::resolve(name).is_some_and(
                                        |method| {
                                            matches!(
                                                method.signature().result,
                                                memobits_core::Output::Scalar(_)
                                            )
                                        },
                                    ))
                        });
                        self.allow_array_value(base);
                        let raw = self.expr(base, hint);
                        let receiver = read_type(raw.clone());
                        if integer(&receiver)
                            && operation != memobits_core::float::FloatOperation::Abs
                            && !self.extension_candidates.iter().any(|candidate| {
                                candidate.interface.is_none()
                                    && candidate.methods.contains_key(name)
                                    && candidate.target == receiver
                            })
                        {
                            self.error(
                                7,
                                base.span,
                                format!("{name}() requires a floating-point receiver"),
                            );
                            return Ty::Error;
                        }
                        if floating(&receiver) {
                            if self.extension_candidates.iter().any(|candidate| {
                                candidate.interface.is_none()
                                    && candidate.methods.contains_key(name)
                                    && candidate.target == receiver
                            }) {
                                return self.resolve_inherent_method_call(
                                    expr,
                                    base,
                                    raw,
                                    name,
                                    type_arguments,
                                    arguments,
                                    expected,
                                    id,
                                    false,
                                );
                            }
                            *builtin_method = Some(BuiltinMethod::Float(operation));
                            if !arguments.is_empty() {
                                self.error(10, expr.span, format!("{name}() expects 0 arguments"));
                                return Ty::Error;
                            }
                            if !type_arguments.is_empty() {
                                self.error(
                                    10,
                                    expr.span,
                                    format!("{name}() expects no type arguments"),
                                );
                                return Ty::Error;
                            }
                            return if operation.predicate() {
                                BOOL
                            } else {
                                receiver
                            };
                        }
                        checked_float_receiver = Some(raw);
                    }
                    if name == "to_u32" {
                        *builtin_method = Some(BuiltinMethod::ToU32);
                        if !arguments.is_empty() {
                            self.error(7, expr.span, "to_u32() takes no arguments");
                            return Ty::Error;
                        }
                        let source = self.expr(base, None);
                        return self.cast_u8_to_u32(source, expr.span);
                    }
                    if let Some(method) = memobits_core::CoreRegistry::resolve(name) {
                        let has_extension = self.extension_candidates.iter().any(|candidate| {
                            candidate.interface.is_none() && candidate.methods.contains_key(name)
                        });
                        let receiver = if has_extension {
                            let hint = expected.filter(|ty| {
                                integer(ty)
                                    && matches!(
                                        method.signature().result,
                                        memobits_core::Output::Scalar(_)
                                    )
                            });
                            self.allow_array_value(base);
                            let raw = checked_float_receiver
                                .take()
                                .unwrap_or_else(|| self.expr(base, hint));
                            let (target, _) = peel_boxes(read_type(raw.clone()));
                            if matches!(target, Ty::Struct(..) | Ty::Enum(..))
                                || self.extension_candidates.iter().any(|candidate| {
                                    candidate.interface.is_none()
                                        && candidate.methods.contains_key(name)
                                        && candidate.target == target
                                })
                            {
                                return self.resolve_inherent_method_call(
                                    expr,
                                    base,
                                    raw,
                                    name,
                                    type_arguments,
                                    arguments,
                                    expected,
                                    id,
                                    false,
                                );
                            }
                            Some(read_type(raw))
                        } else {
                            checked_float_receiver.take().map(read_type)
                        };
                        {
                            *core_method = Some(method);
                            return self.integer_method(
                                method,
                                expr,
                                base,
                                name,
                                arguments,
                                |checker| {
                                    let hint = expected.filter(|ty| {
                                        integer(ty)
                                            && matches!(
                                                method.signature().result,
                                                memobits_core::Output::Scalar(_)
                                            )
                                    });
                                    receiver.unwrap_or_else(|| read_type(checker.expr(base, hint)))
                                },
                            );
                        }
                    }
                    let access = match name.as_str() {
                        "borrow" => Some(IrAccess::Borrow),
                        "share" => Some(IrAccess::Share),
                        _ => None,
                    };
                    if let Some(access) = access {
                        *builtin_method = Some(BuiltinMethod::Reference(access));
                        return self.reference_conversion(expr, base, arguments, access, expected);
                    }
                    if name == "copy" {
                        self.allow_array_value(base);
                        let receiver = self.expr(base, None);
                        if matches!(read_type(receiver.clone()), Ty::Struct(..) | Ty::Enum(..))
                            && self
                                .extension_candidates
                                .iter()
                                .any(|c| c.interface.is_none() && c.methods.contains_key(name))
                        {
                            return self.resolve_inherent_method_call(
                                expr,
                                base,
                                receiver,
                                name,
                                type_arguments,
                                arguments,
                                expected,
                                id,
                                false,
                            );
                        }
                        *builtin_method = Some(BuiltinMethod::Copy);
                        return self.copy_conversion(expr, receiver, arguments);
                    }
                    let mut receiver_hint = checked_float_receiver;
                    // Resolve inherent methods against the actual receiver type, including
                    // call results and projections. Reuse the checked receiver if a
                    // built-in handles the call instead.
                    if self.extension_candidates.iter().any(|candidate| {
                        candidate.interface.is_none() && candidate.methods.contains_key(name)
                    }) {
                        self.allow_array_value(base);
                        let previous = self.concat_destination;
                        if name != "concat" && name != "view" {
                            self.concat_destination = Some(base.as_ref() as *const Expr as usize);
                        }
                        let raw = receiver_hint
                            .take()
                            .unwrap_or_else(|| self.expr(base, None));
                        self.concat_destination = previous;
                        let (target, _) = peel_boxes(read_type(raw.clone()));
                        let outcome = matches!(&target, Ty::Enum(id, _) if self.table.enum_template(*id)
                            .is_some_and(|t| matches!(t.id, registry::TemplateId::Option | registry::TemplateId::Result)))
                            && BuiltinMethod::resolve_outcome_predicate(name).is_some();
                        let matches = (!outcome && matches!(target, Ty::Struct(..) | Ty::Enum(..)))
                            || self.extension_candidates.iter().any(|candidate| {
                                candidate.interface.is_none()
                                    && candidate.methods.contains_key(name)
                                    && candidate.target == target
                            });
                        if matches {
                            return self.resolve_inherent_method_call(
                                expr,
                                base,
                                raw,
                                name,
                                type_arguments,
                                arguments,
                                expected,
                                id,
                                false,
                            );
                        }
                        receiver_hint = Some(raw);
                    }
                    if matches!(name.as_str(), "validate_utf8" | "to_utf8_string") {
                        let method = if name == "to_utf8_string" {
                            BuiltinMethod::ToUtf8String
                        } else {
                            BuiltinMethod::ValidateUtf8
                        };
                        *builtin_method = Some(method);
                        return self.byte_utf8(
                            expr,
                            base,
                            method,
                            arguments,
                            receiver_hint.clone(),
                        );
                    }
                    if matches!(name.as_str(), "view_str" | "view_str_checked") {
                        let checked = name == "view_str_checked";
                        *builtin_method = Some(if checked {
                            BuiltinMethod::ViewStrChecked
                        } else {
                            BuiltinMethod::ViewStr
                        });
                        return self.byte_view_str(
                            expr,
                            base,
                            arguments,
                            receiver_hint.clone(),
                            checked,
                        );
                    }
                    if matches!(name.as_str(), "contains" | "index_of") {
                        let method = if name == "index_of" {
                            BuiltinMethod::IndexOf
                        } else {
                            BuiltinMethod::Contains
                        };
                        *builtin_method = Some(method);
                        return self.collection_search(
                            expr,
                            base,
                            method,
                            arguments,
                            receiver_hint.clone(),
                        );
                    }
                    if let Some(method) = BuiltinMethod::resolve_outcome_predicate(name) {
                        if let Some(ty) = self.outcome_predicate(
                            expr,
                            base,
                            method,
                            arguments,
                            receiver_hint.clone(),
                        ) {
                            *builtin_method = Some(method);
                            return ty;
                        }
                    }
                    if name == "get" {
                        *builtin_method = Some(BuiltinMethod::ListGet);
                        return self.list_get(expr, base, arguments, receiver_hint.clone());
                    }
                    if name == "capacity" {
                        *builtin_method = Some(BuiltinMethod::ListCapacity);
                        return self.list_capacity(expr, base, arguments, receiver_hint.clone());
                    }
                    if let Some(method) = BuiltinMethod::resolve_list_mutation(name) {
                        *builtin_method = Some(method);
                        return self.list_mutation(
                            expr,
                            base,
                            method,
                            arguments,
                            receiver_hint.clone(),
                        );
                    }
                    if matches!(name.as_str(), "push_str" | "try_push_str") {
                        *builtin_method = Some(if name == "try_push_str" {
                            BuiltinMethod::StringTryPushStr
                        } else {
                            BuiltinMethod::StringPushStr
                        });
                        return self.string_push_str(
                            expr,
                            base,
                            name,
                            arguments,
                            receiver_hint.clone(),
                        );
                    }
                    if let Some(op) = StrOp::resolve(name) {
                        if op.searches() || op == StrOp::View {
                            let local_type = match &base.kind {
                                ExprKind::Path(path) if path.len() == 1 => self
                                    .lookup(&path[0])
                                    .map(|binding| peel_boxes(read_type(binding.ty.clone())).0),
                                _ => None,
                            };
                            let has_string_extension =
                                self.extension_candidates.iter().any(|candidate| {
                                    candidate.interface.is_none()
                                        && candidate.target == Ty::String
                                        && candidate.methods.contains_key(name)
                                });
                            if !has_string_extension
                                && local_type.as_ref().is_none_or(|ty| *ty == Ty::String)
                            {
                                let previous = self.concat_destination;
                                self.concat_destination =
                                    Some(base.as_ref() as *const Expr as usize);
                                self.allow_array_value(base);
                                let receiver = receiver_hint
                                    .clone()
                                    .map(|ty| {
                                        self.checked_builtin_receiver(base, ty, op != StrOp::View)
                                    })
                                    .unwrap_or_else(|| {
                                        self.builtin_receiver(base, op != StrOp::View)
                                    });
                                self.concat_destination = previous;
                                if receiver == Ty::String {
                                    return self.string_read(
                                        expr,
                                        base,
                                        (name, op),
                                        string_method,
                                        builtin_method,
                                        arguments,
                                        Some(receiver),
                                    );
                                }
                            }
                        } else {
                            return self.string_read(
                                expr,
                                base,
                                (name, op),
                                string_method,
                                builtin_method,
                                arguments,
                                receiver_hint.clone(),
                            );
                        }
                    }
                    if self.extension_candidates.iter().any(|candidate| {
                        candidate.interface.is_none() && candidate.methods.contains_key(name)
                    }) {
                        self.allow_array_value(base);
                        let receiver = receiver_hint.unwrap_or_else(|| self.expr(base, None));
                        return self.resolve_inherent_method_call(
                            expr,
                            base,
                            receiver,
                            name,
                            type_arguments,
                            arguments,
                            expected,
                            id,
                            false,
                        );
                    }
                }
                if let ExprKind::OptionalField { base, name } = &callee.kind {
                    self.allow_array_value(base);
                    let opt_ty = read_type(self.expr(base, None));
                    let Some(inner_ty) = self.option_inner_type(
                        &opt_ty,
                        expr.span,
                        "optional chaining requires an Option value",
                    ) else {
                        for arg in arguments {
                            self.expr(arg, None);
                        }
                        return Ty::Error;
                    };
                    let method_result = if let Some(method) =
                        memobits_core::CoreRegistry::resolve(name)
                            .filter(|_| integer(&inner_ty) && type_arguments.is_empty())
                    {
                        *core_method = Some(method);
                        self.integer_method(method, expr, base, name, arguments, |_| inner_ty)
                    } else {
                        self.resolve_inherent_method_call(
                            expr,
                            base,
                            inner_ty,
                            name,
                            type_arguments,
                            arguments,
                            expected,
                            id,
                            true,
                        )
                    };
                    let (wrapped, flattened) = self.wrap_optional_result(method_result, expr.span);
                    if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
                        facts.optional_chains.push(OptionalChainFact {
                            expression,
                            flattened,
                        });
                    }
                    return wrapped;
                }
                if matches!(&callee.kind, ExprKind::Path(path) if path.len() == 1) {
                    self.closure_uses.insert(&**callee as *const Expr as usize);
                }
                if self.direct_callee(callee) {
                    self.direct_callees
                        .insert(&**callee as *const Expr as usize);
                }
                if !type_arguments.is_empty() {
                    self.error(
                        7,
                        expr.span,
                        "explicit generic arguments require a generic function or inherent method",
                    );
                    return Ty::Error;
                }
                let ty = self.expr(callee, None);
                // A `borrow fn` / `share fn` parameter (or a capture of a
                // function value) is called through its reference.
                let ty = match ty {
                    Ty::Reference { inner, .. } if matches!(*inner, Ty::Function(..)) => *inner,
                    other => other,
                };
                if let Ty::Function(params, result, var, _source) = ty {
                    if var && !self.place_mutable(callee) {
                        self.error(
                            4,
                            callee.span,
                            format!(
                                "a `var fn` value changes its environment when called, so it needs a mutable place{}; declare it with var, take it as a `share` parameter or call a temporary",
                                root_note(callee)
                            ),
                        );
                    }
                    let direct = self.direct_callee(callee);
                    if params.len() != arguments.len() {
                        self.error(
                            10,
                            expr.span,
                            format!(
                                "expected {} arguments, found {}",
                                params.len(),
                                arguments.len()
                            ),
                        );
                    }
                    let mut diverges = false;
                    let previous_value_call = std::mem::replace(&mut self.value_call, !direct);
                    for (i, arg) in arguments.iter().enumerate() {
                        let actual = self.check_call_argument(arg, params.get(i), direct);
                        diverges |= actual == Ty::Never;
                    }
                    self.value_call = previous_value_call;
                    if diverges {
                        Ty::Never
                    } else {
                        *result
                    }
                } else {
                    for arg in arguments {
                        self.expr(arg, None);
                    }
                    if ty != Ty::Error {
                        self.error(11, callee.span, "expression is not callable");
                    }
                    Ty::Error
                }
            }
            ExprKind::Field {
                base,
                name: field_name,
            } => {
                let ty = self.field_read(base, field_name, expr);
                if matches!(ty, Ty::Error) {
                    self.failed_fields.insert(expr as *const Expr as usize);
                }
                ty
            }
            ExprKind::OptionalField {
                base,
                name: field_name,
            } => {
                self.allow_array_value(base);
                let opt_ty = read_type(self.expr(base, None));
                let Some(inner_ty) = self.option_inner_type(
                    &opt_ty,
                    expr.span,
                    "optional chaining requires an Option value",
                ) else {
                    self.failed_fields.insert(expr as *const Expr as usize);
                    return Ty::Error;
                };
                let field_ty = self.field_read_on_ty(inner_ty, field_name, expr);
                if matches!(field_ty, Ty::Error) {
                    self.failed_fields.insert(expr as *const Expr as usize);
                    return Ty::Error;
                }
                let (wrapped, flattened) = self.wrap_optional_result(field_ty, expr.span);
                if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
                    facts.optional_chains.push(OptionalChainFact {
                        expression,
                        flattened,
                    });
                }
                wrapped
            }
            ExprKind::Struct {
                path,
                type_arguments,
                fields,
            } => {
                let from_constant = path
                    .first()
                    .is_some_and(|part| part == memobits_syntax::CONST_RECORD);
                let path = if from_constant {
                    &path[1..]
                } else {
                    path.as_slice()
                };
                let contextual = path.is_empty() && type_arguments.is_empty();
                let update = fields
                    .last()
                    .is_some_and(|field| field.name == memobits_syntax::RECORD_BASE);
                if update
                    && contextual
                    && !matches!(expected, Some(Ty::Struct(id, _)) if !self.table.info(*id).module.starts_with('\0'))
                {
                    self.error(
                        23,
                        expr.span,
                        "record update requires a named or expected record type",
                    );
                    return Ty::Error;
                }
                let target = if contextual {
                    match expected {
                        Some(ty @ Ty::Struct(id, _))
                            if !self.table.info(*id).module.starts_with('\0') =>
                        {
                            ty.clone()
                        }
                        _ => return self.anonymous_record(expr, fields, expected),
                    }
                } else {
                    self.type_path(&Type {
                        span: expr.span,
                        path: path.to_vec(),
                        arguments: type_arguments.clone(),
                    })
                };
                if self.lowering && !self.array_allowed(expr) {
                    self.error(
                        17,
                        expr.span,
                        "struct literals must be used as an owned value (binding initializer, assignment, argument, result or branch value); they cannot be a temporary or field base",
                    );
                }
                let table = Rc::clone(&self.table);
                let info_storage = match &target {
                    Ty::Struct(id, _) | Ty::Tuple(id, _, _) => Some(table.info(*id)),
                    Ty::Error => None,
                    other => {
                        self.error(
                            23,
                            expr.span,
                            format!("'{}' is not a struct type", name(other)),
                        );
                        None
                    }
                };
                if update
                    && (matches!(target, Ty::Tuple(..))
                        || info_storage
                            .as_ref()
                            .is_some_and(|info| info.module.starts_with('\0')))
                {
                    self.error(23, expr.span, "record update requires a nominal record");
                }
                let info = info_storage.as_ref();
                if info.is_some_and(|info| info.bodyless) {
                    self.error(
                        23,
                        expr.span,
                        format!(
                            "bodyless nominal type '{}' cannot be constructed with braces. Use {}()",
                            name(&target), if contextual { name(&target) } else { path.join("::") }
                        ),
                    );
                }
                let mut seen: Vec<&str> = Vec::new();
                // Written fields precede declaration-ordered defaults. The resolver
                // already expanded defaults for explicit constructors.
                let mut defaults = Vec::new();
                if let Some(info) = info.filter(|_| contextual && !update) {
                    for field in &info.fields {
                        if let Some(helper) = &field.default_helper {
                            if !fields.iter().any(|init| init.name == field.name) {
                                defaults.push(memobits_resolve::default_initializer(
                                    &self.module,
                                    &field.module,
                                    &field.name,
                                    helper,
                                    expr.span,
                                ));
                            }
                        }
                    }
                }
                let generated =
                    (!defaults.is_empty()).then(|| facts::ContextualDefaults(defaults.into()));
                if let (Some(facts), Some(id), Some(defaults)) =
                    (self.facts.as_mut(), id, &generated)
                {
                    facts.contextual_defaults.insert(id, defaults.clone());
                }
                for init in fields
                    .iter()
                    .chain(generated.iter().flat_map(|defaults| defaults.0.iter()))
                {
                    if info.is_none()
                        && matches!(&init.value.kind, ExprKind::Call { callee, .. }
                        if matches!(&callee.kind, ExprKind::Path(path)
                            if path.last().is_some_and(|name| name.starts_with(memobits_resolve::FIELD_DEFAULT_PREFIX))))
                    {
                        // The literal already failed resolution. A generated
                        // default has no concrete type arguments to check.
                        continue;
                    }
                    if init.name == memobits_syntax::RECORD_BASE {
                        self.allow_array_value(&init.value);
                        let actual = self.expr(&init.value, Some(&target));
                        self.reject_extraction(&init.value, &actual);
                        self.ensure(&actual, &target, init.value.span);
                        continue;
                    }
                    let declared = info
                        .and_then(|info| info.fields.iter().find(|field| field.name == init.name));
                    if let Some(info) = info {
                        if declared.is_none() {
                            self.error(
                                23,
                                init.span,
                                format!("struct '{}' has no field '{}'", info.name, init.name),
                            );
                        }
                    }
                    if seen.contains(&init.name.as_str()) {
                        self.error(
                            23,
                            init.span,
                            format!("field '{}' is initialised more than once", init.name),
                        );
                    }
                    seen.push(&init.name);
                    let expected_field = declared.map(|field| field.ty.clone());
                    let owner = match &target {
                        Ty::Struct(id, _) => Some(*id),
                        _ => None,
                    };
                    let actual = self.aggregate_slot(&init.value, expected_field.as_ref(), owner);
                    if let Some(want) = &expected_field {
                        self.ensure(&actual, want, init.value.span);
                    }
                }
                if let Some(info) = info {
                    let missing: Vec<&str> = info
                        .fields
                        .iter()
                        .filter(|field| !seen.contains(&field.name.as_str()))
                        .map(|field| field.name.as_str())
                        .collect();
                    if !update && !missing.is_empty() {
                        self.error(
                            23,
                            expr.span,
                            format!(
                                "missing field(s) in '{}' literal: {}",
                                info.name,
                                missing.join(", ")
                            ),
                        );
                    }
                    // Constant fields were initialized in the defining module.
                    // Visibility still applies to every field access at the use site.
                    if !from_constant {
                        self.check_field_visibility(info, "construct", expr.span);
                    }
                }
                target
            }
            ExprKind::Block(block) => {
                if !matches!(expected, Some(Ty::List(_)))
                    && matches!(
                        block.statements.first().map(|stmt| &stmt.kind),
                        Some(StatementKind::Binding { name, .. }) if name == memobits_syntax::LIST_BUILDER
                    )
                {
                    self.error(
                        2,
                        expr.span,
                        "this collection construction requires an expected List<T> type",
                    );
                    return Ty::Error;
                }
                let ty = self.block(block, expected).0;
                if matches!(ty, Ty::Reference { .. })
                    || (self.table.is_borrow_option(&ty) && !self.is_borrow_string_option(&ty))
                {
                    self.error(
                        17,
                        expr.span,
                        "reference-valued block results are not supported",
                    );
                }
                ty
            }
            ExprKind::Match { scrutinee, arms } => {
                self.match_expr(expr, id, scrutinee, arms, expected)
            }
            ExprKind::Function(function) => self.anonymous_function(expr, function, expected),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let cond = read_type(self.expr(condition, Some(&BOOL)));
                self.ensure(&cond, &BOOL, condition.span);
                let (then_ty, _) = self.block(
                    then_branch,
                    if else_branch.is_some() {
                        expected
                    } else {
                        Some(&UNIT)
                    },
                );
                if matches!(then_ty, Ty::Reference { .. })
                    || (self.table.is_borrow_option(&then_ty)
                        && !self.is_borrow_string_option(&then_ty))
                {
                    self.error(
                        17,
                        then_branch.span,
                        "reference-valued branch results are not supported",
                    );
                }
                if let Some(other) = else_branch {
                    let else_ty = self.expr(
                        other,
                        expected.or(Some(&then_ty).filter(|ty| **ty != Ty::Never)),
                    );
                    if matches!(else_ty, Ty::Reference { .. })
                        || (self.table.is_borrow_option(&else_ty)
                            && !self.is_borrow_string_option(&else_ty))
                    {
                        self.error(
                            17,
                            other.span,
                            "reference-valued branch results are not supported",
                        );
                    }
                    if cond == Ty::Never {
                        return Ty::Never;
                    }
                    if !compatible(&then_ty, &else_ty) && !compatible(&else_ty, &then_ty) {
                        self.error(
                            13,
                            other.span,
                            format!(
                                "if branches have incompatible types: {} and {}",
                                name(&then_ty),
                                name(&else_ty)
                            ),
                        );
                        Ty::Error
                    } else if then_ty == Ty::Never {
                        else_ty
                    } else {
                        then_ty
                    }
                } else {
                    self.ensure(&then_ty, &UNIT, then_branch.span);
                    if cond == Ty::Never {
                        Ty::Never
                    } else {
                        UNIT
                    }
                }
            }
        }
    }
}

/// Check primitive and fixed-array types in a standalone parsed module.
/// TE020 and TE021 belong to `check_control_flow`; ownership is not checked here.
/// A function with a non-Unit result must have a tail value or provable returns.
pub fn check_types(module: &Module) -> Vec<Diagnostic> {
    match memobits_resolve::expand_field_defaults(module) {
        Ok(expanded) => check_standalone(&expanded, CheckMode::Types).0,
        Err(diagnostics) => diagnostics,
    }
}

/// Check a standalone module and retain canonical local and expression facts.
/// This returns no facts if type or control-flow diagnostics exist.
/// Unsupported array element storage, including references, reports TE017.
pub fn check_typed_module(module: &Module) -> Result<TypedModule, Vec<Diagnostic>> {
    let expanded = memobits_resolve::expand_field_defaults(module)?;
    let module = expanded.as_ref();
    let (mut diagnostics, functions, types) = check_standalone(module, CheckMode::Execution);
    diagnostics.extend(crate::check_control_flow(module));
    if diagnostics.is_empty() {
        Ok(TypedModule { functions, types })
    } else {
        Err(diagnostics)
    }
}

// One dense declaration arena per checked revision. The AST owns the
// bodies. Only methods needed later for specialization need retained syntax.
struct ExtensionDecl<'a> {
    // The declaration module resolves signatures once per check. Visibility
    // and receiver substitutions still belong to each caller.
    signatures: std::cell::OnceCell<Rc<MethodTable>>,
    module: &'a str,
    item: &'a memobits_syntax::Item,
    retained: Rc<[memobits_syntax::InterfaceMethod]>,
}

struct ExtensionIndex<'a> {
    ordered: Vec<ExtensionDecl<'a>>,
    by_module: HashMap<&'a str, Vec<usize>>,
    core: Vec<usize>,
}

impl<'a> ExtensionIndex<'a> {
    fn scoped<'b>(
        &'b self,
        caller: &str,
        resolution: &Resolution,
    ) -> impl Iterator<Item = &'b ExtensionDecl<'a>> {
        let imports = resolution.module_imports.get(caller);
        let mut selected = Vec::new();
        // A wide caller can scan the ordered arena more cheaply than
        // probing every import. Sparse callers visit only possible owners.
        let dense = self.ordered.len() - self.core.len() <= 1 + imports.map_or(0, BTreeSet::len);
        if !dense {
            selected.extend_from_slice(&self.core);
            for owner in
                std::iter::once(caller).chain(imports.into_iter().flatten().map(String::as_str))
            {
                if let Some(ids) = self.by_module.get(owner) {
                    selected.extend_from_slice(ids);
                }
            }
            // Restore interface-first declaration order even for self imports.
            selected.sort_unstable();
            selected.dedup();
        }
        let count = if dense {
            self.ordered.len()
        } else {
            selected.len()
        };
        (0..count).map(move |i| &self.ordered[if dense { i } else { selected[i] }])
    }
}

fn extension_declarations(resolution: &Resolution) -> ExtensionIndex<'_> {
    let mut interfaces = Vec::new();
    let mut inherent = Vec::new();
    for (module, source) in &resolution.modules {
        for item in &source.syntax.items {
            let (output, methods, generic) = match &item.kind {
                ItemKind::Extension { methods, .. } => (&mut interfaces, methods, false),
                ItemKind::InherentExtension {
                    methods,
                    generic_parameters,
                    ..
                } => (&mut inherent, methods, !generic_parameters.is_empty()),
                _ => continue,
            };
            let retained = methods
                .iter()
                .filter(|m| generic || !m.generic_parameters.is_empty())
                .cloned()
                .collect();
            output.push(ExtensionDecl {
                signatures: Default::default(),
                module,
                item,
                retained,
            });
        }
    }
    // Preserve the resolver's interface-first order and method IDs.
    interfaces.extend(inherent);
    let mut by_module = HashMap::<&str, Vec<usize>>::new();
    let mut core = Vec::new();
    for (id, declaration) in interfaces.iter().enumerate() {
        // Core inherent extensions are available without a direct import.
        // Keep the original scope check below for Core interfaces too.
        if memobits_core::library::lookup(declaration.module).is_some() {
            core.push(id);
        } else {
            by_module.entry(declaration.module).or_default().push(id);
        }
    }
    ExtensionIndex {
        ordered: interfaces,
        by_module,
        core,
    }
}

fn extension_candidates_for(
    caller: &str,
    project: &Project,
    resolution: &Resolution,
    table: &Rc<TypeTable>,
    extension_ids: &HashMap<(ExtensionIdentity, String), FunctionId>,
    declarations: &ExtensionIndex<'_>,
) -> Vec<ExtensionCandidate> {
    let mut candidates = Vec::new();
    let direct_imports = resolution.module_imports.get(caller);
    for declaration in declarations.scoped(caller, resolution) {
        let declaration_module = declaration.module;
        let declaration_span = declaration.item.span;
        let (
            public,
            declaration_target,
            declaration_interface,
            declaration_associated_types,
            declaration_methods,
            generic_parameters,
        ) = match &declaration.item.kind {
            ItemKind::Extension {
                public,
                target,
                interface,
                associated_types,
                methods,
            } => (
                *public,
                target,
                Some(interface),
                associated_types.as_slice(),
                methods,
                &[][..],
            ),
            ItemKind::InherentExtension {
                public,
                target,
                generic_parameters,
                methods,
            } => (
                *public,
                target,
                None,
                &[][..],
                methods,
                generic_parameters.as_slice(),
            ),
            _ => unreachable!("indexed extension"),
        };
        let local = declaration_module == caller;
        let direct = if declaration_interface.is_none() {
            resolution.inherent_scope(caller, declaration_module)
        } else {
            direct_imports.is_some_and(|imports| imports.contains(declaration_module))
        };
        if !local && !direct {
            continue;
        }
        let identity = ExtensionIdentity {
            package: resolution
                .module_packages
                .get(declaration_module)
                .unwrap_or(&resolution.package)
                .clone(),
            module: declaration_module.to_owned(),
            span: declaration_span,
        };
        let generic_target = (!generic_parameters.is_empty()).then(|| declaration_target.clone());
        let Some(source) = resolution.modules.get(declaration_module) else {
            continue;
        };
        let imports = table.shared_imports(declaration_module);
        let mut checker = Checker {
            alloc: project.manifest.alloc(),
            module: declaration_module.to_owned(),
            table: Rc::clone(table),
            imports: Rc::clone(&imports),
            ..checker()
        };
        let target = if generic_target.is_some() {
            Ty::Error
        } else {
            checker.type_path(declaration_target)
        };
        let interface = declaration_interface.map(|ty| checker.selected_interface_key(ty));
        let public_methods = if interface.is_some() {
            declaration_methods
                .iter()
                .map(|method| method.name.clone())
                .collect()
        } else {
            declaration_methods
                .iter()
                .filter(|method| method.public)
                .map(|method| method.name.clone())
                .collect()
        };
        let methods = Rc::clone(declaration.signatures.get_or_init(|| {
            Rc::new(
                declaration_methods
                    .iter()
                    .map(|method| {
                        if generic_target.is_some() || !method.generic_parameters.is_empty() {
                            return (
                                method.name.clone(),
                                (
                                    method.receiver,
                                    Vec::new(),
                                    Ty::Error,
                                    method.span,
                                    extension_ids
                                        .get(&(identity.clone(), method.name.clone()))
                                        .copied()
                                        .unwrap_or(FunctionId(0)),
                                ),
                            );
                        }
                        let parameters = method
                            .parameters
                            .iter()
                            .map(|parameter| FunctionParameter {
                                access: ir_access(parameter.access),
                                reassignable: false,
                                ty: checker.type_path(&parameter.ty),
                            })
                            .collect();
                        let result = method
                            .result
                            .as_ref()
                            .map(|ty| checker.type_path(ty))
                            .unwrap_or(UNIT);
                        (
                            method.name.clone(),
                            (
                                method.receiver,
                                parameters,
                                result,
                                method.span,
                                extension_ids
                                    .get(&(identity.clone(), method.name.clone()))
                                    .copied()
                                    .unwrap_or(FunctionId(0)),
                            ),
                        )
                    })
                    .collect(),
            )
        }));
        let associated_types = declaration_associated_types
            .iter()
            .filter_map(|binding| {
                binding
                    .ty
                    .as_ref()
                    .map(|ty| (binding.name.clone(), checker.type_path(ty)))
            })
            .collect();
        // The generated evidence and its lifted function share the method
        // span. An empty extension through a re-export cannot supply evidence.
        let constructor = if interface.as_deref() == Some("core::ops::Construct") {
            let Some(name) = source
                .syntax
                .items
                .iter()
                .find_map(|item| match &item.kind {
                    ItemKind::Function {
                        name,
                        public: exported,
                        ..
                    } if item.span == declaration_span
                        && name.ends_with("::construct")
                        && (!public || *exported) =>
                    {
                        Some(name)
                    }
                    _ => None,
                })
            else {
                continue;
            };
            Some(format!("{declaration_module}::{name}"))
        } else {
            None
        };
        candidates.push(ExtensionCandidate {
            constructor,
            identity,
            module: declaration_module.to_owned(),
            span: declaration_span,
            visible: local || public,
            local,
            target,
            interface,
            associated_types,
            methods,
            public_methods,
            generic_target,
            generic_parameters: generic_parameters.to_vec(),
            generic_methods: Rc::clone(&declaration.retained),
            declaration_imports: imports,
            substitution: HashMap::new(),
            const_substitution: HashMap::new(),
            evidence: Vec::new(),
        });
    }
    candidates
}

fn imports_for_module(
    module_name: &str,
    module: &Module,
    project: &Project,
    resolution: &Resolution,
) -> HashMap<String, String> {
    let mut imports = HashMap::new();
    for item in &module.items {
        if let ItemKind::Use { path, alias, .. } = &item.kind {
            if path.len() == 1
                && project
                    .modules
                    .iter()
                    .any(|candidate| candidate.name == path[0])
            {
                continue;
            }
            if let Some(local) = alias.as_ref().or(path.last()) {
                imports.insert(local.clone(), path.join("::"));
            }
        }
    }
    for (alias, path) in resolution
        .module_preludes
        .get(module_name)
        .unwrap_or(&project.manifest.prelude)
    {
        imports.entry(alias.clone()).or_insert_with(|| path.clone());
    }
    imports
}

/// Run one check; the function-value wrappers it interns (see `owned_fn`) live
/// in its type table and are forgotten when it ends.
fn with_wrappers<R>(run: impl FnOnce() -> R) -> R {
    let result = run();
    owned_fn::finish();
    result
}

fn check_standalone(
    module: &Module,
    mode: CheckMode,
) -> (Vec<Diagnostic>, Vec<FunctionFacts>, Vec<TypeFact>) {
    with_wrappers(|| check_standalone_once(module, mode))
}

fn check_standalone_once(
    module: &Module,
    mode: CheckMode,
) -> (Vec<Diagnostic>, Vec<FunctionFacts>, Vec<TypeFact>) {
    let capture = mode != CheckMode::Types;
    let (table, table_diagnostics) = TypeTable::build(&[("", module)], HashMap::new());
    let table = Rc::new(table);
    owned_fn::set_table(Rc::clone(&table));
    let mut c = Checker {
        alloc: true,
        diagnostics: table_diagnostics,
        lowering: capture,
        allowed_arrays: HashSet::new(),
        concat_destination: None,
        share_field_assignment: false,
        parameter_origins: HashSet::new(),
        temporary_reference_argument: None,
        share_projection_argument: None,
        failed_fields: HashSet::new(),
        index_base: 0,
        module: String::new(),
        table,
        generic_types: HashMap::new(),
        generic_consts: HashMap::new(),
        generic_evidence: Vec::new(),
        generic_functions: GenericFunctions::default(),
        specialization_registry: None,
        generic_path_targets: HashMap::new(),
        functions: Rc::default(),
        function_ids: Rc::default(),
        facts: None,
        qualified_overrides: Rc::default(),
        qualified_functions: Rc::default(),
        qualified_function_ids: Rc::default(),
        // A standalone file has no resolver; `use alloc::Box;` still enables `Box(..)`.
        imports: Rc::new(
            module
                .items
                .iter()
                .filter(|item| {
                    matches!(&item.kind, ItemKind::Use { path, alias: None, .. }
                    if path.as_slice() == ["alloc", "Box"])
                })
                .map(|_| ("Box".to_owned(), "alloc::Box".to_owned()))
                .collect(),
        ),
        extension_candidates: Rc::default(),
        scopes: Vec::new(),
        outer_scopes: Vec::new(),
        outer_boundary: 0,
        captured: RefCell::new(Vec::new()),
        capture_writes: HashSet::new(),
        capture_cache: HashMap::new(),
        next_capture_origin: 0,
        assignment_slots: None,
        closure_depth: 0,
        infer_depth: 0,
        closure_context: None,
        closure_exprs: HashMap::new(),
        closure_uses: HashSet::new(),
        direct_callees: HashSet::new(),
        value_call: false,
        result: UNIT,
        result_has_default: false,
        match_probe_depth: 0,
    };
    let mut next_function = 0u32;
    for item in &module.items {
        match &item.kind {
            ItemKind::Function {
                external,
                name,
                generic_parameters,
                parameters,
                result,
                return_source,
                body,
                ..
            } => {
                if !generic_parameters.is_empty() {
                    if return_source.is_some() {
                        c.error(
                            17,
                            item.span,
                            "generic functions cannot return borrowed String views",
                        );
                    }
                    // Specialization needs the resolved-module checker.
                    c.error(
                        15,
                        item.span,
                        "generic functions require module resolution; check them in a project",
                    );
                    continue;
                }
                if let Some(source) = return_source {
                    c.validate_borrowed_result_source(
                        parameters,
                        result.as_ref(),
                        source,
                        item.span,
                    );
                } else if let Some(result) = result.as_ref() {
                    let result_ty = c.type_path(result);
                    let borrowed_view_count = c.table.borrowed_string_option_count(&result_ty);
                    if c.table.is_borrow_option(&result_ty) || borrowed_view_count > 0 {
                        if c.is_borrow_string_option(&result_ty) {
                            c.error(
                                17,
                                item.span,
                                "borrowed String results require an explicit `from parameter` source",
                            );
                        } else if c.table.is_borrow_option(&result_ty) {
                            let span = result
                                .arguments
                                .iter()
                                .find_map(|argument| match argument {
                                    memobits_syntax::TypeArgument::Reference { span, .. } => {
                                        Some(*span)
                                    }
                                    _ => None,
                                })
                                .unwrap_or(result.span);
                            c.error(
                                17,
                                span,
                                "borrowed type results require embedded-loan tracking",
                            );
                        } else {
                            c.error(
                                17,
                                item.span,
                                "borrowed String aggregate results require an explicit `from parameter` source",
                            );
                        }
                    }
                }
                if *external {
                    c.error(
                        15,
                        item.span,
                        "external functions require project host-profile validation",
                    );
                }
                for parameter in parameters {
                    let parameter_ty = c.type_path(&parameter.ty);
                    if c.table.is_borrow_option(&parameter_ty)
                        && !c.is_borrow_string_option(&parameter_ty)
                    {
                        c.error(
                            17,
                            parameter.ty.span,
                            "reference type arguments require embedded-loan tracking",
                        );
                    }
                }
                Rc::make_mut(&mut c.function_ids).insert(name.clone(), FunctionId(next_function));
                next_function += 1;
                let params = parameters
                    .iter()
                    .map(|p| {
                        let ty = c.type_path(&p.ty);
                        FunctionParameter {
                            access: ir_access(p.access),
                            reassignable: p.access == Access::Share
                                && matches!(ty, Ty::Function(..))
                                && parameter_cell_is_reassigned(body, &p.name),
                            ty,
                        }
                    })
                    .collect();
                let result = result.as_ref().map(|t| c.type_path(t)).unwrap_or(UNIT);
                if Rc::make_mut(&mut c.functions)
                    .insert(
                        name.clone(),
                        Ty::Function(
                            params,
                            Box::new(result),
                            false,
                            return_source.as_ref().and_then(|source| {
                                parameters
                                    .iter()
                                    .position(|parameter| &parameter.name == source)
                            }),
                        ),
                    )
                    .is_some()
                {
                    c.error(14, item.span, format!("duplicate function '{name}'"));
                }
            }
            // Standalone mode has no module loader; the virtual `alloc` module
            // is the only import it can satisfy.
            ItemKind::Use { path, .. }
                if path.first().is_some_and(|head| head == "alloc")
                    && c.alloc
                    && matches!(path.as_slice(), [_] | [_, _]) => {}
            ItemKind::Use { .. } => c.error(15, item.span, "imports require module resolution"),
            ItemKind::Type { .. }
            | ItemKind::Const { .. }
            | ItemKind::Interface { .. }
            | ItemKind::Extension { .. }
            | ItemKind::InherentExtension { .. } => {}
        }
    }
    let registry = Rc::new(RefCell::new(SpecializationRegistry {
        next_id: next_function,
        ..SpecializationRegistry::default()
    }));
    c.specialization_registry = Some(Rc::clone(&registry));
    let mut functions = Vec::new();
    for item in &module.items {
        if let ItemKind::Function {
            name,
            parameters,
            return_source,
            default_result,
            body,
            ..
        } = &item.kind
        {
            // Generic functions are reported above and have no signature here.
            let Some(Ty::Function(params, result, _, _)) = c.functions.get(name).cloned() else {
                continue;
            };
            for parameter in parameters {
                if let Some(default) = &parameter.default {
                    let param_ty = c.type_path(&parameter.ty);
                    let saved_facts = c.facts.take();
                    let actual = c.expr(default, Some(&param_ty));
                    c.ensure(&actual, &param_ty, default.span);
                    c.facts = saved_facts;
                }
            }
            if capture {
                let mut signature = match ir_scalar_function(&Ty::Function(
                    params.clone(),
                    result.clone(),
                    false,
                    return_source.as_ref().and_then(|source| {
                        parameters
                            .iter()
                            .position(|parameter| &parameter.name == source)
                    }),
                )) {
                    Some(IrType::Function(signature)) => signature,
                    _ => Signature {
                        parameters: Vec::new(),
                        result: Box::new(IrType::Primitive(Primitive::Unit)),
                        borrowed_result_source: None,
                    },
                };
                signature.borrowed_result_source = return_source.as_ref().and_then(|source| {
                    parameters
                        .iter()
                        .position(|parameter| &parameter.name == source)
                });
                c.facts = Some(FunctionFacts {
                    id: c.function_ids[name],
                    span: item.span,
                    source_module: String::new(),
                    source_name: name.clone(),
                    specialization_key: None,
                    signature,
                    locals: Vec::new(),
                    expressions: Vec::new(),
                    path_uses: Vec::new(),
                    variant_uses: Vec::new(),
                    explicit_drops: Vec::new(),
                    explicit_asserts: Vec::new(),
                    char_from_u32: Vec::new(),
                    list_with_capacity: Vec::new(),
                    enum_equalities: Vec::new(),
                    explicit_replaces: Vec::new(),
                    explicit_swaps: Vec::new(),
                    self_field_extractions: Vec::new(),
                    temporary_field_extractions: Vec::new(),
                    temporary_field_unboxes: Vec::new(),
                    temporary_index_extractions: Vec::new(),
                    selected_calls: Vec::new(),
                    selected_operators: Vec::new(),
                    negated_operators: Vec::new(),
                    selected_assignments: Vec::new(),
                    matches: Vec::new(),
                    tuple_projections: Vec::new(),
                    optional_chains: Vec::new(),
                    bodyless_constructors: Vec::new(),
                    contextual_defaults: HashMap::new(),
                    diverging_boxes: Vec::new(),
                    box_constructors: Vec::new(),
                    box_coercions: Vec::new(),
                    match_unboxes: Vec::new(),
                    explicit_unboxes: Vec::new(),
                    box_exprs: Vec::new(),
                    tuple_initializers: Vec::new(),
                    next_expr: 0,
                    anonymous: None,
                    anonymous_functions: Vec::new(),
                    share_function_arguments: Vec::new(),
                });
            }
            check_function_body(
                &mut c,
                parameters,
                body,
                params,
                *result,
                default_result.as_ref(),
            );
            if let Some(facts) = c.facts.take() {
                functions.push(facts);
            }
        }
    }
    functions.append(&mut registry.borrow_mut().anonymous);
    let types = if capture {
        type_facts(&c.table)
    } else {
        Vec::new()
    };
    (c.diagnostics, functions, types)
}
fn check_function_body(
    c: &mut Checker,
    parameters: &[Parameter],
    body: &Block,
    params: Vec<FunctionParameter>,
    result: Ty,
    default_result: Option<&Expr>,
) {
    let previous_parameter_origins = std::mem::take(&mut c.parameter_origins);
    c.result = result;
    let previous_default = std::mem::replace(&mut c.result_has_default, false);
    c.scopes.push(HashMap::new());
    for (p, parameter) in parameters.iter().zip(params) {
        bind_parameter(c, p, parameter.ty);
    }
    if let Some(default) = default_result {
        c.allow_array_value(default);
        let actual = c.expr(default, Some(&c.result.clone()));
        c.reject_extraction(default, &actual);
        c.ensure(&actual, &c.result.clone(), default.span);
    }
    c.result_has_default = default_result.is_some();
    if let Some(tail) = &body.tail {
        c.allow_array_value(tail);
    }
    let (tail, returns) =
        c.block_with_options(body, Some(&c.result.clone()), default_result.is_some());
    if !returns && !(default_result.is_some() && tail == UNIT) {
        c.ensure(
            &tail,
            &c.result.clone(),
            body.tail.as_deref().map_or(body.span, |e| e.span),
        );
    }
    c.scopes.pop();
    c.parameter_origins = previous_parameter_origins;
    c.result_has_default = previous_default;
}

/// Check primitive and fixed-array types in the modules loaded by `resolve`.
///
/// Call this only after resolution succeeds. An invalid resolution returns no
/// type diagnostics, leaving its parse/name/module diagnostics to the caller.
/// The pass checks functions and their calls, including imports and prelude
/// aliases; user-defined types, ownership, and other semantics remain outside
/// this primitive pass. Every diagnostic keeps a span from the original AST.
pub fn check_resolved_types(project: &Project, resolution: &Resolution) -> Vec<Diagnostic> {
    if !resolution.diagnostics.is_empty() {
        return Vec::new();
    }
    check_resolved_mode(project, resolution, CheckMode::Types)
        .err()
        .unwrap_or_default()
        .into_iter()
        .filter(|diagnostic| !matches!(diagnostic.code.to_string().as_str(), "TE020" | "TE021"))
        .collect()
}

/// Immutable name and visibility context for one resolved module. Specializations
/// use the declaration module's context, including its imports and extensions.
#[derive(Clone)]
struct ModuleEnvironment {
    generic_functions: GenericFunctions,
    functions: Rc<HashMap<String, Ty>>,
    function_ids: Rc<HashMap<String, FunctionId>>,
    qualified_overrides: Rc<BTreeMap<String, String>>,
    imports: Rc<HashMap<String, String>>,
    extension_candidates: Rc<Vec<ExtensionCandidate>>,
}

impl ModuleEnvironment {
    fn from_checker(checker: &Checker) -> Self {
        Self {
            generic_functions: checker.generic_functions.clone(),
            functions: Rc::clone(&checker.functions),
            function_ids: Rc::clone(&checker.function_ids),
            qualified_overrides: Rc::clone(&checker.qualified_overrides),
            imports: Rc::clone(&checker.imports),
            extension_candidates: Rc::clone(&checker.extension_candidates),
        }
    }

    fn install(&self, checker: &mut Checker) {
        checker.generic_functions = self.generic_functions.clone();
        checker.functions = Rc::clone(&self.functions);
        checker.function_ids = Rc::clone(&self.function_ids);
        checker.qualified_overrides = Rc::clone(&self.qualified_overrides);
        checker.imports = Rc::clone(&self.imports);
        checker.extension_candidates = Rc::clone(&self.extension_candidates);
    }
}

fn install_function_environment(
    checker: &mut Checker,
    module_name: &str,
    syntax: &Module,
    resolution: &Resolution,
    generic_templates: &HashMap<String, GenericFunctionTemplate>,
    signatures: &HashMap<String, Ty>,
    ids: &HashMap<String, FunctionId>,
) {
    checker.imports = checker.table.shared_imports(module_name);
    checker.qualified_overrides =
        Rc::new(resolution.modules[module_name].qualified_overrides.clone());
    for item in &syntax.items {
        match &item.kind {
            // Test declarations are compiled separately and bind no value name.
            ItemKind::Function { test: true, .. } => {}
            ItemKind::Function {
                name,
                generic_parameters,
                ..
            } => {
                let key = format!("{module_name}::{name}");
                if !generic_parameters.is_empty() {
                    if let Some(template) = generic_templates.get(&key) {
                        checker
                            .generic_functions
                            .insert(name.clone(), template.clone());
                    }
                }
                if let Some(signature) = signatures.get(&key) {
                    Rc::make_mut(&mut checker.functions).insert(name.clone(), signature.clone());
                    Rc::make_mut(&mut checker.function_ids).insert(name.clone(), ids[&key]);
                }
            }
            ItemKind::Use { .. }
            | ItemKind::Type { .. }
            | ItemKind::Const { .. }
            | ItemKind::Interface { .. }
            | ItemKind::Extension { .. }
            | ItemKind::InherentExtension { .. } => {}
        }
    }
    for (alias, path) in checker.imports.iter() {
        let key = path.strip_prefix("self::").unwrap_or(path);
        if let Some(template) = generic_templates.get(key) {
            checker
                .generic_functions
                .insert(alias.clone(), template.clone());
        }
        if let Some(signature) = signatures.get(key) {
            Rc::make_mut(&mut checker.functions).insert(alias.clone(), signature.clone());
            if let Some(id) = ids.get(key) {
                Rc::make_mut(&mut checker.function_ids).insert(alias.clone(), *id);
            }
        }
    }
}

fn resolved_use_target(resolution: &Resolution, path: &[String]) -> String {
    if path.len() >= 2 {
        let module = path[..path.len() - 1].join("::");
        let name = path.last().unwrap();
        if let Some((target_module, target_name)) = resolution.resolve_reexport(&module, name) {
            return format!("{target_module}::{target_name}");
        }
    }
    path.join("::")
}

pub(crate) fn check_resolved_mode(
    project: &Project,
    resolution: &Resolution,
    mode: CheckMode,
) -> Result<TypedModule, Vec<Diagnostic>> {
    with_wrappers(|| check_resolved_mode_once(project, resolution, mode, None, None))
}

pub(crate) fn check_resolved_for_diagnostics(
    project: &Project,
    resolution: &Resolution,
) -> (Result<TypedModule, Vec<Diagnostic>>, Vec<Diagnostic>) {
    memobits_diagnostics::compiler_phase!(Semantics);
    let mut diagnostics = Vec::new();
    let typed = with_wrappers(|| {
        check_resolved_mode_once(
            project,
            resolution,
            CheckMode::Execution,
            Some(&mut diagnostics),
            None,
        )
    });
    (typed, diagnostics)
}

type BodyLookup<'a> = dyn FnMut(&memobits_syntax::Item, FunctionId, &Signature) -> bool + 'a;

pub(crate) fn check_reusing(
    project: &Project,
    resolution: &Resolution,
    lookup: &mut BodyLookup<'_>,
) -> Result<TypedModule, Vec<Diagnostic>> {
    with_wrappers(|| {
        check_resolved_mode_once(
            project,
            resolution,
            CheckMode::Execution,
            None,
            Some(lookup),
        )
    })
}

fn check_resolved_mode_once(
    project: &Project,
    resolution: &Resolution,
    mode: CheckMode,
    body_diagnostics: Option<&mut Vec<Diagnostic>>,
    mut lookup: Option<&mut BodyLookup<'_>>,
) -> Result<TypedModule, Vec<Diagnostic>> {
    let lowering = mode != CheckMode::Types;
    if !resolution.diagnostics.is_empty() {
        return Err(resolution.diagnostics.clone());
    }
    let mut diagnostics = Vec::new();
    let mut module_imports: HashMap<String, HashMap<String, String>> = HashMap::new();
    for (module_name, source) in &resolution.modules {
        let imports = module_imports.entry(module_name.clone()).or_default();
        for item in &source.syntax.items {
            if let ItemKind::Use { path, alias, .. } = &item.kind {
                if path.len() == 1
                    && project
                        .modules
                        .iter()
                        .any(|candidate| candidate.name == path[0])
                {
                    continue;
                }
                if let Some(local) = alias.as_ref().or(path.last()) {
                    imports.insert(local.clone(), resolved_use_target(resolution, path));
                }
            }
        }
        for (alias, path) in resolution
            .module_preludes
            .get(module_name)
            .unwrap_or(&project.manifest.prelude)
        {
            imports.entry(alias.clone()).or_insert_with(|| path.clone());
        }
    }
    let modules: Vec<(&str, &Module)> = resolution
        .modules
        .iter()
        .map(|(name, source)| (name.as_str(), &source.syntax))
        .collect();
    let qualified_paths = resolution
        .modules
        .iter()
        .filter(|(_, source)| !source.qualified_overrides.is_empty())
        .map(|(name, source)| (name.clone(), source.qualified_overrides.clone()))
        .collect();
    let (table, table_diagnostics) =
        TypeTable::build_with_paths(&modules, module_imports, qualified_paths);
    let table = Rc::new(table);
    owned_fn::set_table(Rc::clone(&table));
    diagnostics.extend(table_diagnostics);
    let mut generic_templates = HashMap::new();
    for (module_name, source) in &resolution.modules {
        for item in &source.syntax.items {
            if let ItemKind::Function {
                name,
                generic_parameters,
                bounds,
                parameters,
                result,
                ..
            } = &item.kind
            {
                if !generic_parameters.is_empty() {
                    let imports =
                        imports_for_module(module_name, &source.syntax, project, resolution);
                    let bound_interfaces = bounds
                        .iter()
                        .map(|bound| qualified_interface(module_name, &imports, &bound.interface))
                        .collect();
                    generic_templates.insert(
                        format!("{module_name}::{name}"),
                        GenericFunctionTemplate {
                            module: module_name.clone(),
                            name: name.clone(),
                            span: item.span,
                            generic_parameters: generic_parameters.clone(),
                            bounds: bounds.clone(),
                            bound_interfaces,
                            parameters: parameters.clone(),
                            result: result.clone(),
                        },
                    );
                }
            }
        }
    }
    // Hash iteration must not set diagnostic order. Sort only failures.
    let mut failures = generic_templates
        .values()
        .filter_map(|template| {
            validate_template(template)
                .err()
                .map(|message| (template, message))
        })
        .collect::<Vec<_>>();
    failures.sort_unstable_by_key(|(t, _)| {
        (
            t.span.source.0,
            t.span.start,
            t.span.end,
            &t.module,
            &t.name,
        )
    });
    for (template, message) in failures {
        diagnostics.push(diagnostic(
            7,
            template.span,
            format!(
                "generic function '{}::{}' is invalid: {message}",
                template.module, template.name
            ),
        ));
    }
    let mut ids = HashMap::new();
    let mut next_id = 0;
    for (module_name, source) in &resolution.modules {
        for item in &source.syntax.items {
            if let ItemKind::Function {
                name,
                generic_parameters,
                ..
            } = &item.kind
            {
                if generic_parameters.is_empty() {
                    ids.insert(format!("{module_name}::{name}"), FunctionId(next_id));
                    next_id += 1;
                }
            }
        }
    }
    let mut extension_ids = HashMap::new();
    for (module_name, source) in &resolution.modules {
        for item in &source.syntax.items {
            let methods = match &item.kind {
                ItemKind::Extension { methods, .. } => Some(methods),
                ItemKind::InherentExtension {
                    methods,
                    generic_parameters,
                    ..
                } if generic_parameters.is_empty() => Some(methods),
                _ => None,
            };
            if let Some(methods) = methods {
                for method in methods {
                    if !method.generic_parameters.is_empty() {
                        // Specialized per call (see `generic_method_call`).
                        continue;
                    }
                    extension_ids.insert(
                        (
                            ExtensionIdentity {
                                package: resolution.package_for_module(module_name).to_owned(),
                                module: module_name.clone(),
                                span: item.span,
                            },
                            method.name.clone(),
                        ),
                        FunctionId(next_id),
                    );
                    next_id += 1;
                }
            }
        }
    }
    let specialization_registry = Rc::new(RefCell::new(SpecializationRegistry {
        next_id,
        ..SpecializationRegistry::default()
    }));
    let mut signatures = HashMap::new();
    for (module_name, source) in &resolution.modules {
        let mut c = Checker {
            alloc: project.manifest.alloc(),
            lowering,
            module: module_name.clone(),
            table: Rc::clone(&table),
            ..checker()
        };
        for item in &source.syntax.items {
            match &item.kind {
                ItemKind::Function {
                    name,
                    generic_parameters,
                    parameters,
                    result,
                    return_source,
                    body,
                    ..
                } => {
                    if generic_parameters.is_empty() {
                        for parameter in parameters {
                            let parameter_ty = c.type_path(&parameter.ty);
                            if c.table.is_borrow_option(&parameter_ty)
                                && !c.is_borrow_string_option(&parameter_ty)
                            {
                                c.error(
                                    17,
                                    parameter.ty.span,
                                    "reference type arguments require embedded-loan tracking",
                                );
                            }
                        }
                    }
                    if !generic_parameters.is_empty() {
                        if return_source.is_some() {
                            c.error(
                                17,
                                item.span,
                                "generic functions cannot return borrowed String views",
                            );
                        }
                        continue;
                    }
                    if let Some(source) = return_source {
                        c.validate_borrowed_result_source(
                            parameters,
                            result.as_ref(),
                            source,
                            item.span,
                        );
                    } else if let Some(result) = result.as_ref() {
                        let result_ty = c.type_path(result);
                        let borrowed_view_count = c.table.borrowed_string_option_count(&result_ty);
                        if c.table.is_borrow_option(&result_ty) || borrowed_view_count > 0 {
                            if c.is_borrow_string_option(&result_ty) {
                                c.error(
                                    17,
                                    item.span,
                                    "borrowed String results require an explicit `from parameter` source",
                                );
                            } else if c.table.is_borrow_option(&result_ty) {
                                let span = result
                                    .arguments
                                    .iter()
                                    .find_map(|argument| match argument {
                                        memobits_syntax::TypeArgument::Reference {
                                            span, ..
                                        } => Some(*span),
                                        _ => None,
                                    })
                                    .unwrap_or(result.span);
                                c.error(
                                    17,
                                    span,
                                    "borrowed type results require embedded-loan tracking",
                                );
                            } else {
                                c.error(
                                    17,
                                    item.span,
                                    "borrowed String aggregate results require an explicit `from parameter` source",
                                );
                            }
                        }
                    }
                    if !generic_parameters.is_empty() {
                        continue;
                    }
                    let params = parameters
                        .iter()
                        .map(|p| {
                            let ty = c.type_path(&p.ty);
                            FunctionParameter {
                                access: ir_access(p.access),
                                reassignable: p.access == Access::Share
                                    && matches!(ty, Ty::Function(..))
                                    && parameter_cell_is_reassigned(body, &p.name),
                                ty,
                            }
                        })
                        .collect();
                    let result = result.as_ref().map(|t| c.type_path(t)).unwrap_or(UNIT);
                    signatures.insert(
                        format!("{module_name}::{name}"),
                        Ty::Function(
                            params,
                            Box::new(result),
                            false,
                            return_source.as_ref().and_then(|source| {
                                parameters
                                    .iter()
                                    .position(|parameter| &parameter.name == source)
                            }),
                        ),
                    );
                }
                ItemKind::Type { .. }
                | ItemKind::Const { .. }
                | ItemKind::Use { .. }
                | ItemKind::Interface { .. }
                | ItemKind::Extension { .. }
                | ItemKind::InherentExtension { .. } => {}
            }
        }
        diagnostics.extend(c.diagnostics);
        diagnostics.extend(crate::check_control_flow(&source.syntax));
    }
    for (module_name, source) in &resolution.modules {
        for item in &source.syntax.items {
            if let ItemKind::Use {
                public: true,
                path,
                alias,
                ..
            } = &item.kind
            {
                if path.len() >= 2 {
                    if let Some(exported) =
                        alias.as_deref().or_else(|| path.last().map(String::as_str))
                    {
                        if let Some((target_module, target_name)) =
                            resolution.resolve_reexport(module_name, exported)
                        {
                            let reexport_key = format!("{module_name}::{exported}");
                            let target_key = format!("{target_module}::{target_name}");
                            if let Some(sig) = signatures.get(&target_key).cloned() {
                                signatures.entry(reexport_key.clone()).or_insert(sig);
                            }
                            if let Some(id) = ids.get(&target_key).copied() {
                                ids.entry(reexport_key.clone()).or_insert(id);
                            }
                            if let Some(template) = generic_templates.get(&target_key).cloned() {
                                generic_templates.entry(reexport_key).or_insert(template);
                            }
                        }
                    }
                }
            }
        }
    }
    let generic_templates = Rc::new(generic_templates);
    let signatures = Rc::new(signatures);
    let ids = Rc::new(ids);
    let declarations = extension_declarations(resolution);
    let mut all_facts = Vec::with_capacity(next_id as usize);
    for (module_name, source) in &resolution.modules {
        let mut c = Checker {
            alloc: project.manifest.alloc(),
            lowering,
            module: module_name.clone(),
            table: Rc::clone(&table),
            generic_functions: GenericFunctions {
                qualified: Rc::clone(&generic_templates),
                ..GenericFunctions::default()
            },
            specialization_registry: Some(Rc::clone(&specialization_registry)),
            extension_candidates: Rc::new(extension_candidates_for(
                module_name,
                project,
                resolution,
                &table,
                &extension_ids,
                &declarations,
            )),
            qualified_functions: Rc::clone(&signatures),
            qualified_function_ids: Rc::clone(&ids),
            ..checker()
        };
        install_function_environment(
            &mut c,
            module_name,
            &source.syntax,
            resolution,
            &generic_templates,
            &signatures,
            &ids,
        );
        // Declared types are checked against the `where` bounds of the concrete
        // generic types they instantiate, including inside generic items.
        for item in &source.syntax.items {
            match &item.kind {
                ItemKind::Function {
                    generic_parameters,
                    parameters,
                    result,
                    ..
                } => {
                    let generic_params: HashSet<&str> = generic_parameters
                        .iter()
                        .map(|parameter| parameter.name.as_str())
                        .collect();
                    for ty in parameters
                        .iter()
                        .map(|parameter| &parameter.ty)
                        .chain(result)
                    {
                        c.validate_declared_type_in_scope(ty, &generic_params);
                    }
                }
                ItemKind::Type {
                    generic_parameters,
                    definition,
                    ..
                } => {
                    let generic_params: HashSet<&str> = generic_parameters
                        .iter()
                        .map(|parameter| parameter.name.as_str())
                        .collect();
                    match definition {
                        memobits_syntax::TypeDefinition::Struct(fields) => {
                            for field in fields {
                                c.validate_declared_type_in_scope(&field.ty, &generic_params);
                            }
                        }
                        memobits_syntax::TypeDefinition::Enum(variants) => {
                            for variant in variants {
                                for ty in &variant.payload {
                                    c.validate_declared_type_in_scope(ty, &generic_params);
                                }
                            }
                        }
                        memobits_syntax::TypeDefinition::Alias(target) => {
                            c.validate_declared_type_in_scope(target, &generic_params);
                        }
                        memobits_syntax::TypeDefinition::Bodyless => {}
                    }
                }
                ItemKind::InherentExtension {
                    target,
                    generic_parameters,
                    methods,
                    ..
                } => {
                    let ext_params: HashSet<&str> = generic_parameters
                        .iter()
                        .map(|parameter| parameter.name.as_str())
                        .collect();
                    c.validate_declared_type_in_scope(target, &ext_params);
                    for method in methods {
                        let mut method_params = ext_params.clone();
                        method_params.extend(
                            method
                                .generic_parameters
                                .iter()
                                .map(|parameter| parameter.name.as_str()),
                        );
                        for ty in method
                            .parameters
                            .iter()
                            .map(|parameter| &parameter.ty)
                            .chain(&method.result)
                        {
                            c.validate_declared_type_in_scope(ty, &method_params);
                        }
                    }
                }
                ItemKind::Extension {
                    target,
                    interface,
                    associated_types,
                    methods,
                    ..
                } => {
                    c.validate_declared_type(target);
                    for arg in &interface.arguments {
                        if let memobits_syntax::TypeArgument::Type(ty) = arg {
                            c.type_path(ty);
                        }
                    }
                    let self_only = HashSet::from(["Self"]);
                    for binding in associated_types {
                        if let Some(ty) = &binding.ty {
                            c.validate_declared_type_in_scope(ty, &self_only);
                        }
                    }
                    for method in methods {
                        let mut method_params = HashSet::from(["Self"]);
                        method_params.extend(
                            method
                                .generic_parameters
                                .iter()
                                .map(|parameter| parameter.name.as_str()),
                        );
                        for ty in method
                            .parameters
                            .iter()
                            .map(|parameter| &parameter.ty)
                            .chain(&method.result)
                        {
                            c.validate_declared_type_in_scope(ty, &method_params);
                        }
                    }
                }
                ItemKind::Interface {
                    methods,
                    generic_parameters,
                    ..
                } => {
                    for method in methods {
                        let mut method_params = HashSet::from(["Self"]);
                        method_params.extend(generic_parameters.iter().map(|p| p.name.as_str()));
                        method_params.extend(
                            method
                                .generic_parameters
                                .iter()
                                .map(|parameter| parameter.name.as_str()),
                        );
                        for ty in method
                            .parameters
                            .iter()
                            .map(|parameter| &parameter.ty)
                            .chain(&method.result)
                        {
                            c.validate_declared_type_in_scope(ty, &method_params);
                        }
                    }
                }
                _ => {}
            }
        }
        for item in &source.syntax.items {
            if let ItemKind::Function {
                name,
                external,
                parameters,
                return_source,
                default_result,
                body,
                ..
            } = &item.kind
            {
                let key = format!("{module_name}::{name}");
                for parameter in parameters {
                    if let Some(default) = &parameter.default {
                        let param_ty = c.type_path(&parameter.ty);
                        let saved_facts = c.facts.take();
                        let actual = c.expr(default, Some(&param_ty));
                        c.ensure(&actual, &param_ty, default.span);
                        c.facts = saved_facts;
                    }
                }
                if let (Some(Ty::Function(params, result, _, _)), Some(id)) =
                    (signatures.get(&key), ids.get(&key))
                {
                    let ir_signature = if lowering {
                        ir_scalar_function(&Ty::Function(
                            params.clone(),
                            result.clone(),
                            false,
                            return_source.as_ref().and_then(|source| {
                                parameters
                                    .iter()
                                    .position(|parameter| &parameter.name == source)
                            }),
                        ))
                    } else {
                        None
                    };
                    if let Some(IrType::Function(signature)) = ir_signature {
                        let mut signature = signature;
                        signature.borrowed_result_source =
                            return_source.as_ref().and_then(|source| {
                                parameters
                                    .iter()
                                    .position(|parameter| &parameter.name == source)
                            });
                        c.facts = Some(FunctionFacts {
                            id: *id,
                            span: item.span,
                            source_module: module_name.clone(),
                            source_name: name.clone(),
                            specialization_key: None,
                            signature,
                            locals: Vec::new(),
                            expressions: Vec::new(),
                            path_uses: Vec::new(),
                            variant_uses: Vec::new(),
                            explicit_drops: Vec::new(),
                            explicit_asserts: Vec::new(),
                            char_from_u32: Vec::new(),
                            list_with_capacity: Vec::new(),
                            enum_equalities: Vec::new(),
                            explicit_replaces: Vec::new(),
                            explicit_swaps: Vec::new(),
                            self_field_extractions: Vec::new(),
                            temporary_field_extractions: Vec::new(),
                            temporary_field_unboxes: Vec::new(),
                            temporary_index_extractions: Vec::new(),
                            selected_calls: Vec::new(),
                            selected_operators: Vec::new(),
                            negated_operators: Vec::new(),
                            selected_assignments: Vec::new(),
                            matches: Vec::new(),
                            tuple_projections: Vec::new(),
                            optional_chains: Vec::new(),
                            bodyless_constructors: Vec::new(),
                            contextual_defaults: HashMap::new(),
                            diverging_boxes: Vec::new(),
                            box_constructors: Vec::new(),
                            box_coercions: Vec::new(),
                            match_unboxes: Vec::new(),
                            explicit_unboxes: Vec::new(),
                            box_exprs: Vec::new(),
                            tuple_initializers: Vec::new(),
                            next_expr: 0,
                            anonymous: None,
                            anonymous_functions: Vec::new(),
                            share_function_arguments: Vec::new(),
                        });
                    }
                    // Reused bodies need only declaration facts. Their prior
                    // node addresses must never enter the new syntax tree.
                    if let (Some(lookup), Some(facts)) = (lookup.as_mut(), c.facts.as_ref()) {
                        if lookup(item, *id, &facts.signature) {
                            all_facts.push(c.facts.take().unwrap());
                            continue;
                        }
                    }
                    // External declarations have no guest body to type-check.
                    // Their declared signature is still retained for call
                    // checking and IR import lowering.
                    if *external {
                        let previous_parameter_origins = std::mem::take(&mut c.parameter_origins);
                        c.scopes.push(HashMap::new());
                        for (parameter, function_parameter) in parameters.iter().zip(params.clone())
                        {
                            bind_parameter(&mut c, parameter, function_parameter.ty);
                        }
                        c.scopes.pop();
                        c.parameter_origins = previous_parameter_origins;
                    } else {
                        check_function_body(
                            &mut c,
                            parameters,
                            body,
                            params.clone(),
                            *result.clone(),
                            default_result.as_ref(),
                        );
                    }
                    if let Some(facts) = c.facts.take() {
                        all_facts.push(facts);
                    }
                }
            }
        }
        for item in &source.syntax.items {
            if matches!(&item.kind, ItemKind::InherentExtension { generic_parameters, .. } if !generic_parameters.is_empty())
            {
                continue;
            }
            let (target, methods) = match &item.kind {
                ItemKind::Extension {
                    target, methods, ..
                }
                | ItemKind::InherentExtension {
                    target, methods, ..
                } => (target, methods),
                _ => continue,
            };
            let target_ty = c.type_path(target);
            for method in methods {
                let Some(body) = &method.body else {
                    continue;
                };
                if !method.generic_parameters.is_empty() {
                    continue;
                }
                let function = extension_ids[&(
                    ExtensionIdentity {
                        package: resolution.package_for_module(module_name).to_owned(),
                        module: module_name.clone(),
                        span: item.span,
                    },
                    method.name.clone(),
                )];
                let mut parameters = vec![Parameter {
                    span: method.span,
                    mutable: false,
                    name: "self".to_owned(),
                    access: method.receiver,
                    ty: target.clone(),
                    default: None,
                }];
                parameters.extend(method.parameters.iter().cloned());
                let params = parameters
                    .iter()
                    .map(|parameter| FunctionParameter {
                        access: ir_access(parameter.access),
                        reassignable: false,
                        ty: if parameter.name == "self" {
                            target_ty.clone()
                        } else {
                            c.type_path(&parameter.ty)
                        },
                    })
                    .collect::<Vec<_>>();
                let result = method
                    .result
                    .as_ref()
                    .map(|ty| c.type_path(ty))
                    .unwrap_or(UNIT);
                if lowering {
                    if let Some(IrType::Function(signature)) = ir_scalar_function(&Ty::Function(
                        params.clone(),
                        Box::new(result.clone()),
                        false,
                        None,
                    )) {
                        c.facts = Some(FunctionFacts {
                            id: function,
                            span: method.span,
                            source_module: module_name.clone(),
                            source_name: method.name.clone(),
                            specialization_key: None,
                            signature,
                            locals: Vec::new(),
                            expressions: Vec::new(),
                            path_uses: Vec::new(),
                            variant_uses: Vec::new(),
                            explicit_drops: Vec::new(),
                            explicit_asserts: Vec::new(),
                            char_from_u32: Vec::new(),
                            list_with_capacity: Vec::new(),
                            enum_equalities: Vec::new(),
                            explicit_replaces: Vec::new(),
                            explicit_swaps: Vec::new(),
                            self_field_extractions: Vec::new(),
                            temporary_field_extractions: Vec::new(),
                            temporary_field_unboxes: Vec::new(),
                            temporary_index_extractions: Vec::new(),
                            selected_calls: Vec::new(),
                            selected_operators: Vec::new(),
                            negated_operators: Vec::new(),
                            selected_assignments: Vec::new(),
                            matches: Vec::new(),
                            tuple_projections: Vec::new(),
                            optional_chains: Vec::new(),
                            bodyless_constructors: Vec::new(),
                            contextual_defaults: HashMap::new(),
                            diverging_boxes: Vec::new(),
                            box_constructors: Vec::new(),
                            box_coercions: Vec::new(),
                            match_unboxes: Vec::new(),
                            explicit_unboxes: Vec::new(),
                            box_exprs: Vec::new(),
                            tuple_initializers: Vec::new(),
                            next_expr: 0,
                            anonymous: None,
                            anonymous_functions: Vec::new(),
                            share_function_arguments: Vec::new(),
                        });
                    }
                }
                check_function_body(
                    &mut c,
                    &parameters,
                    body,
                    params,
                    result,
                    method.default_result.as_ref(),
                );
                if let Some(facts) = c.facts.take() {
                    all_facts.push(facts);
                }
            }
        }
        diagnostics.extend(c.diagnostics);
    }
    // Only retain contexts for modules that actually receive specialization
    // requests. Build them with the same declaration imports and visibility
    // used for ordinary module checking.
    let mut environments: HashMap<String, ModuleEnvironment> = HashMap::new();
    let build_environment = |module_name: &str, syntax: &Module| {
        let mut c = Checker {
            alloc: project.manifest.alloc(),
            lowering,
            module: module_name.to_owned(),
            table: Rc::clone(&table),
            generic_functions: GenericFunctions {
                qualified: Rc::clone(&generic_templates),
                ..GenericFunctions::default()
            },
            extension_candidates: Rc::new(extension_candidates_for(
                module_name,
                project,
                resolution,
                &table,
                &extension_ids,
                &declarations,
            )),
            qualified_functions: Rc::clone(&signatures),
            qualified_function_ids: Rc::clone(&ids),
            ..checker()
        };
        install_function_environment(
            &mut c,
            module_name,
            syntax,
            resolution,
            &generic_templates,
            &signatures,
            &ids,
        );
        ModuleEnvironment::from_checker(&c)
    };
    let mut specialization_index = 0usize;
    let mut method_index = 0usize;
    let mut generic_limit_reported = false;
    let mut method_limit_reported = false;
    loop {
        let mut made_progress = false;
        loop {
            let request = specialization_registry
                .borrow()
                .requests
                .get(specialization_index)
                .cloned();
            let Some(request) = request else {
                break;
            };
            if specialization_index >= 256 {
                if !generic_limit_reported {
                    diagnostics.push(diagnostic(
                        7,
                        request.template.span,
                        "generic specialization limit exceeded (maximum 256 distinct functions)",
                    ));
                    generic_limit_reported = true;
                }
                specialization_index += 1;
                continue;
            }
            specialization_index += 1;
            made_progress = true;
            let Some(source) = resolution.modules.get(&request.template.module) else {
                diagnostics.push(diagnostic(
                    7,
                    request.template.span,
                    "generic specialization source module is unavailable",
                ));
                continue;
            };
            let Some(item) = source
                .syntax
                .items
                .iter()
                .find(|item| item.span == request.template.span && matches!(&item.kind, ItemKind::Function{name,..} if *name==request.template.name))
            else {
                diagnostics.push(diagnostic(
                    7,
                    request.template.span,
                    "generic specialization source declaration is unavailable",
                ));
                continue;
            };
            let ItemKind::Function {
                parameters,
                body,
                default_result,
                ..
            } = &item.kind
            else {
                unreachable!("generic template points to a function item")
            };
            let mut c = Checker {
                alloc: project.manifest.alloc(),
                lowering,
                module: request.template.module.clone(),
                table: Rc::clone(&table),
                generic_types: request.substitution.clone(),
                generic_consts: request.const_substitution.clone(),
                generic_evidence: request.evidence.clone(),
                specialization_registry: Some(Rc::clone(&specialization_registry)),
                qualified_functions: Rc::clone(&signatures),
                qualified_function_ids: Rc::clone(&ids),
                ..checker()
            };
            environments
                .entry(request.template.module.clone())
                .or_insert_with(|| build_environment(&request.template.module, &source.syntax))
                .install(&mut c);
            let params = parameters
                .iter()
                .map(|parameter| FunctionParameter {
                    access: ir_access(parameter.access),
                    reassignable: false,
                    ty: c.type_path(&parameter.ty),
                })
                .collect::<Vec<_>>();
            let result = request
                .template
                .result
                .as_ref()
                .map(|ty| c.type_path(ty))
                .unwrap_or(UNIT);
            if lowering {
                c.facts = Some(FunctionFacts {
                    id: request.id,
                    span: request.template.span,
                    source_module: request.template.module.clone(),
                    source_name: request.template.name.clone(),
                    specialization_key: Some(request.key.clone()),
                    signature: request.signature,
                    locals: Vec::new(),
                    expressions: Vec::new(),
                    path_uses: Vec::new(),
                    variant_uses: Vec::new(),
                    explicit_drops: Vec::new(),
                    explicit_asserts: Vec::new(),
                    char_from_u32: Vec::new(),
                    list_with_capacity: Vec::new(),
                    enum_equalities: Vec::new(),
                    explicit_replaces: Vec::new(),
                    explicit_swaps: Vec::new(),
                    self_field_extractions: Vec::new(),
                    temporary_field_extractions: Vec::new(),
                    temporary_field_unboxes: Vec::new(),
                    temporary_index_extractions: Vec::new(),
                    selected_calls: Vec::new(),
                    selected_operators: Vec::new(),
                    negated_operators: Vec::new(),
                    selected_assignments: Vec::new(),
                    matches: Vec::new(),
                    tuple_projections: Vec::new(),
                    optional_chains: Vec::new(),
                    bodyless_constructors: Vec::new(),
                    contextual_defaults: HashMap::new(),
                    diverging_boxes: Vec::new(),
                    box_constructors: Vec::new(),
                    box_coercions: Vec::new(),
                    match_unboxes: Vec::new(),
                    explicit_unboxes: Vec::new(),
                    box_exprs: Vec::new(),
                    tuple_initializers: Vec::new(),
                    next_expr: 0,
                    anonymous: None,
                    anonymous_functions: Vec::new(),
                    share_function_arguments: Vec::new(),
                });
            }
            if matches!(item.kind, ItemKind::Function { external: true, .. }) {
                c.scopes.push(HashMap::new());
                for (parameter, param) in parameters.iter().zip(params) {
                    bind_parameter(&mut c, parameter, param.ty);
                }
                c.scopes.pop();
            } else {
                check_function_body(
                    &mut c,
                    parameters,
                    body,
                    params,
                    result,
                    default_result.as_ref(),
                );
            }
            if let Some(facts) = c.facts.take() {
                all_facts.push(facts);
            }
            diagnostics.extend(c.diagnostics);
        }
        loop {
            let request = specialization_registry
                .borrow()
                .method_requests
                .get(method_index)
                .cloned();
            let Some(request) = request else {
                break;
            };
            if method_index >= 256 {
                if !method_limit_reported {
                    diagnostics.push(diagnostic(
                        7,
                        request.method.span,
                        "generic method specialization limit exceeded (maximum 256 distinct methods)",
                    ));
                    method_limit_reported = true;
                }
                method_index += 1;
                continue;
            }
            method_index += 1;
            made_progress = true;
            if request.identity.package != resolution.package_for_module(&request.module) {
                diagnostics.push(diagnostic(
                    7,
                    request.method.span,
                    "generic method package is unavailable",
                ));
                continue;
            }
            let Some(source) = resolution.modules.get(&request.module) else {
                diagnostics.push(diagnostic(
                    7,
                    request.method.span,
                    "generic method module is unavailable",
                ));
                continue;
            };
            let Some(extension) = source
                .syntax
                .items
                .iter()
                .find(|item| item.span == request.extension_span)
            else {
                diagnostics.push(diagnostic(
                    7,
                    request.method.span,
                    "generic method extension source is unavailable",
                ));
                continue;
            };
            let method = match &extension.kind {
                ItemKind::InherentExtension { methods, .. }
                | ItemKind::Extension { methods, .. } => methods.iter().find(|method| {
                    method.span == request.method.span && method.name == request.method.name
                }),
                _ => None,
            };
            let Some(method) = method else {
                diagnostics.push(diagnostic(
                    7,
                    request.method.span,
                    "generic method source is unavailable",
                ));
                continue;
            };
            let mut parameters = vec![Parameter {
                span: method.span,
                mutable: false,
                name: "self".to_owned(),
                access: method.receiver,
                ty: Type {
                    span: method.span,
                    path: vec!["Self".into()],
                    arguments: Vec::new(),
                },
                default: None,
            }];
            parameters.extend(method.parameters.iter().cloned());
            let mut c = Checker {
                alloc: project.manifest.alloc(),
                lowering,
                module: request.module.clone(),
                table: Rc::clone(&table),
                generic_types: request.substitution.clone(),
                generic_consts: request.const_substitution.clone(),
                generic_evidence: request.evidence.clone(),
                specialization_registry: Some(Rc::clone(&specialization_registry)),
                qualified_functions: Rc::clone(&signatures),
                qualified_function_ids: Rc::clone(&ids),
                ..checker()
            };
            environments
                .entry(request.module.clone())
                .or_insert_with(|| build_environment(&request.module, &source.syntax))
                .install(&mut c);
            let mut parameter_types = vec![FunctionParameter {
                access: ir_access(method.receiver),
                reassignable: false,
                ty: request.target.clone(),
            }];
            parameter_types.extend(method.parameters.iter().map(|parameter| FunctionParameter {
                access: ir_access(parameter.access),
                reassignable: false,
                ty: c.type_path(&parameter.ty),
            }));
            let result = method
                .result
                .as_ref()
                .map(|ty| c.type_path(ty))
                .unwrap_or(UNIT);
            if lowering {
                if let Some(IrType::Function(signature)) = ir_scalar_function(&Ty::Function(
                    parameter_types.clone(),
                    Box::new(result.clone()),
                    false,
                    None,
                )) {
                    c.facts = Some(FunctionFacts {
                        id: request.id,
                        span: method.span,
                        source_module: request.module.clone(),
                        source_name: method.name.clone(),
                        specialization_key: Some(request.key.clone()),
                        signature,
                        locals: Vec::new(),
                        expressions: Vec::new(),
                        path_uses: Vec::new(),
                        variant_uses: Vec::new(),
                        explicit_drops: Vec::new(),
                        explicit_asserts: Vec::new(),
                        char_from_u32: Vec::new(),
                        list_with_capacity: Vec::new(),
                        enum_equalities: Vec::new(),
                        explicit_replaces: Vec::new(),
                        explicit_swaps: Vec::new(),
                        self_field_extractions: Vec::new(),
                        temporary_field_extractions: Vec::new(),
                        temporary_field_unboxes: Vec::new(),
                        temporary_index_extractions: Vec::new(),
                        selected_calls: Vec::new(),
                        selected_operators: Vec::new(),
                        negated_operators: Vec::new(),
                        selected_assignments: Vec::new(),
                        matches: Vec::new(),
                        tuple_projections: Vec::new(),
                        optional_chains: Vec::new(),
                        bodyless_constructors: Vec::new(),
                        contextual_defaults: HashMap::new(),
                        diverging_boxes: Vec::new(),
                        box_constructors: Vec::new(),
                        box_coercions: Vec::new(),
                        match_unboxes: Vec::new(),
                        explicit_unboxes: Vec::new(),
                        box_exprs: Vec::new(),
                        tuple_initializers: Vec::new(),
                        next_expr: 0,
                        anonymous: None,
                        anonymous_functions: Vec::new(),
                        share_function_arguments: Vec::new(),
                    });
                }
            }
            if let Some(body) = &method.body {
                check_function_body(
                    &mut c,
                    &parameters,
                    body,
                    parameter_types,
                    result,
                    method.default_result.as_ref(),
                );
            }
            if let Some(facts) = c.facts.take() {
                all_facts.push(facts);
            }
            diagnostics.extend(c.diagnostics);
        }
        if !made_progress {
            break;
        }
    }
    all_facts.append(&mut specialization_registry.borrow_mut().anonymous);
    if diagnostics.is_empty() || body_diagnostics.is_some() {
        if let Some(output) = body_diagnostics {
            *output = diagnostics;
        }
        all_facts.sort_by_key(|facts| facts.id.0);
        Ok(TypedModule {
            functions: all_facts,
            types: if lowering {
                type_facts(&table)
            } else {
                Vec::new()
            },
        })
    } else {
        Err(diagnostics)
    }
}

fn checker() -> Checker {
    Checker {
        alloc: true,
        diagnostics: Vec::new(),
        lowering: true,
        allowed_arrays: HashSet::new(),
        concat_destination: None,
        share_field_assignment: false,
        parameter_origins: HashSet::new(),
        temporary_reference_argument: None,
        share_projection_argument: None,
        failed_fields: HashSet::new(),
        index_base: 0,
        module: String::new(),
        table: Rc::new(TypeTable::empty()),
        generic_types: HashMap::new(),
        generic_consts: HashMap::new(),
        generic_evidence: Vec::new(),
        generic_functions: GenericFunctions::default(),
        specialization_registry: None,
        generic_path_targets: HashMap::new(),
        functions: Rc::default(),
        function_ids: Rc::default(),
        facts: None,
        qualified_overrides: Rc::default(),
        qualified_functions: Rc::default(),
        qualified_function_ids: Rc::default(),
        imports: Rc::default(),
        extension_candidates: Rc::default(),
        scopes: Vec::new(),
        outer_scopes: Vec::new(),
        outer_boundary: 0,
        captured: RefCell::new(Vec::new()),
        capture_writes: HashSet::new(),
        capture_cache: HashMap::new(),
        next_capture_origin: 0,
        assignment_slots: None,
        closure_depth: 0,
        infer_depth: 0,
        closure_context: None,
        closure_exprs: HashMap::new(),
        closure_uses: HashSet::new(),
        direct_callees: HashSet::new(),
        value_call: false,
        result: UNIT,
        result_has_default: false,
        match_probe_depth: 0,
    }
}

/// Bind a direct, unconstrained type parameter from an already checked
/// argument. The argument's `Ty` is the source of truth (so aliases and
/// literal defaulting have already been resolved by expression checking).
/// This first inference primitive intentionally rejects compound parameter
/// patterns; those require recursive semantic substitution and remain gated.
fn infer_direct_type_parameter(
    generic_parameters: &HashSet<String>,
    written: &Type,
    actual: &Ty,
    substitutions: &mut HashMap<String, Ty>,
) -> Result<(), ()> {
    if written.path.len() != 1
        || !written.arguments.is_empty()
        || !generic_parameters.contains(&written.path[0])
        || matches!(actual, Ty::Error | Ty::Never)
    {
        return Err(());
    }
    match substitutions.get(&written.path[0]) {
        Some(previous) if previous != actual => Err(()),
        Some(_) => Ok(()),
        None => {
            substitutions.insert(written.path[0].clone(), actual.clone());
            Ok(())
        }
    }
}
/// A `borrow`/`share` function parameter is never `var fn`: `share fn` already
/// allows the callee to call a `var fn` value it is lent.
fn check_declared_parameter(c: &mut Checker, access: IrAccess, ty: &Ty, span: Span) {
    if access != IrAccess::Owned && matches!(ty, Ty::Function(_, _, true, _)) {
        c.error(
            17,
            span,
            "a `borrow` or `share` function parameter is written `borrow fn(...)` or `share fn(...)`; `var fn(...)` is the type of an owned value",
        );
    }
}
fn bind_parameter(c: &mut Checker, p: &Parameter, ty: Ty) {
    check_declared_parameter(c, ir_access(p.access), &ty, p.span);
    bind_named_parameter(
        c,
        &p.name,
        p.mutable,
        ir_access(p.access),
        p.span,
        p as *const _ as usize,
        ty,
    );
}
fn bind_named_parameter(
    c: &mut Checker,
    name: &str,
    var: bool,
    access: IrAccess,
    span: Span,
    origin: usize,
    ty: Ty,
) {
    if var && access != IrAccess::Owned {
        c.error(
            17,
            span,
            "borrow/share parameters cannot be rebound; remove the var modifier",
        );
    }
    c.parameter_origins.insert(origin);
    let local_ty = match access {
        IrAccess::Owned => ty.clone(),
        _ => Ty::Reference {
            access,
            inner: Box::new(ty.clone()),
            origin: ReferenceOrigin::Binding(origin),
        },
    };
    let mutable = access == IrAccess::Owned && var;
    let id = c.register_local(name, &local_ty, mutable, access, span, origin);
    if c.scopes
        .last_mut()
        .unwrap()
        .insert(
            name.to_owned(),
            Binding {
                closure: None,
                ty: local_ty,
                mutable,
                access,
                id,
                origin,
            },
        )
        .is_some()
    {
        c.error(3, span, format!("duplicate parameter '{name}'"));
    }
}

/// Adapter feeding the analysis type table to the shared `memobits_ir`
/// transport rule.
struct TyOwnerModel<'t>(&'t TypeTable);

impl memobits_ir::OwnerTypeModel for TyOwnerModel<'_> {
    type Ty = Ty;
    fn tuple_fields(&self, ty: &Ty) -> Option<(u32, Vec<Ty>)> {
        let Ty::Tuple(id, ..) = ty else { return None };
        Some((
            *id,
            self.0
                .info(*id)
                .fields
                .iter()
                .map(|f| f.ty.clone())
                .collect(),
        ))
    }
    fn owns_heap(&self, ty: &Ty) -> bool {
        table_owns_heap(self.0, ty, &mut HashSet::new())
    }
    fn view<'a>(&self, ty: &'a Ty) -> memobits_ir::OwnerTyView<'a, Ty> {
        use memobits_ir::OwnerTyView as View;
        match ty {
            Ty::String | Ty::List(_) | Ty::Box(_) => View::String,
            Ty::Primitive(_) | Ty::Function(..) | Ty::EmbeddedBytes => View::Primitive,
            Ty::Enum(..) if table_owns_heap(self.0, ty, &mut HashSet::new()) => View::HeapEnum,
            Ty::Tuple(..) if table_owns_heap(self.0, ty, &mut HashSet::new()) => View::Heap,
            Ty::Enum(..) | Ty::Tuple(..) => View::Primitive,
            Ty::Struct(id, _) => View::Struct(*id),
            Ty::Array(element, len) => View::Array {
                element,
                nonempty: *len != 0,
            },
            _ => View::Other,
        }
    }
    fn nominal_struct(&self, id: u32) -> Option<memobits_ir::OwnerStructDef<Ty>> {
        let info = self.0.info(id);
        if info.module == "\0tuple" {
            return None;
        }
        Some(memobits_ir::OwnerStructDef {
            fields: info.fields.iter().map(|field| field.ty.clone()).collect(),
        })
    }
}

/// Whether a value carries a live String, List or Box descriptor.
fn table_owns_heap(table: &TypeTable, ty: &Ty, visited: &mut HashSet<u32>) -> bool {
    match ty {
        Ty::String | Ty::List(_) | Ty::Box(_) => true,
        Ty::Array(element, len) => *len != 0 && table_owns_heap(table, element, visited),
        Ty::Struct(id, _) | Ty::Tuple(id, _, _) | Ty::Enum(id, _) => {
            if !visited.insert(*id) {
                return false;
            }
            let info = table.info(*id);
            info.fields
                .iter()
                .any(|field| table_owns_heap(table, &field.ty, visited))
                || info
                    .variants
                    .iter()
                    .flat_map(|variant| &variant.payload)
                    .any(|payload| table_owns_heap(table, payload, visited))
        }
        _ => false,
    }
}

#[cfg(test)]
mod access_tests;

#[cfg(test)]
mod environment_tests;
