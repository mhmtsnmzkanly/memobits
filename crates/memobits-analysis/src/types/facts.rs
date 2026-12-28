//! Typed facts produced by type checking and consumed by lowering.

use std::collections::HashMap;

use memobits_diagnostics::Span;
use memobits_ir::{
    Access as IrAccess, ErrorAncestry, FunctionId, LocalId, Signature, Type as IrType, TypeId,
};
use memobits_syntax::Access;

/// An expression identity within one checked function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExprId(pub u32);

/// Built-in non-integer, non-string method selected by type checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinMethod {
    ToU32,
    Float(memobits_core::float::FloatOperation),
    Reference(IrAccess),
    Copy,
    ValidateUtf8,
    ToUtf8String,
    ViewStr,
    ViewStrChecked,
    IsSome,
    IsNone,
    IsOk,
    IsErr,
    Contains,
    IndexOf,
    ListLen,
    ListGet,
    ListCapacity,
    ListPush,
    ListTryPush,
    ListPop,
    ListClear,
    ListRemove,
    ListInsert,
    ListReserve,
    ListTryReserve,
    ListShrink,
    StringPushStr,
    StringTryPushStr,
}

impl BuiltinMethod {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Float(_) => "float operation",
            Self::ToU32 => "to_u32",
            Self::Reference(IrAccess::Borrow) => "borrow",
            Self::Reference(IrAccess::Share) => "share",
            Self::Reference(IrAccess::Owned) => "owned",
            Self::Copy => "copy",
            Self::ValidateUtf8 => "validate_utf8",
            Self::ToUtf8String => "to_utf8_string",
            Self::ViewStr => "view_str",
            Self::ViewStrChecked => "view_str_checked",
            Self::IsSome => "is_some",
            Self::IsNone => "is_none",
            Self::IsOk => "is_ok",
            Self::IsErr => "is_err",
            Self::Contains => "contains",
            Self::IndexOf => "index_of",
            Self::ListLen => "len",
            Self::ListGet => "get",
            Self::ListCapacity => "capacity",
            Self::ListPush => "push",
            Self::ListTryPush => "try_push",
            Self::ListPop => "pop",
            Self::ListClear => "clear",
            Self::ListRemove => "remove",
            Self::ListInsert => "insert",
            Self::ListReserve => "reserve",
            Self::ListTryReserve => "try_reserve",
            Self::ListShrink => "shrink",
            Self::StringPushStr => "push_str",
            Self::StringTryPushStr => "try_push_str",
        }
    }

    pub(crate) fn resolve_outcome_predicate(name: &str) -> Option<Self> {
        Some(match name {
            "is_some" => Self::IsSome,
            "is_none" => Self::IsNone,
            "is_ok" => Self::IsOk,
            "is_err" => Self::IsErr,
            _ => return None,
        })
    }

    pub(crate) fn resolve_list_mutation(name: &str) -> Option<Self> {
        Some(match name {
            "push" => Self::ListPush,
            "try_push" => Self::ListTryPush,
            "pop" => Self::ListPop,
            "clear" => Self::ListClear,
            "remove" => Self::ListRemove,
            "insert" => Self::ListInsert,
            "reserve" => Self::ListReserve,
            "try_reserve" => Self::ListTryReserve,
            "shrink" => Self::ListShrink,
            _ => return None,
        })
    }
}

/// A type fact produced by successful checking. `None` means the expression
/// never yields a value (for example, a block that returns).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpressionFact {
    pub id: ExprId,
    /// Diagnostic recovery must distinguish a failed expression from a
    /// valid diverging one, even when neither has an IR type.
    pub(crate) failed: bool,
    /// Set only when resolution selected the compiler-owned integer method.
    pub(crate) core_method: Option<memobits_core::Method>,
    pub(crate) string_method: Option<memobits_core::string::StringMethod>,
    pub(crate) builtin_method: Option<BuiltinMethod>,
    pub span: Span,
    pub ty: Option<IrType>,
    /// Used only while lowering the same borrowed syntax tree.
    pub(crate) node_addr: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalFact {
    pub id: LocalId,
    pub name: String,
    pub ty: IrType,
    /// Parameter access mode; it does not represent permission to rebind.
    pub access: IrAccess,
    /// Whether the local binding itself can be reassigned.
    pub mutable: bool,
    /// A `share fn` parameter (or share capture of a function value): in IR it
    /// is a `Borrow` reference, so the share access is kept here.
    pub share_function: bool,
    pub span: Span,
    pub(crate) node_addr: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathTarget {
    Local(LocalId),
    Function(FunctionId),
    /// A const generic parameter used as a `u32` value; the number is the
    /// argument of the specialization being checked.
    Const(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathUse {
    pub expression: ExprId,
    pub target: PathTarget,
    /// Access of a local binding use; function references have no access mode.
    pub access: Option<IrAccess>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionalChainFact {
    pub expression: ExprId,
    pub flattened: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectedCall {
    pub expression: ExprId,
    pub function: FunctionId,
    pub receiver_access: Access,
    pub signature: Signature,
}

/// A construction of an enum variant. `expression` is the path expression of a
/// unit variant, or the call expression of a payload variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantUse {
    pub expression: ExprId,
    /// Absent when a diverging payload prevents inference of the enum type.
    pub enum_id: Option<TypeId>,
    /// Index into the enum's variants.
    pub variant: u32,
}

/// A checked `match`. `expression` is the match expression; `arms` follow the
/// source order of its arms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchFact {
    pub expression: ExprId,
    /// The scrutinee is matched in place (a reference, or an element or field
    /// place): nothing is consumed and aggregate payload bindings are borrows.
    pub borrowed: bool,
    pub arms: Vec<MatchArmFact>,
}

impl MatchPattern {
    /// The binding locals of this pattern, in source order.
    pub fn collect_bindings(&self, into: &mut Vec<LocalId>) {
        match self {
            MatchPattern::Wildcard => {}
            MatchPattern::Bind(local) => into.extend(*local),
            MatchPattern::At(local, pattern) => {
                into.extend(*local);
                pattern.collect_bindings(into);
            }
            MatchPattern::Unbox(_, pattern) => pattern.collect_bindings(into),
            MatchPattern::Variant { args, .. } | MatchPattern::Tuple(args) => {
                for arg in args {
                    arg.collect_bindings(into);
                }
            }
            MatchPattern::Literal(_) | MatchPattern::Range { .. } => {}
            // Every alternative binds the same locals.
            MatchPattern::Or(alternatives) => {
                if let Some(first) = alternatives.first() {
                    first.collect_bindings(into);
                }
            }
        }
    }

    /// The or-free patterns this pattern stands for: one per way of choosing
    /// an alternative at every `|`.
    pub fn alternatives(&self) -> Vec<MatchPattern> {
        match self {
            MatchPattern::Or(alternatives) => alternatives
                .iter()
                .flat_map(MatchPattern::alternatives)
                .collect(),
            MatchPattern::At(local, pattern) => pattern
                .alternatives()
                .into_iter()
                .map(|pattern| MatchPattern::At(*local, Box::new(pattern)))
                .collect(),
            MatchPattern::Unbox(option, pattern) => pattern
                .alternatives()
                .into_iter()
                .map(|pattern| MatchPattern::Unbox(option.clone(), Box::new(pattern)))
                .collect(),
            MatchPattern::Variant { variant, args } => product(args)
                .into_iter()
                .map(|args| MatchPattern::Variant {
                    variant: *variant,
                    args,
                })
                .collect(),
            MatchPattern::Tuple(args) => {
                product(args).into_iter().map(MatchPattern::Tuple).collect()
            }
            other => vec![other.clone()],
        }
    }

    /// The same pattern with every binding local replaced through `map`
    /// (keyed by the binding's name).
    pub(super) fn rebind(&mut self, locals: &[LocalFact], map: &HashMap<String, Option<LocalId>>) {
        match self {
            MatchPattern::Bind(Some(local)) => {
                if let Some(target) = locals
                    .get(local.0 as usize)
                    .and_then(|fact| map.get(&fact.name))
                {
                    *self = MatchPattern::Bind(*target);
                }
            }
            MatchPattern::At(local, pattern) => {
                if let Some(local_id) = local.as_ref() {
                    if let Some(target) = locals
                        .get(local_id.0 as usize)
                        .and_then(|fact| map.get(&fact.name))
                    {
                        *local = *target;
                    }
                }
                pattern.rebind(locals, map);
            }
            MatchPattern::Unbox(_, pattern) => pattern.rebind(locals, map),
            MatchPattern::Variant { args, .. } | MatchPattern::Tuple(args) => {
                for arg in args {
                    arg.rebind(locals, map);
                }
            }
            MatchPattern::Or(alternatives) => {
                for alternative in alternatives {
                    alternative.rebind(locals, map);
                }
            }
            MatchPattern::Wildcard
            | MatchPattern::Bind(None)
            | MatchPattern::Literal(_)
            | MatchPattern::Range { .. } => {}
        }
    }
}

/// Every combination of one alternative per argument.
fn product(args: &[MatchPattern]) -> Vec<Vec<MatchPattern>> {
    let mut combinations: Vec<Vec<MatchPattern>> = vec![Vec::new()];
    for arg in args {
        let options = arg.alternatives();
        combinations = combinations
            .iter()
            .flat_map(|prefix| {
                options.iter().map(move |option| {
                    let mut next = prefix.clone();
                    next.push(option.clone());
                    next
                })
            })
            .collect();
    }
    combinations
}

/// One arm: its checked pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArmFact {
    pub pattern: MatchPattern,
    /// `pattern` with every `|` resolved: one entry per alternative, all
    /// binding the same locals. The decision tree has one leaf per entry.
    pub alternatives: Vec<MatchPattern>,
    /// The arm has an `if` guard. A guarded arm is only taken when the guard
    /// holds; it never counts toward exhaustiveness.
    pub guarded: bool,
    /// For a guarded arm of a consuming match: `alternatives` with the
    /// bindings replaced by guard-phase locals (copies of primitives and
    /// read-only references to everything else). The guard reads those; the
    /// real bindings are moved in only once the guard has held. Empty
    /// otherwise.
    pub guard_alternatives: Vec<MatchPattern>,
}

/// A checked pattern at any depth. The type each node matches is implied by
/// the scrutinee type and the declarations, so lowering walks both together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatchPattern {
    /// `_`: matches anything and binds nothing.
    Wildcard,
    /// A binding: matches anything and binds it to a new local.
    Bind(Option<LocalId>),
    /// Binds the matched value while checking the nested pattern against it.
    At(Option<LocalId>, Box<MatchPattern>),
    /// Consumes a Box and tests its now-owned payload.
    Unbox(IrType, Box<MatchPattern>),
    /// A variant of the enum at this position, with one sub-pattern per
    /// payload value.
    Variant {
        variant: u32,
        args: Vec<MatchPattern>,
    },
    /// A tuple, with one sub-pattern per element.
    Tuple(Vec<MatchPattern>),
    /// A literal (or constant) value of an integer, float, bool, char or string
    /// position, compared by equality.
    Literal(PatternLiteral),
    /// Inclusive integer bounds after normalizing `..` to its last match.
    Range { low: i128, high: i128 },
    /// `p | q`: kept in the arm's pattern for coverage; the decision tree
    /// uses the or-free `alternatives`.
    Or(Vec<MatchPattern>),
}

/// The value of a literal pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternLiteral {
    /// A decimal integer, possibly negative, within its type's range.
    Integer(String),
    /// A finite f32/f64 value in canonical decimal form.
    Float(String),
    Bool(bool),
    Char(char),
    String(String),
}

/// Local-to-this-expression tuple alias resolutions used by lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TupleProjectionFact {
    pub(crate) node_addr: usize,
    pub slot: u32,
}

/// Destination slot for each tuple initializer element, in source order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TupleInitializerFact {
    pub(crate) node_addr: usize,
    pub slots: Vec<u32>,
}

/// Generated zero-argument calls must keep the same node addresses between
/// type checking and lowering, even when specialized facts are cloned.
#[derive(Clone, Debug)]
pub(crate) struct ContextualDefaults(pub std::sync::Arc<[memobits_syntax::FieldInit]>);

impl PartialEq for ContextualDefaults {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for ContextualDefaults {}

/// Facts are indexed by function, then by fresh expression/local identities.
/// The syntax module is deliberately not relabeled as checked syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionFacts {
    pub id: FunctionId,
    pub span: Span,
    /// Original module and declaration name. A specialized function keeps
    /// this source identity while receiving its own collision-free IR name.
    pub(crate) source_module: String,
    pub(crate) source_name: String,
    pub(crate) specialization_key: Option<String>,
    pub signature: Signature,
    pub locals: Vec<LocalFact>,
    pub expressions: Vec<ExpressionFact>,
    pub path_uses: Vec<PathUse>,
    /// Enum variant constructions: a unit variant path or a payload call.
    pub variant_uses: Vec<VariantUse>,
    pub explicit_drops: Vec<ExprId>,
    pub explicit_asserts: Vec<ExprId>,
    /// `char::from_u32(value)` calls.
    pub char_from_u32: Vec<ExprId>,
    /// Built-in `List::with_capacity(value)` calls selected by type checking.
    pub list_with_capacity: Vec<ExprId>,
    /// `==` / `!=` on a payload-free enum: compared by tag.
    pub enum_equalities: Vec<ExprId>,
    pub explicit_replaces: Vec<ExprId>,
    pub explicit_swaps: Vec<ExprId>,
    /// Direct owner field projections moved from a consuming `self` receiver.
    pub self_field_extractions: Vec<ExprId>,
    pub temporary_field_extractions: Vec<ExprId>,
    pub temporary_field_unboxes: Vec<(ExprId, IrType)>,
    pub temporary_index_extractions: Vec<ExprId>,
    /// Interface extension selected for each explicitly constrained call.
    pub selected_calls: Vec<SelectedCall>,
    /// User-defined binary operator implementations selected for lowering.
    pub selected_operators: Vec<SelectedCall>,
    /// Overloaded `!=` expressions that negate a selected `PartialEq::eq` call.
    pub(crate) negated_operators: Vec<ExprId>,
    /// User-defined compound assignments selected for statement lowering.
    pub selected_assignments: Vec<SelectedCall>,
    /// `match` expressions over owned enums, with the pattern facts lowering needs.
    pub matches: Vec<MatchFact>,
    pub tuple_projections: Vec<TupleProjectionFact>,
    /// `opt?.field` and `opt?.method(...)` optional chaining expressions.
    pub optional_chains: Vec<OptionalChainFact>,
    /// Zero-argument constructions of a bodyless nominal type.
    pub bodyless_constructors: Vec<ExprId>,
    pub(crate) contextual_defaults: HashMap<ExprId, ContextualDefaults>,
    /// A Box or unbox argument never produced a value. There is no
    /// descriptor to construct or consume, only the argument to evaluate.
    pub(crate) diverging_boxes: Vec<ExprId>,
    /// `Box(value)` constructor calls.
    pub box_constructors: Vec<ExprId>,
    /// `unbox(b)` calls.
    pub explicit_unboxes: Vec<(ExprId, IrType)>,
    /// `match` expressions that consume an owned box: the match and the
    /// `Option` of the boxed value used to take it out.
    pub match_unboxes: Vec<(ExprId, IrType)>,
    /// Expressions whose type is a `Box` (or a reference to one) with the
    /// number of box levels, by AST node address; a field, index, method or
    /// match base found here is dereferenced before it is projected.
    pub box_exprs: Vec<(usize, u32)>,
    /// `.borrow()` / `.share()` conversions that lend the content of a box
    /// (by call node address, with the number of box levels).
    pub box_coercions: Vec<(usize, u32)>,
    pub tuple_initializers: Vec<TupleInitializerFact>,
    /// Set for an anonymous function: the function that contains it.
    pub(crate) anonymous: Option<AnonymousInfo>,
    /// Anonymous functions written directly in this function's body, by the
    /// address of their expression node.
    pub(crate) anonymous_functions: Vec<(usize, FunctionId)>,
    /// Arguments passed to `share fn` parameters, by expression address: an
    /// owned closure lent there may mutate its environment.
    pub(crate) share_function_arguments: Vec<usize>,
    pub(super) next_expr: u32,
}

/// Where an anonymous function was written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AnonymousInfo {
    pub(crate) parent: FunctionId,
    /// The variables of the enclosing function the closure uses, in the order
    /// of its trailing capture parameters.
    pub(crate) captures: Vec<CaptureFact>,
    /// Set when the closure is an owned value: its captures move into a heap
    /// environment (a variant of the environment enum of its function type).
    pub(crate) owned: Option<OwnedClosure>,
}

/// The environment of an owned closure: the wrapper struct of its function
/// type, the environment enum and the variant that holds its captures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OwnedClosure {
    pub(crate) wrapper: u32,
    pub(crate) env: u32,
    pub(crate) variant: u32,
}

/// One captured variable of a closure: the local of the enclosing function and
/// the access the closure holds on it (`Borrow` for read-only use, `Share` when
/// the closure mutates it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CaptureFact {
    pub(crate) name: String,
    pub(crate) local: LocalId,
    pub(crate) access: IrAccess,
}

/// One declared struct field with its IR type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldFact {
    pub name: String,
    pub public: bool,
    pub ty: IrType,
}

/// One declared enum variant with its payload types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantFact {
    pub name: String,
    pub payload: Vec<IrType>,
}

/// A checked struct or enum definition. `module` is the resolver's module name
/// (`""` for a standalone module); the type's `TypeId` is its index in
/// `TypedModule::types`. A struct has `fields`; an enum (`is_enum`) has
/// `variants`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeFact {
    pub range_inclusive: Option<bool>,
    pub module: String,
    pub name: String,
    pub span: Span,
    pub is_enum: bool,
    pub error_ancestry: Option<ErrorAncestry>,
    pub entry_outcome: Option<memobits_ir::EntryOutcome>,
    pub fields: Vec<FieldFact>,
    pub variants: Vec<VariantFact>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedModule {
    pub functions: Vec<FunctionFacts>,
    pub types: Vec<TypeFact>,
}
