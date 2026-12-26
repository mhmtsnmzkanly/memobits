//! Module-level `const NAME: T = expr;` items.
//!
//! A const is evaluated once at compile time and its value is inlined at every
//! use, so no runtime storage exists and later passes never see the item.
//! Initializers may use literals, other constants (any module, any order) and
//! the built-in operators that statically known expressions already support,
//! with the same checked semantics (`LE001` overflow, `LE002` division by
//! zero, `LE003` shift count). This pass runs after names and imports have
//! been validated, over every loaded module.
mod functions;
mod nominal;
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_syntax::numeric::{self, IntKind};
use memobits_syntax::{
    Block, Expr, ExprKind, InterfaceMethod, InterpolationAlignment, InterpolationFormat,
    InterpolationPart, InterpolationRadix, ItemKind, Module, NumberLiteral, Pattern, PatternKind,
    StatementKind, TupleBinding, Type, TypeArgument, TypeDefinition,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Maximum total scalar elements in a module-level `const` array (including
/// nested dimensions).
const MAX_CONST_ARRAY_ELEMENTS: usize = 4096;
/// Maximum nesting depth of a module-level `const` array (`array<array<..., N>, M>`).
const MAX_CONST_ARRAY_DEPTH: usize = 8;
/// Maximum expression recursion depth when evaluating a `const` initializer.
const MAX_CONST_EXPR_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
enum CTy {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
    Bool,
    Char,
    Str,
    Array(Box<CTy>, u32),
    Nominal(Key),
}

impl CTy {
    fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "f32" => Self::F32,
            "f64" => Self::F64,
            "bool" => Self::Bool,
            "char" => Self::Char,
            "string" => Self::Str,
            _ => return None,
        })
    }
    fn scalar_name(&self) -> Option<&'static str> {
        Some(match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Bool => "bool",
            Self::Char => "char",
            Self::Str => "string",
            Self::Array(..) | Self::Nominal(_) => return None,
        })
    }
    fn name(&self) -> String {
        match self.scalar_name() {
            Some(name) => name.to_owned(),
            None => match self {
                Self::Nominal((_, name)) => name.clone(),
                Self::Array(elem, len) => format!("array<{}, {len}>", elem.name()),
                _ => unreachable!(),
            },
        }
    }
    fn is_int(&self) -> bool {
        self.range().is_some()
    }
    fn is_float(&self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }
    fn is_numeric(&self) -> bool {
        self.is_int() || self.is_float()
    }
    fn is_signed(&self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }
    fn is_array_element(&self) -> bool {
        match self {
            Self::I8
            | Self::I16
            | Self::I32
            | Self::I64
            | Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::F32
            | Self::F64
            | Self::Bool
            | Self::Char => true,
            Self::Array(elem, _) => elem.is_array_element(),
            Self::Str | Self::Nominal(_) => false,
        }
    }
    fn array_depth(&self) -> usize {
        match self {
            Self::Array(elem, _) => 1 + elem.array_depth(),
            _ => 0,
        }
    }
    fn leaf_count(&self) -> Option<usize> {
        match self {
            Self::Array(elem, len) => elem.leaf_count()?.checked_mul(*len as usize),
            _ => Some(1),
        }
    }
    fn range(&self) -> Option<(i128, i128)> {
        Some(match self {
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::U64 => (0, u64::MAX as i128),
            _ => return None,
        })
    }
    fn int_kind(&self) -> Option<IntKind> {
        self.scalar_name().and_then(IntKind::from_name)
    }
    fn bits(&self) -> u32 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            _ => 64,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum CVal {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    Array(Vec<CVal>),
    Variant(String, Vec<Const>),
    Record(Vec<(String, Const)>),
}

fn same_const_value(left: &CVal, right: &CVal) -> bool {
    match (left, right) {
        (CVal::Int(a), CVal::Int(b)) => a == b,
        (CVal::Float(a), CVal::Float(b)) => a.to_bits() == b.to_bits(),
        (CVal::Bool(a), CVal::Bool(b)) => a == b,
        (CVal::Char(a), CVal::Char(b)) => a == b,
        (CVal::Str(a), CVal::Str(b)) => a == b,
        (CVal::Array(a), CVal::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| same_const_value(x, y))
        }
        _ => false,
    }
}

type Const = (CTy, CVal);
type Key = (String, String);

struct Decl {
    ty: Type,
    value: Expr,
    span: Span,
}

enum Lookup {
    NotConst,
    Failed,
    Value(Const),
}

fn error(category: Category, number: u16, span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(category, number).expect("static code"),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}

struct Folder<'a> {
    packages: Option<&'a super::PackageCompilation>,
    calls: functions::Calls,
    eval_depth: usize,
    split: &'a dyn Fn(&str) -> Option<(String, String)>,
    decls: HashMap<Key, Decl>,
    shapes: HashMap<Key, TypeDefinition>,
    imports: HashMap<Key, Key>,
    type_imports: &'a BTreeMap<String, BTreeMap<String, String>>,
    /// Per module: value names that resolve to a constant.
    bindings: HashMap<String, HashMap<String, Key>>,
    /// Per module: global names that are not constants (for the "not a
    /// constant" hint). Unknown names were already reported by the name pass.
    known: HashMap<String, HashSet<String>>,
    values: HashMap<Key, Option<Const>>,
    stack: Vec<Key>,
    cycles_reported: HashSet<Key>,
    diagnostics: Vec<Diagnostic>,
}

/// Evaluate every const of the given modules, inline its uses and remove the
/// const items (and the imports that named them). `split` maps a
/// `module::name` path to its module and member; `prelude` lists project
/// prelude aliases.
pub(crate) fn fold(
    modules: &mut [(String, &mut Module)],
    split: &dyn Fn(&str) -> Option<(String, String)>,
    prelude: &BTreeSet<String>,
    type_imports: &BTreeMap<String, BTreeMap<String, String>>,
    packages: Option<&super::PackageCompilation>,
) -> Vec<Diagnostic> {
    let mut folder = Folder {
        packages,
        calls: functions::Calls::default(),
        eval_depth: 0,
        split,
        decls: HashMap::new(),
        shapes: HashMap::new(),
        imports: HashMap::new(),
        type_imports,
        bindings: HashMap::new(),
        known: HashMap::new(),
        values: HashMap::new(),
        stack: Vec::new(),
        cycles_reported: HashSet::new(),
        diagnostics: Vec::new(),
    };
    for (module, syntax) in modules.iter() {
        for item in &syntax.items {
            if let Err(diagnostic) = folder.calls.register(module, item) {
                folder.diagnostics.push(diagnostic);
            }
            if let ItemKind::Const {
                name, ty, value, ..
            } = &item.kind
            {
                folder.decls.insert(
                    (module.clone(), name.clone()),
                    Decl {
                        ty: ty.clone(),
                        value: value.clone(),
                        span: item.span,
                    },
                );
            }
        }
    }
    for (module, syntax) in modules.iter() {
        let mut bindings = HashMap::new();
        if syntax
            .items
            .iter()
            .any(|item| matches!(&item.kind,ItemKind::Const{name,..} if name.contains("::")))
        {
            for item in &syntax.items {
                if let ItemKind::Type {
                    name,
                    definition,
                    generic_parameters,
                    ..
                } = &item.kind
                {
                    if generic_parameters.is_empty()
                        && matches!(
                            definition,
                            TypeDefinition::Struct(_) | TypeDefinition::Enum(_)
                        )
                    {
                        folder
                            .shapes
                            .insert((module.clone(), name.clone()), definition.clone());
                    }
                }
            }
        }
        let mut known: HashSet<String> = prelude.iter().cloned().collect();
        for item in &syntax.items {
            match &item.kind {
                ItemKind::Const { name, .. } => {
                    bindings.insert(name.clone(), (module.clone(), name.clone()));
                }
                ItemKind::Type {
                    name,
                    definition: TypeDefinition::Alias(target),
                    ..
                } if target.path.len() == 1 => {
                    folder.imports.insert(
                        (module.clone(), name.clone()),
                        (module.clone(), target.path[0].clone()),
                    );
                    known.insert(name.clone());
                }
                ItemKind::Function { name, .. }
                | ItemKind::Type { name, .. }
                | ItemKind::Interface { name, .. } => {
                    known.insert(name.clone());
                }
                ItemKind::Use {
                    path,
                    alias,
                    public,
                    ..
                } => {
                    let Some(bound) = alias.as_ref().or(path.last()) else {
                        continue;
                    };
                    let target = (folder.split)(&path.join("::"));
                    if let Some(key) = &target {
                        if *public {
                            folder
                                .calls
                                .reexports
                                .insert((module.clone(), bound.clone()), key.clone());
                        }
                        folder
                            .imports
                            .insert((module.clone(), bound.clone()), key.clone());
                    }
                    match target {
                        Some(key) if folder.decls.contains_key(&key) => {
                            bindings.insert(bound.clone(), key);
                        }
                        _ => {
                            known.insert(bound.clone());
                        }
                    }
                }
                ItemKind::Extension { .. } | ItemKind::InherentExtension { .. } => {}
            }
        }
        folder.bindings.insert(module.clone(), bindings);
        folder.known.insert(module.clone(), known);
    }
    if let Err(diagnostic) = folder.check_functions() {
        folder.diagnostics.push(diagnostic);
    }
    if !folder.diagnostics.is_empty() {
        return folder.diagnostics;
    }
    let mut keys: Vec<Key> = folder.decls.keys().cloned().collect();
    keys.sort();
    for key in &keys {
        let span = folder.decls[key].span;
        folder.value(key, span);
    }
    for (module, syntax) in modules.iter_mut() {
        let mut rewriter = Rewriter {
            folder: &folder,
            module,
            scopes: Vec::new(),
            generics: Vec::new(),
            type_parameters: Vec::new(),
            diagnostics: Vec::new(),
        };
        rewriter.module(syntax);
        let diagnostics = rewriter.diagnostics;
        folder.diagnostics.extend(diagnostics);
        let bound = folder
            .bindings
            .get(module.as_str())
            .cloned()
            .unwrap_or_default();
        syntax.items.retain(|item| match &item.kind {
            ItemKind::Const { .. } => false,
            ItemKind::Use { path, alias, .. } => {
                let name = alias.as_ref().or(path.last());
                !name.is_some_and(|name| {
                    bound
                        .get(name)
                        .is_some_and(|key| (folder.split)(&path.join("::")).as_ref() == Some(key))
                })
            }
            _ => true,
        });
    }
    folder.diagnostics
}

// Built-in constants can occur even when there are no const declarations.
// Use the same traversal for paths in expressions, patterns and defaults.
pub(super) fn is_numeric_constant(path: &[String]) -> bool {
    numeric_constant(path).is_some()
}

fn numeric_constant(path: &[String]) -> Option<Const> {
    let [owner, member] = path else { return None };
    let ty = CTy::from_name(owner)?;
    let value = if let Some((min, max)) = ty.range() {
        CVal::Int(match member.as_str() {
            "MIN" => min,
            "MAX" => max,
            _ => return None,
        })
    } else if ty.is_float() {
        let (single, double) = match member.as_str() {
            "MIN" => (f32::MIN, f64::MIN),
            "MAX" => (f32::MAX, f64::MAX),
            "EPSILON" => (f32::EPSILON, f64::EPSILON),
            "PI" => (std::f32::consts::PI, std::f64::consts::PI),
            "TAU" => (std::f32::consts::TAU, std::f64::consts::TAU),
            _ => return None,
        };
        CVal::Float(if ty == CTy::F32 {
            f64::from(single)
        } else {
            double
        })
    } else {
        return None;
    };
    Some((ty, value))
}

impl Folder<'_> {
    fn display(&self, key: &Key, same_module: bool, relative_to: &str) -> String {
        if same_module && key.0 == relative_to {
            key.1.clone()
        } else {
            format!("{}::{}", key.0, key.1)
        }
    }

    /// The value of a constant, evaluating it on first use. `None` means an
    /// error was already reported for it (or for one of its dependencies).
    fn value(&mut self, key: &Key, use_span: Span) -> Option<Const> {
        if let Some(value) = self.values.get(key) {
            return value.clone();
        }
        if let Some(position) = self.stack.iter().position(|entry| entry == key) {
            let cycle: Vec<Key> = self.stack[position..].to_vec();
            if cycle
                .iter()
                .all(|entry| self.cycles_reported.insert(entry.clone()))
            {
                let mut names: Vec<String> = cycle
                    .iter()
                    .map(|entry| self.display(entry, cycle.iter().all(|e| e.0 == key.0), &key.0))
                    .collect();
                names.push(self.display(key, cycle.iter().all(|e| e.0 == key.0), &key.0));
                self.diagnostics.push(error(
                    Category::StaticOperation,
                    4,
                    use_span,
                    format!("constant cycle: {}", names.join(" -> ")),
                ));
            }
            return None;
        }
        if self.stack.len() >= MAX_CONST_EXPR_DEPTH {
            return self.fail(
                Category::StaticOperation,
                6,
                use_span,
                "constant dependency depth exceeds 64",
            );
        }
        let decl = self.decls.get(key)?;
        let (ty, initializer) = (decl.ty.clone(), decl.value.clone());
        self.stack.push(key.clone());
        // A declaration has its own budget even when first reached through
        // another initializer. Memoization must not affect acceptance.
        let saved_steps = std::mem::take(&mut self.calls.steps);
        let result = self.evaluate_declaration(key, &ty, &initializer);
        self.calls.steps = saved_steps;
        self.stack.pop();
        self.values.insert(key.clone(), result.clone());
        result
    }

    fn evaluate_declaration(&mut self, key: &Key, ty: &Type, initializer: &Expr) -> Option<Const> {
        let declared = self.resolve_const_type(ty, &key.0, 0)?;
        let (found, value) = self.eval(initializer, Some(&declared), &key.0, 0)?;
        if found != declared {
            self.diagnostics.push(error(
                Category::Type,
                2,
                initializer.span,
                format!(
                    "expected {}, found {} (the initializer of const `{}`)",
                    declared.name(),
                    found.name(),
                    key.1
                ),
            ));
            return None;
        }
        Some((declared, value))
    }

    fn resolve_const_type(&mut self, ty: &Type, module: &str, depth: usize) -> Option<CTy> {
        if depth == 0
            && self.stack.last().is_some_and(|k| k.1.contains("::"))
            && ty.path.len() == 1
            && ty.arguments.is_empty()
        {
            let key = (module.to_owned(), ty.path[0].clone());
            if self.shapes.contains_key(&key) {
                return Some(CTy::Nominal(key));
            }
        }
        if ty.path.as_slice() == ["array"] && ty.arguments.len() == 2 {
            let next_depth = depth + 1;
            if next_depth > MAX_CONST_ARRAY_DEPTH {
                self.diagnostics.push(error(
                    Category::StaticOperation,
                    6,
                    ty.span,
                    format!("const array nesting depth exceeds limit of {MAX_CONST_ARRAY_DEPTH}"),
                ));
                return None;
            }
            let TypeArgument::Type(elem_ty) = &ty.arguments[0] else {
                self.diagnostics.push(error(
                    Category::Type,
                    17,
                    ty.span,
                    "const array elements must be copy scalar types or nested const arrays",
                ));
                return None;
            };
            let len = self.resolve_const_len(&ty.arguments[1], ty.span, module)?;
            if len as usize > MAX_CONST_ARRAY_ELEMENTS {
                self.diagnostics.push(error(
                    Category::StaticOperation,
                    6,
                    ty.span,
                    format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
                ));
                return None;
            }
            let elem = self.resolve_const_type(elem_ty, module, next_depth)?;
            let array_ty = CTy::Array(Box::new(elem), len);
            if array_ty
                .leaf_count()
                .is_none_or(|count| count > MAX_CONST_ARRAY_ELEMENTS)
            {
                self.diagnostics.push(error(
                    Category::StaticOperation,
                    6,
                    ty.span,
                    format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
                ));
                return None;
            }
            return Some(array_ty);
        }
        if ty.arguments.is_empty() {
            if let [name] = ty.path.as_slice() {
                if let Some(scalar) = CTy::from_name(name) {
                    if depth > 0 && !scalar.is_array_element() {
                        self.diagnostics.push(error(
                            Category::Type,
                            17,
                            ty.span,
                            format!(
                                "const array elements must be copy scalar types or nested const arrays; `{name}` is not allowed"
                            ),
                        ));
                        return None;
                    }
                    return Some(scalar);
                }
            }
        }
        if depth == 0 {
            let hint = if ty.path.as_slice() == ["String"] {
                "; the type is spelled `string`"
            } else if ty.path.as_slice() == ["Array"] {
                "; the type is spelled `array<T, N>`"
            } else {
                ""
            };
            self.diagnostics.push(error(
                Category::Type,
                17,
                ty.span,
                format!(
                    "a const type must be an integer type, f32, f64, bool, char, string or an array of copy scalars{hint}"
                ),
            ));
        } else {
            self.diagnostics.push(error(
                Category::Type,
                17,
                ty.span,
                "const array elements must be copy scalar types or nested const arrays",
            ));
        }
        None
    }

    fn resolve_const_len(
        &mut self,
        arg: &TypeArgument,
        fallback_span: Span,
        module: &str,
    ) -> Option<u32> {
        match arg {
            TypeArgument::Integer(lit) => {
                let cleaned = lit.raw.replace('_', "");
                match cleaned.parse::<u32>() {
                    Ok(value) => Some(value),
                    Err(_) => {
                        self.diagnostics.push(error(
                            Category::Type,
                            8,
                            lit.span,
                            "array length exceeds implementation limit u32::MAX",
                        ));
                        None
                    }
                }
            }
            TypeArgument::Const(name) => {
                let (ty, val) = self.path(fallback_span, std::slice::from_ref(name), module)?;
                match (ty, val) {
                    (CTy::U32, CVal::Int(value)) => u32::try_from(value).ok(),
                    (found, _) => {
                        self.diagnostics.push(error(
                            Category::Type,
                            17,
                            fallback_span,
                            format!(
                                "const `{name}` is {}; an array length or const argument must be a u32 constant",
                                found.name()
                            ),
                        ));
                        None
                    }
                }
            }
            TypeArgument::Type(inner) if inner.arguments.is_empty() && !inner.path.is_empty() => {
                let (ty, val) = self.path(inner.span, &inner.path, module)?;
                match (ty, val) {
                    (CTy::U32, CVal::Int(value)) => u32::try_from(value).ok(),
                    (found, _) => {
                        self.diagnostics.push(error(
                            Category::Type,
                            17,
                            inner.span,
                            format!(
                                "const `{}` is {}; an array length or const argument must be a u32 constant",
                                inner.path.join("::"),
                                found.name()
                            ),
                        ));
                        None
                    }
                }
            }
            _ => {
                self.diagnostics.push(error(
                    Category::Type,
                    17,
                    fallback_span,
                    "an array length or const argument must be a u32 constant",
                ));
                None
            }
        }
    }

    fn fail(
        &mut self,
        category: Category,
        number: u16,
        span: Span,
        message: &str,
    ) -> Option<Const> {
        let message = if self.calls.running() {
            format!("{message} (const fn call chain: {})", self.calls.trace())
        } else {
            message.to_string()
        };
        self.diagnostics
            .push(error(category, number, span, message));
        None
    }

    fn not_constant(&mut self, span: Span, what: &str) -> Option<Const> {
        self.fail(
            Category::StaticOperation,
            5,
            span,
            &format!("{what} is not allowed in a const initializer; use literals, other constants, const fn calls or built-in operators"),
        )
    }

    fn eval(
        &mut self,
        expr: &Expr,
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        if self.eval_depth >= MAX_CONST_EXPR_DEPTH {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                "const expression nesting depth exceeds limit of 64",
            );
        }
        self.eval_depth += 1;
        let result = self.eval_inner(expr, hint, module, depth);
        self.eval_depth -= 1;
        result
    }

    fn eval_inner(
        &mut self,
        expr: &Expr,
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        if !self.calls.charge() {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                "const fn evaluation step budget exceeded",
            );
        }
        if depth >= MAX_CONST_EXPR_DEPTH {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const expression nesting depth exceeds limit of {MAX_CONST_EXPR_DEPTH}"),
            );
        }
        let next = depth + 1;
        if let Some(CTy::Nominal(key)) = hint {
            if let Some(result) = self.aggregate(expr, key, module, next) {
                return result;
            }
        }
        match &expr.kind {
            ExprKind::Number(raw) => self.number(expr.span, raw, false, hint),
            ExprKind::TypedNumber { .. } | ExprKind::ConstArray(_) => None,
            ExprKind::Bool(value) => Some((CTy::Bool, CVal::Bool(*value))),
            ExprKind::CharLiteral(value) => Some((CTy::Char, CVal::Char(*value))),
            ExprKind::StringLiteral(text) => Some((CTy::Str, CVal::Str(text.clone()))),
            ExprKind::Interpolation(_) => self.not_constant(expr.span, "string interpolation"),
            ExprKind::Path(path) => self.path(expr.span, path, module),
            ExprKind::Array(elements) => self.array(expr, elements, hint, module, next),
            ExprKind::RepeatArray { value, count } => {
                self.repeat_array(expr, value, count, hint, module, next)
            }
            ExprKind::Index { base, index } => self.index(expr, base, index, module, next),
            ExprKind::Unary { operator, operand } => {
                self.unary(expr, operator, operand, hint, module, next)
            }
            ExprKind::Cast { value, target } => {
                let (source, value) = self.eval(value, None, module, next)?;
                let target_ty = match (target.path.as_slice(), target.arguments.is_empty()) {
                    ([name], true) => CTy::from_name(name),
                    _ => None,
                };
                let valid = target_ty.as_ref().is_some_and(|target_ty| {
                    (source.is_numeric() && target_ty.is_numeric())
                        || (source == CTy::Char && *target_ty == CTy::U32)
                });
                let is_char_target = target_ty == Some(CTy::Char);
                let Some(target_ty) = target_ty.filter(|_| valid) else {
                    let message = if is_char_target {
                        "numeric casts require an integer or floating-point source and target (or `char as u32`); use `char::from_u32(...)` to convert a `u32` to `char?`"
                    } else {
                        "numeric casts require an integer or floating-point source and target (or `char as u32`)"
                    };
                    return self.fail(Category::Type, 7, expr.span, message);
                };
                let result = cast(&source, &value, &target_ty);
                Some((target_ty, result))
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => self.binary(expr, operator, left, right, hint, module, next),
            ExprKind::Call { .. } => self.evaluate_call(expr, module, next),
            ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. } => {
                self.not_constant(expr.span, "a block, `if` or `match`")
            }
            _ => self.not_constant(expr.span, "this expression"),
        }
    }

    fn array(
        &mut self,
        expr: &Expr,
        elements: &[Expr],
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        if elements.len() > MAX_CONST_ARRAY_ELEMENTS {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
            );
        }
        let elem_hint = match hint {
            Some(CTy::Array(elem, _)) => Some(elem.as_ref()),
            _ => None,
        };
        if elements.is_empty() {
            let Some(elem_ty) = elem_hint else {
                return self.fail(
                    Category::Type,
                    2,
                    expr.span,
                    "cannot infer empty array element type; add an Array annotation",
                );
            };
            return Some((
                CTy::Array(Box::new(elem_ty.clone()), 0),
                CVal::Array(Vec::new()),
            ));
        }
        let mut elem_ty: Option<CTy> = elem_hint.cloned();
        let mut values = Vec::with_capacity(elements.len());
        for element in elements {
            let (ty, value) = self.eval(element, elem_ty.as_ref(), module, depth)?;
            if !ty.is_array_element() {
                return self.fail(
                    Category::Type,
                    17,
                    element.span,
                    &format!(
                        "const array elements must be copy scalar types or nested const arrays; `{}` is not allowed",
                        ty.name()
                    ),
                );
            }
            if let Some(expected) = &elem_ty {
                if ty != *expected {
                    return self.mismatch(element.span, expected, &ty);
                }
            } else {
                elem_ty = Some(ty);
            }
            values.push(value);
        }
        let elem_ty = elem_ty.expect("non-empty const array");
        let array_ty = CTy::Array(Box::new(elem_ty), elements.len() as u32);
        if array_ty.array_depth() > MAX_CONST_ARRAY_DEPTH {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array nesting depth exceeds limit of {MAX_CONST_ARRAY_DEPTH}"),
            );
        }
        if array_ty
            .leaf_count()
            .is_none_or(|count| count > MAX_CONST_ARRAY_ELEMENTS)
        {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
            );
        }
        Some((array_ty, CVal::Array(values)))
    }

    fn repeat_array(
        &mut self,
        expr: &Expr,
        value: &Expr,
        count: &memobits_syntax::IntegerLiteral,
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        let len = if count.raw.bytes().all(|b| b.is_ascii_digit() || b == b'_') {
            let cleaned = count.raw.replace('_', "");
            match cleaned.parse::<u32>() {
                Ok(n) => n,
                Err(_) => {
                    return self.fail(
                        Category::Type,
                        8,
                        count.span,
                        "array length exceeds implementation limit u32::MAX",
                    );
                }
            }
        } else {
            let (ty, val) = self.path(count.span, std::slice::from_ref(&count.raw), module)?;
            match (ty, val) {
                (CTy::U32, CVal::Int(n)) => u32::try_from(n).ok()?,
                (found, _) => {
                    return self.fail(
                        Category::Type,
                        17,
                        count.span,
                        &format!(
                            "const `{}` is {}; an array repeat count must be a u32 constant",
                            count.raw,
                            found.name()
                        ),
                    );
                }
            }
        };
        if len as usize > MAX_CONST_ARRAY_ELEMENTS {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
            );
        }
        let elem_hint = match hint {
            Some(CTy::Array(elem, _)) => Some(elem.as_ref()),
            _ => None,
        };
        let (elem_ty, elem_val) = self.eval(value, elem_hint, module, depth)?;
        if !elem_ty.is_array_element() {
            return self.fail(
                Category::Type,
                17,
                value.span,
                &format!(
                    "const array elements must be copy scalar types or nested const arrays; `{}` is not allowed",
                    elem_ty.name()
                ),
            );
        }
        let array_ty = CTy::Array(Box::new(elem_ty), len);
        if array_ty.array_depth() > MAX_CONST_ARRAY_DEPTH {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array nesting depth exceeds limit of {MAX_CONST_ARRAY_DEPTH}"),
            );
        }
        if array_ty
            .leaf_count()
            .is_none_or(|total| total > MAX_CONST_ARRAY_ELEMENTS)
        {
            return self.fail(
                Category::StaticOperation,
                6,
                expr.span,
                &format!("const array exceeds limit of {MAX_CONST_ARRAY_ELEMENTS} elements"),
            );
        }
        Some((array_ty, CVal::Array(vec![elem_val; len as usize])))
    }

    fn index(
        &mut self,
        _expr: &Expr,
        base: &Expr,
        index: &Expr,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        let (base_ty, base_val) = self.eval(base, None, module, depth)?;
        let (index_ty, index_val) = self.eval(index, None, module, depth)?;
        if !index_ty.is_int() {
            return self.fail(
                Category::Type,
                7,
                index.span,
                "array index must be an integer",
            );
        }
        let (elem_ty, len, elements) = match (base_ty, base_val) {
            (CTy::Array(elem_ty, len), CVal::Array(elements)) => (elem_ty, len, elements),
            (other, _) => {
                return self.fail(
                    Category::Type,
                    7,
                    base.span,
                    &format!(
                        "indexing requires an Array or List value, found {}",
                        other.name()
                    ),
                );
            }
        };
        let CVal::Int(idx) = index_val else {
            return None;
        };
        if idx < 0 || idx >= i128::from(len) {
            return self.fail(
                Category::Type,
                8,
                index.span,
                &format!("constant array index {idx} is out of bounds for length {len}"),
            );
        }
        Some((*elem_ty, elements[idx as usize].clone()))
    }

    fn number(
        &mut self,
        span: Span,
        raw: &NumberLiteral,
        negative: bool,
        hint: Option<&CTy>,
    ) -> Option<Const> {
        let cleaned = raw.replace('_', "");
        let explicit = raw.suffix.and_then(CTy::from_name);
        if raw.is_float() {
            let ty = explicit
                .unwrap_or_else(|| hint.filter(|ty| ty.is_float()).cloned().unwrap_or(CTy::F64));
            let parsed = if ty == CTy::F32 {
                cleaned.parse::<f32>().map(f64::from)
            } else {
                cleaned.parse::<f64>()
            };
            let Ok(mut value) = parsed else {
                return self.fail(Category::Type, 8, span, "invalid floating-point literal");
            };
            if negative {
                value = -value;
            }
            return Some((ty, CVal::Float(value)));
        }
        let ty = if let Some(ty) = explicit {
            if negative && !ty.is_signed() {
                return self.fail(
                    Category::Type,
                    7,
                    span,
                    "negation requires a signed numeric type",
                );
            }
            ty
        } else {
            let ty = hint.filter(|ty| ty.is_int()).cloned().unwrap_or(CTy::I32);
            if negative && !ty.is_signed() {
                CTy::I32
            } else {
                ty
            }
        };
        let Ok(magnitude) = cleaned.parse::<u128>() else {
            return self.fail(
                Category::Type,
                8,
                span,
                &format!("integer literal does not fit {}", ty.name()),
            );
        };
        let value = if negative {
            -(magnitude.min(i128::MAX as u128) as i128)
        } else {
            magnitude.min(i128::MAX as u128) as i128
        };
        let (min, max) = ty.range().expect("integer type");
        if value < min || value > max {
            return self.fail(
                Category::Type,
                8,
                span,
                &format!("integer literal does not fit {}", ty.name()),
            );
        }
        Some((ty, CVal::Int(value)))
    }

    fn path(&mut self, span: Span, path: &[String], module: &str) -> Option<Const> {
        if let [name] = path {
            if let Some(value) = self.calls.parameter(name) {
                return Some(value);
            }
        }
        if let Some(value) = numeric_constant(path) {
            return Some(value);
        }
        let key = if let [name] = path {
            match self.bindings.get(module).and_then(|b| b.get(name)) {
                Some(key) => key.clone(),
                None => {
                    // Unknown names were already reported by the name pass.
                    if self
                        .known
                        .get(module)
                        .is_some_and(|known| known.contains(name))
                    {
                        return self.fail(
                            Category::StaticOperation,
                            5,
                            span,
                            &format!("`{name}` is not a constant; a const initializer can use only literals, other constants and built-in operators"),
                        );
                    }
                    return None;
                }
            }
        } else {
            match self.member_key(module, path) {
                Some(key) if self.decls.contains_key(&key) => key,
                _ => {
                    return self.fail(
                        Category::StaticOperation,
                        5,
                        span,
                        &format!("`{}` is not a constant", path.join("::")),
                    );
                }
            }
        };
        self.value(&key, span)
    }

    fn unary(
        &mut self,
        expr: &Expr,
        operator: &str,
        operand: &Expr,
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        match operator {
            "-" => {
                if let ExprKind::Number(raw) = &operand.kind {
                    return self.number(expr.span, raw, true, hint);
                }
                let (ty, value) = self.eval(operand, None, module, depth)?;
                match value {
                    CVal::Float(value) if ty.is_float() => Some((ty, CVal::Float(-value))),
                    CVal::Int(value) if ty.is_int() => {
                        if !ty.is_signed() {
                            return self.fail(
                                Category::Type,
                                7,
                                expr.span,
                                "negation requires a signed numeric type",
                            );
                        }
                        self.int_result(expr.span, ty, -value)
                    }
                    _ => self.fail(
                        Category::Type,
                        7,
                        expr.span,
                        "negation requires a signed numeric type or Neg implementation",
                    ),
                }
            }
            "+" => {
                let (ty, value) =
                    self.eval(operand, hint.filter(|ty| ty.is_numeric()), module, depth)?;
                if ty.is_numeric() {
                    Some((ty, value))
                } else {
                    self.fail(
                        Category::Type,
                        7,
                        expr.span,
                        "unary arithmetic requires a number",
                    )
                }
            }
            "~" => {
                let int_hint = hint.filter(|ty| ty.is_int());
                let fallback = numeric::is_literal_tree(operand).then_some(CTy::U32);
                let (ty, value) =
                    self.eval(operand, int_hint.or(fallback.as_ref()), module, depth)?;
                match (value, ty.int_kind()) {
                    (CVal::Int(value), Some(kind)) => {
                        Some((ty, CVal::Int(numeric::complement(kind, value))))
                    }
                    _ => self.fail(
                        Category::Type,
                        7,
                        expr.span,
                        &format!("`~` requires an integer, found {}", ty.name()),
                    ),
                }
            }
            "!" => {
                let (ty, value) = self.eval(operand, Some(&CTy::Bool), module, depth)?;
                match value {
                    CVal::Bool(value) => Some((CTy::Bool, CVal::Bool(!value))),
                    _ => self.mismatch(operand.span, &CTy::Bool, &ty),
                }
            }
            _ => self.fail(
                Category::Type,
                7,
                expr.span,
                &format!("unsupported unary operator '{operator}'"),
            ),
        }
    }

    fn mismatch(&mut self, span: Span, expected: &CTy, found: &CTy) -> Option<Const> {
        self.fail(
            Category::Type,
            2,
            span,
            &format!("expected {}, found {}", expected.name(), found.name()),
        )
    }

    fn int_result(&mut self, span: Span, ty: CTy, value: i128) -> Option<Const> {
        let (min, max) = ty.range().expect("integer type");
        if value < min || value > max {
            return self.fail(
                Category::StaticOperation,
                1,
                span,
                "integer overflow in statically known expression",
            );
        }
        Some((ty, CVal::Int(value)))
    }

    fn binary(
        &mut self,
        expr: &Expr,
        operator: &str,
        left: &Expr,
        right: &Expr,
        hint: Option<&CTy>,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        let bool_op = matches!(operator, "&&" | "||");
        let bit_op = matches!(operator, "&" | "^" | "|" | "<<" | ">>");
        let (left_ty, left_value, right_ty, right_value);
        if bool_op {
            let l = self.eval(left, Some(&CTy::Bool), module, depth);
            // Ordinary initializers still check both operands. Marked bodies
            // receive a full type check as ordinary functions, so execution
            // can skip an unselected operand without losing type errors.
            if self.calls.running()
                && matches!(&l,Some((CTy::Bool,CVal::Bool(b))) if *b == (operator == "||"))
            {
                return l;
            }
            let r = self.eval(right, Some(&CTy::Bool), module, depth);
            let (l, r) = (l?, r?);
            if l.0 != CTy::Bool {
                return self.mismatch(left.span, &CTy::Bool, &l.0);
            }
            if r.0 != CTy::Bool {
                return self.mismatch(right.span, &CTy::Bool, &r.0);
            }
            let (CVal::Bool(l), CVal::Bool(r)) = (l.1, r.1) else {
                return None;
            };
            return Some((
                CTy::Bool,
                CVal::Bool(if operator == "&&" { l && r } else { l || r }),
            ));
        }
        if bit_op {
            let shifting = matches!(operator, "<<" | ">>");
            let literal_left = matches!(&left.kind, ExprKind::Number(raw) if raw.suffix.is_none())
                || matches!(&left.kind, ExprKind::Unary { operator, operand }
                    if (operator == "+" || operator == "-")
                        && matches!(&operand.kind, ExprKind::Number(raw) if raw.suffix.is_none()));
            let int_hint = hint.filter(|ty| ty.is_int());
            let mut early_right = None;
            let l = if !shifting && int_hint.is_none() && literal_left {
                let right_hint = numeric::is_literal_tree(right).then_some(CTy::U32);
                let r = self.eval(right, right_hint.as_ref(), module, depth)?;
                let l = self.eval(left, Some(&r.0), module, depth)?;
                early_right = Some(r);
                l
            } else {
                let fallback = numeric::is_literal_tree(left).then_some(CTy::U32);
                self.eval(left, int_hint.or(fallback.as_ref()), module, depth)?
            };
            if !l.0.is_int() {
                return self.fail(
                    Category::Type,
                    7,
                    left.span,
                    if shifting {
                        "shift requires integers"
                    } else {
                        "bitwise operators require integers"
                    },
                );
            }
            let right_expected = if shifting { CTy::U32 } else { l.0.clone() };
            let r = match early_right {
                Some(r) => r,
                None => self.eval(right, Some(&right_expected), module, depth)?,
            };
            if r.0 != right_expected {
                return self.mismatch(right.span, &right_expected, &r.0);
            }
            let (CVal::Int(lv), CVal::Int(rv)) = (l.1, r.1) else {
                return None;
            };
            let kind = l.0.int_kind()?;
            let value = if shifting {
                match numeric::shift(kind, operator == "<<", lv, rv as u128) {
                    Some(value) => value,
                    None => {
                        return self.fail(
                            Category::StaticOperation,
                            3,
                            expr.span,
                            &format!(
                                "{} shift count must be less than {}",
                                kind.name(),
                                kind.bits
                            ),
                        );
                    }
                }
            } else {
                numeric::bitwise(operator.chars().next().expect("operator"), lv, rv)
            };
            return Some((l.0, CVal::Int(value)));
        }
        let expected_num = hint.filter(|ty| ty.is_numeric());
        let is_literal = |e: &Expr| {
            matches!(&e.kind, ExprKind::Number(raw) if raw.suffix.is_none())
                || matches!(&e.kind, ExprKind::Unary { operator, operand }
                    if (operator == "+" || operator == "-")
                        && matches!(&operand.kind, ExprKind::Number(raw) if raw.suffix.is_none()))
        };
        if expected_num.is_none() && is_literal(left) {
            let r = self.eval(right, None, module, depth)?;
            let l = self.eval(left, Some(&r.0), module, depth)?;
            (left_ty, left_value, right_ty, right_value) = (l.0, l.1, r.0, r.1);
        } else {
            let l = self.eval(left, expected_num, module, depth)?;
            let r = self.eval(right, Some(&l.0), module, depth)?;
            (left_ty, left_value, right_ty, right_value) = (l.0, l.1, r.0, r.1);
        }
        let arithmetic = matches!(operator, "+" | "-" | "*" | "/" | "%");
        let ordering = matches!(operator, "<" | "<=" | ">" | ">=");
        if arithmetic && !left_ty.is_numeric() {
            return self.fail(Category::Type, 7, left.span, "arithmetic requires numbers");
        }
        if operator == "%" && !left_ty.is_int() {
            return self.fail(Category::Type, 7, expr.span, "remainder requires integers");
        }
        if ordering && !left_ty.is_numeric() {
            return self.fail(Category::Type, 7, left.span, "ordering requires numbers");
        }
        if matches!(operator, "==" | "!=")
            && !(left_ty.is_numeric() || matches!(left_ty, CTy::Bool | CTy::Char))
        {
            return self.fail(
                Category::Type,
                7,
                left.span,
                "equality requires numeric or Bool operands",
            );
        }
        if right_ty != left_ty {
            return self.mismatch(right.span, &left_ty, &right_ty);
        }
        match (&left_value, &right_value) {
            (CVal::Int(l), CVal::Int(r)) => {
                let (l, r) = (*l, *r);
                if arithmetic {
                    let result = match operator {
                        "+" => l.checked_add(r),
                        "-" => l.checked_sub(r),
                        "*" => l.checked_mul(r),
                        "/" | "%" if r == 0 => {
                            return self.fail(
                                Category::StaticOperation,
                                2,
                                expr.span,
                                "division or remainder by zero in statically known expression",
                            );
                        }
                        "/" => l.checked_div(r),
                        _ => l.checked_rem(r),
                    };
                    let Some(result) = result else {
                        return self.fail(
                            Category::StaticOperation,
                            1,
                            expr.span,
                            "integer overflow in statically known expression",
                        );
                    };
                    return self.int_result(expr.span, left_ty, result);
                }
                Some((CTy::Bool, CVal::Bool(compare(operator, l.cmp(&r)))))
            }
            (CVal::Float(l), CVal::Float(r)) => {
                let (l, r) = (*l, *r);
                if arithmetic {
                    let result = if left_ty == CTy::F32 {
                        let (l, r) = (l as f32, r as f32);
                        (match operator {
                            "+" => l + r,
                            "-" => l - r,
                            "*" => l * r,
                            _ => l / r,
                        }) as f64
                    } else {
                        match operator {
                            "+" => l + r,
                            "-" => l - r,
                            "*" => l * r,
                            _ => l / r,
                        }
                    };
                    return Some((left_ty, CVal::Float(result)));
                }
                let result = match operator {
                    "==" => l == r,
                    "!=" => l != r,
                    "<" => l < r,
                    "<=" => l <= r,
                    ">" => l > r,
                    _ => l >= r,
                };
                Some((CTy::Bool, CVal::Bool(result)))
            }
            (CVal::Bool(l), CVal::Bool(r)) => {
                Some((CTy::Bool, CVal::Bool((operator == "==") == (l == r))))
            }
            (CVal::Char(l), CVal::Char(r)) => {
                Some((CTy::Bool, CVal::Bool((operator == "==") == (l == r))))
            }
            _ => None,
        }
    }
}

fn compare(operator: &str, ordering: std::cmp::Ordering) -> bool {
    use std::cmp::Ordering::{Equal, Greater, Less};
    match operator {
        "==" => ordering == Equal,
        "!=" => ordering != Equal,
        "<" => ordering == Less,
        "<=" => ordering != Greater,
        ">" => ordering == Greater,
        _ => ordering != Less,
    }
}

/// Rust `as` semantics between numeric types (NUM-04).
fn cast(source: &CTy, value: &CVal, target: &CTy) -> CVal {
    match value {
        CVal::Int(value) => {
            if target.is_float() {
                // 64-bit sources convert from their own width (u64 values
                // above i64::MAX are stored unsigned in the i128).
                let number = match (source, target) {
                    (CTy::U64, CTy::F32) => ((*value as u64) as f32) as f64,
                    (CTy::U64, _) => (*value as u64) as f64,
                    (CTy::I64, CTy::F32) => ((*value as i64) as f32) as f64,
                    (CTy::I64, _) => (*value as i64) as f64,
                    (_, CTy::F32) => (*value as f32) as f64,
                    _ => *value as f64,
                };
                CVal::Float(number)
            } else {
                CVal::Int(wrap(*value, target))
            }
        }
        CVal::Float(value) => match target {
            CTy::F32 => CVal::Float((*value as f32) as f64),
            CTy::F64 => CVal::Float(*value),
            CTy::I8 => CVal::Int(*value as i8 as i128),
            CTy::I16 => CVal::Int(*value as i16 as i128),
            CTy::I32 => CVal::Int(*value as i32 as i128),
            CTy::I64 => CVal::Int(*value as i64 as i128),
            CTy::U8 => CVal::Int(*value as u8 as i128),
            CTy::U16 => CVal::Int(*value as u16 as i128),
            CTy::U32 => CVal::Int(*value as u32 as i128),
            _ => CVal::Int(*value as u64 as i128),
        },
        CVal::Char(ch) if *target == CTy::U32 => CVal::Int(i128::from(*ch as u32)),
        other => other.clone(),
    }
}

fn wrap(value: i128, target: &CTy) -> i128 {
    let bits = target.bits();
    let mask = if bits == 64 {
        u64::MAX as u128
    } else {
        (1u128 << bits) - 1
    };
    let wrapped = (value as u128) & mask;
    if target.is_signed() && wrapped & (1u128 << (bits - 1)) != 0 {
        (wrapped as i128) - (1i128 << bits)
    } else {
        wrapped as i128
    }
}

struct Rewriter<'a, 'b> {
    folder: &'a Folder<'b>,
    module: &'a str,
    scopes: Vec<HashSet<String>>,
    /// Generic parameter names (type and const) of the enclosing items.
    generics: Vec<HashSet<String>>,
    type_parameters: Vec<String>,
    diagnostics: Vec<Diagnostic>,
}

impl Rewriter<'_, '_> {
    fn lookup(&self, name: &str) -> Lookup {
        if self.scopes.iter().any(|scope| scope.contains(name)) {
            return Lookup::NotConst;
        }
        match self
            .folder
            .bindings
            .get(self.module)
            .and_then(|b| b.get(name))
        {
            None => Lookup::NotConst,
            Some(key) => match self.folder.values.get(key) {
                Some(Some(value)) => Lookup::Value(value.clone()),
                _ => Lookup::Failed,
            },
        }
    }

    fn lookup_path(&self, path: &[String]) -> Lookup {
        if let Some(value) = numeric_constant(path) {
            return Lookup::Value(value);
        }
        match path {
            [name] => self.lookup(name),
            _ => match self.folder.member_key(self.module, path) {
                Some(key) if self.folder.decls.contains_key(&key) => {
                    match self.folder.values.get(&key) {
                        Some(Some(value)) => Lookup::Value(value.clone()),
                        _ => Lookup::Failed,
                    }
                }
                _ => Lookup::NotConst,
            },
        }
    }

    fn error(&mut self, category: Category, number: u16, span: Span, message: String) {
        self.diagnostics
            .push(error(category, number, span, message));
    }

    fn enter_types(&mut self, params: &[memobits_syntax::GenericParameter]) {
        self.type_parameters.extend(
            params
                .iter()
                .filter(|p| matches!(p.kind, memobits_syntax::GenericParameterKind::Type))
                .map(|p| p.name.clone()),
        );
    }

    fn module(&mut self, module: &mut Module) {
        for item in &mut module.items {
            self.type_parameters.clear();
            if let ItemKind::Function {
                generic_parameters, ..
            }
            | ItemKind::InherentExtension {
                generic_parameters, ..
            } = &item.kind
            {
                self.enter_types(generic_parameters);
            }
            match &mut item.kind {
                ItemKind::Function {
                    generic_parameters,
                    bounds,
                    parameters,
                    result,
                    body,
                    default_result,
                    ..
                } => {
                    let names: HashSet<String> =
                        generic_parameters.iter().map(|p| p.name.clone()).collect();
                    self.generics.push(names.clone());
                    for bound in bounds {
                        self.ty(&mut bound.interface);
                    }
                    for parameter in parameters.iter_mut() {
                        self.ty(&mut parameter.ty);
                        if let Some(default) = &mut parameter.default {
                            self.expr(default);
                        }
                    }
                    if let Some(result) = result {
                        self.ty(result);
                    }
                    let mut scope = names;
                    scope.extend(parameters.iter().map(|p| p.name.clone()));
                    self.scopes.push(scope);
                    if let Some(default) = default_result {
                        self.expr(default);
                    }
                    self.block(body);
                    self.scopes.pop();
                    self.generics.pop();
                }
                ItemKind::Type {
                    generic_parameters,
                    bounds,
                    definition,
                    base,
                    ..
                } => {
                    self.generics
                        .push(generic_parameters.iter().map(|p| p.name.clone()).collect());
                    for bound in bounds {
                        self.ty(&mut bound.interface);
                    }
                    if let Some(base) = base {
                        self.ty(base);
                    }
                    match definition {
                        TypeDefinition::Alias(ty) => self.ty(ty),
                        TypeDefinition::Bodyless => {}
                        TypeDefinition::Struct(fields) => {
                            for field in fields {
                                self.ty(&mut field.ty);
                            }
                        }
                        TypeDefinition::Enum(variants) => {
                            for variant in variants {
                                for payload in &mut variant.payload {
                                    self.ty(payload);
                                }
                            }
                        }
                    }
                    self.generics.pop();
                }
                ItemKind::Interface { methods, .. } => self.methods(methods, &HashSet::new()),
                ItemKind::Extension {
                    target,
                    interface,
                    associated_types,
                    methods,
                    ..
                } => {
                    self.ty(target);
                    self.ty(interface);
                    for binding in associated_types {
                        if let Some(ty) = &mut binding.ty {
                            self.ty(ty);
                        }
                    }
                    self.methods(methods, &HashSet::new());
                }
                ItemKind::InherentExtension {
                    target,
                    generic_parameters,
                    methods,
                    ..
                } => {
                    let names: HashSet<String> =
                        generic_parameters.iter().map(|p| p.name.clone()).collect();
                    self.generics.push(names.clone());
                    self.ty(target);
                    self.methods(methods, &names);
                    self.generics.pop();
                }
                ItemKind::Use { .. } | ItemKind::Const { .. } => {}
            }
        }
    }

    fn methods(&mut self, methods: &mut [InterfaceMethod], generics: &HashSet<String>) {
        for method in methods {
            let outer = self.type_parameters.len();
            self.enter_types(&method.generic_parameters);
            let own: HashSet<String> = method
                .generic_parameters
                .iter()
                .map(|p| p.name.clone())
                .collect();
            self.generics.push(own.clone());
            for bound in &mut method.bounds {
                self.ty(&mut bound.interface);
            }
            for parameter in &mut method.parameters {
                self.ty(&mut parameter.ty);
            }
            if let Some(result) = &mut method.result {
                self.ty(result);
            }
            if let Some(body) = &mut method.body {
                let mut scope = generics.clone();
                scope.extend(own);
                scope.insert("self".to_owned());
                scope.extend(method.parameters.iter().map(|p| p.name.clone()));
                self.scopes.push(scope);
                if let Some(default) = &mut method.default_result {
                    self.expr(default);
                }
                self.block(body);
                self.scopes.pop();
            }
            self.generics.pop();
            self.type_parameters.truncate(outer);
        }
    }

    fn shadowed_by_generic(&self, name: &str) -> bool {
        self.generics.iter().any(|names| names.contains(name))
    }

    /// Replace constants used as array lengths or const arguments.
    fn ty(&mut self, ty: &mut Type) {
        let span = ty.span;
        for argument in &mut ty.arguments {
            let name = match argument {
                TypeArgument::Const(name) => Some(name.clone()),
                TypeArgument::Type(inner)
                    if inner.path.len() == 1 && inner.arguments.is_empty() =>
                {
                    Some(inner.path[0].clone())
                }
                _ => None,
            };
            if let Some(name) = name {
                if !self.shadowed_by_generic(&name) {
                    match self.lookup(&name) {
                        Lookup::Value((CTy::U32, CVal::Int(value))) => {
                            *argument = TypeArgument::Integer(memobits_syntax::IntegerLiteral {
                                span,
                                raw: value.to_string(),
                            });
                            continue;
                        }
                        Lookup::Value((found, _)) => {
                            self.error(
                                Category::Type,
                                17,
                                span,
                                format!(
                                    "const `{name}` is {}; an array length or const argument must be a u32 constant",
                                    found.name()
                                ),
                            );
                            continue;
                        }
                        Lookup::Failed | Lookup::NotConst => {}
                    }
                }
            }
            match argument {
                TypeArgument::Type(inner)
                | TypeArgument::Reference {
                    referent: inner, ..
                } => self.ty(inner),
                TypeArgument::TupleField { ty, .. } => self.ty(ty),
                TypeArgument::Const(_) | TypeArgument::Integer(_) => {}
            }
        }
    }

    fn type_arguments(&mut self, span: Span, arguments: &mut Vec<TypeArgument>) {
        let mut wrapper = Type {
            span,
            path: Vec::new(),
            arguments: std::mem::take(arguments),
        };
        self.ty(&mut wrapper);
        *arguments = wrapper.arguments;
    }

    fn block(&mut self, block: &mut Block) {
        self.scopes.push(HashSet::new());
        for statement in &mut block.statements {
            match &mut statement.kind {
                StatementKind::Binding {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    if let Some(annotation) = annotation {
                        self.ty(annotation);
                    }
                    self.expr(value);
                    self.scopes.last_mut().unwrap().insert(name.clone());
                }
                StatementKind::Destructure { fields, value, .. } => {
                    self.expr(value);
                    for field in fields {
                        self.scopes
                            .last_mut()
                            .unwrap()
                            .insert(field.binding.clone());
                    }
                }
                StatementKind::TupleDestructure {
                    elements, value, ..
                } => {
                    self.expr(value);
                    for element in elements.iter() {
                        self.bind_tuple(element);
                    }
                }
                StatementKind::Assign { target, value, .. } => {
                    self.assignment_target(target);
                    self.expr(value);
                }
                StatementKind::Expression(value) | StatementKind::Return(Some(value)) => {
                    self.expr(value)
                }
                StatementKind::Return(None)
                | StatementKind::Break(_)
                | StatementKind::Continue(_) => {}
                StatementKind::Loop(body) | StatementKind::MultipleAssign(body) => self.block(body),
                StatementKind::LoopIf { condition, body } => {
                    self.expr(condition);
                    self.block(body);
                }
                StatementKind::ForEach {
                    binding,
                    index,
                    items,
                    step,
                    body,
                    ..
                } => {
                    self.expr(items);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    self.scopes.push(HashSet::from([binding.clone()]));
                    if let Some((name, _)) = index {
                        self.scopes.last_mut().unwrap().insert(name.clone());
                    }
                    self.block(body);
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
                    self.expr(start);
                    self.expr(end);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    self.scopes.push(HashSet::from([binding.clone()]));
                    self.block(body);
                    self.scopes.pop();
                }
            }
        }
        if let Some(tail) = &mut block.tail {
            self.expr(tail);
        }
        self.scopes.pop();
    }

    fn bind_tuple(&mut self, element: &TupleBinding) {
        if let Some(nested) = &element.nested {
            for element in nested {
                self.bind_tuple(element);
            }
        } else if element.binding != "_" {
            self.scopes
                .last_mut()
                .unwrap()
                .insert(element.binding.clone());
        }
    }

    fn assignment_target(&mut self, target: &mut Expr) {
        let mut root = &*target;
        while let ExprKind::Index { base, .. } | ExprKind::Field { base, .. } = &root.kind {
            root = base;
        }
        if let ExprKind::Path(path) = &root.kind {
            if matches!(self.lookup_path(path), Lookup::Value(_) | Lookup::Failed) {
                let span = root.span;
                self.error(
                    Category::Type,
                    4,
                    span,
                    format!("cannot assign to constant '{}'", path.join("::")),
                );
                return;
            }
        }
        self.expr(target);
    }

    /// Binds the names of a match pattern and turns a name that is a visible
    /// constant into a constant pattern (a local never shadows a constant in
    /// a pattern; a variant of the matched enum is told apart by the checker).
    fn pattern(&mut self, pattern: &mut Pattern) {
        let name_path = match &pattern.kind {
            PatternKind::Binding(name) => Some(vec![name.clone()]),
            PatternKind::Variant { path, slots } if path.len() > 1 && slots.is_empty() => {
                Some(path.clone())
            }
            _ => None,
        };
        if let Some(path) = name_path {
            let found = match path.as_slice() {
                [name] => self.pattern_lookup(name),
                _ => self.lookup_path(&path),
            };
            if let Lookup::Value(constant) = found {
                let span = pattern.span;
                if matches!(constant.0, CTy::Array(..)) {
                    self.error(
                        Category::Type,
                        17,
                        span,
                        format!(
                            "const array `{}` cannot be used as a match pattern",
                            path.join("::")
                        ),
                    );
                    return;
                }
                let mut value = Expr {
                    span,
                    kind: ExprKind::Bool(false),
                };
                self.inline(&mut value, constant);
                pattern.kind = PatternKind::Constant {
                    path,
                    value: Box::new(value),
                };
                return;
            }
        }
        match &mut pattern.kind {
            PatternKind::Wildcard | PatternKind::Literal(_) | PatternKind::Constant { .. } => {}
            PatternKind::Binding(name) => {
                self.scopes.last_mut().unwrap().insert(name.clone());
            }
            PatternKind::At { binding, pattern } => {
                self.scopes.last_mut().unwrap().insert(binding.clone());
                self.pattern(pattern);
            }
            PatternKind::Range { start, end, .. } => {
                self.expr(start);
                self.expr(end);
            }
            PatternKind::Variant { path, slots } => {
                // The names a `try ... else name` handler binds are never
                // constants.
                if path
                    .first()
                    .is_some_and(|marker| marker.starts_with("$try"))
                {
                    for slot in slots.iter() {
                        if let PatternKind::Binding(name) = &slot.kind {
                            self.scopes.last_mut().unwrap().insert(name.clone());
                        }
                    }
                    return;
                }
                for slot in slots {
                    self.pattern(slot);
                }
            }
            PatternKind::Struct { fields, .. } => {
                for field in fields {
                    self.pattern(&mut field.pattern);
                }
            }
            PatternKind::Tuple(elements) | PatternKind::Or(elements) => {
                for element in elements {
                    self.pattern(element);
                }
            }
        }
    }

    /// A single name in a pattern: the module's constant of that name, if any.
    fn pattern_lookup(&self, name: &str) -> Lookup {
        match self
            .folder
            .bindings
            .get(self.module)
            .and_then(|b| b.get(name))
        {
            None => Lookup::NotConst,
            Some(key) => match self.folder.values.get(key) {
                Some(Some(value)) => Lookup::Value(value.clone()),
                _ => Lookup::Failed,
            },
        }
    }

    fn default_value_expr(&self, span: Span, ty: &CTy) -> Expr {
        let kind = match ty {
            CTy::I8 | CTy::I16 | CTy::I32 | CTy::I64 | CTy::U8 | CTy::U16 | CTy::U32 | CTy::U64 => {
                ExprKind::TypedNumber {
                    raw: "0".to_owned(),
                    ty: Type {
                        span,
                        path: vec![ty.name()],
                        arguments: Vec::new(),
                    },
                }
            }
            CTy::F32 | CTy::F64 => ExprKind::TypedNumber {
                raw: "0.0".to_owned(),
                ty: Type {
                    span,
                    path: vec![ty.name()],
                    arguments: Vec::new(),
                },
            },
            CTy::Bool => ExprKind::Bool(false),
            CTy::Char => ExprKind::CharLiteral('\0'),
            CTy::Str => ExprKind::StringLiteral(String::new()),
            CTy::Nominal(_) => unreachable!("constant arrays only contain scalars"),
            CTy::Array(elem_ty, len) => ExprKind::RepeatArray {
                value: Box::new(self.default_value_expr(span, elem_ty)),
                count: memobits_syntax::IntegerLiteral {
                    span,
                    raw: len.to_string(),
                },
            },
        };
        Expr { span, kind }
    }

    fn inline_value(&self, span: Span, ty: &CTy, val: &CVal) -> Expr {
        let kind = match (ty, val) {
            (CTy::Nominal(key), value) => self.aggregate_expr(span, key, value),
            (ty, CVal::Int(value)) => ExprKind::TypedNumber {
                raw: value.to_string(),
                ty: Type {
                    span,
                    path: vec![ty.name()],
                    arguments: Vec::new(),
                },
            },
            (ty, CVal::Float(value)) => ExprKind::TypedNumber {
                raw: format!("{value:?}"),
                ty: Type {
                    span,
                    path: vec![ty.name()],
                    arguments: Vec::new(),
                },
            },
            (_, CVal::Bool(value)) => ExprKind::Bool(*value),
            (_, CVal::Char(value)) => ExprKind::CharLiteral(*value),
            (_, CVal::Str(text)) => ExprKind::StringLiteral(text.clone()),
            (CTy::Array(elem_ty, len), CVal::Array(elements)) => {
                if elements.is_empty() {
                    ExprKind::RepeatArray {
                        value: Box::new(self.default_value_expr(span, elem_ty)),
                        count: memobits_syntax::IntegerLiteral {
                            span,
                            raw: "0".to_owned(),
                        },
                    }
                } else if elements.len() > 1
                    && elements
                        .iter()
                        .all(|item| same_const_value(item, &elements[0]))
                {
                    ExprKind::RepeatArray {
                        value: Box::new(self.inline_value(span, elem_ty, &elements[0])),
                        count: memobits_syntax::IntegerLiteral {
                            span,
                            raw: len.to_string(),
                        },
                    }
                } else {
                    ExprKind::Array(
                        elements
                            .iter()
                            .map(|item| self.inline_value(span, elem_ty, item))
                            .collect(),
                    )
                }
            }
            _ => unreachable!("mismatched const type and value"),
        };
        Expr { span, kind }
    }

    fn inline(&mut self, expr: &mut Expr, constant: Const) {
        let span = expr.span;
        let inlined = self.inline_value(span, &constant.0, &constant.1);
        *expr = if matches!(constant.0, CTy::Array(..)) {
            Expr {
                span,
                kind: ExprKind::ConstArray(Box::new(inlined)),
            }
        } else {
            inlined
        };
    }

    fn exprs(&mut self, expressions: &mut [Expr]) {
        for expression in expressions {
            self.expr(expression);
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Path(path) => {
                if path.len() >= 3 && self.type_parameters.contains(&path[0]) {
                    let mut projection = vec![memobits_syntax::BOUND_CONSTANT.to_owned()];
                    projection.append(path);
                    expr.kind = ExprKind::Call {
                        callee: Box::new(Expr {
                            span: expr.span,
                            kind: ExprKind::Path(projection),
                        }),
                        arguments: vec![],
                        type_arguments: vec![],
                        argument_names: vec![],
                        argument_order: vec![],
                        interface: None,
                    };
                } else if let Lookup::Value(constant) = self.lookup_path(path) {
                    self.inline(expr, constant);
                }
            }
            ExprKind::Interpolation(parts) => {
                let mut merged: Vec<InterpolationPart> = Vec::new();
                let mut changed = false;
                for part in std::mem::take(parts) {
                    let (value, format) = match &part {
                        InterpolationPart::Text(_) => (None, None),
                        InterpolationPart::Value(value) => (Some(value), None),
                        InterpolationPart::FormattedValue(value, format) => {
                            (Some(value), Some(*format))
                        }
                    };
                    let mut rejected_array = false;
                    let (text, numeric) = if let InterpolationPart::Text(text) = &part {
                        (Some(text.clone()), false)
                    } else if let Some(Expr {
                        kind: ExprKind::Path(path),
                        span: value_span,
                    }) = value
                    {
                        match self.lookup_path(path) {
                            Lookup::Value((ty @ CTy::Array(..), _)) => {
                                self.error(
                                    Category::Type,
                                    17,
                                    *value_span,
                                    format!(
                                        "cannot interpolate a value of type '{}'; string interpolation supports integers, floats, bool, char and string",
                                        ty.name()
                                    ),
                                );
                                rejected_array = true;
                                (None, false)
                            }
                            Lookup::Value((_, CVal::Int(v)))
                                if format.is_some_and(|format| {
                                    format.radix != InterpolationRadix::Decimal
                                }) =>
                            {
                                let format = format.expect("non-decimal format exists");
                                (Some(format_integer(v, format.radix, format.prefix)), true)
                            }
                            Lookup::Value(_)
                                if format.is_some_and(|format| {
                                    format.radix != InterpolationRadix::Decimal
                                }) =>
                            {
                                (None, true)
                            }
                            Lookup::Value((_, CVal::Int(v))) => (Some(v.to_string()), true),
                            Lookup::Value((_, CVal::Bool(v))) => (Some(v.to_string()), false),
                            Lookup::Value((_, CVal::Char(v))) => (Some(v.to_string()), false),
                            Lookup::Value((_, CVal::Str(v))) => (Some(v), false),
                            // Rust's `Display`, the exact text the guest formatter produces.
                            Lookup::Value((CTy::F32, CVal::Float(v))) => {
                                (Some(format_float(v as f32, format)), true)
                            }
                            Lookup::Value((_, CVal::Float(v))) => {
                                (Some(format_float(v, format)), true)
                            }
                            _ => (None, false),
                        }
                    } else {
                        (None, false)
                    };
                    if rejected_array {
                        changed = true;
                        continue;
                    }
                    let text = text.map(|text| {
                        format.map_or(text.clone(), |format| {
                            pad_interpolation(&text, format, numeric)
                        })
                    });
                    match (text, part) {
                        (
                            Some(text),
                            InterpolationPart::Value(_) | InterpolationPart::FormattedValue(_, _),
                        ) => {
                            changed = true;
                            push_text(&mut merged, &text);
                        }
                        (Some(text), InterpolationPart::Text(_)) => push_text(&mut merged, &text),
                        (None, mut part) => {
                            if let Some(value) = part.value_mut() {
                                self.expr(value);
                            }
                            merged.push(part);
                        }
                    }
                }
                if changed
                    && merged
                        .iter()
                        .all(|p| matches!(p, InterpolationPart::Text(_)))
                {
                    let text: String = merged
                        .iter()
                        .map(|p| match p {
                            InterpolationPart::Text(t) => t.as_str(),
                            InterpolationPart::Value(_)
                            | InterpolationPart::FormattedValue(_, _) => "",
                        })
                        .collect();
                    expr.kind = ExprKind::StringLiteral(text);
                } else {
                    *parts = merged;
                }
            }
            ExprKind::Array(elements) => self.exprs(elements),
            ExprKind::Tuple(elements) => {
                for element in elements {
                    self.expr(&mut element.value);
                }
            }
            ExprKind::RepeatArray { value, count } => {
                self.expr(value);
                if !count.raw.bytes().all(|b| b.is_ascii_digit() || b == b'_') {
                    let name = count.raw.clone();
                    match self.lookup(&name) {
                        Lookup::Value((CTy::U32, CVal::Int(v))) => count.raw = v.to_string(),
                        Lookup::Value((found, _)) => {
                            let span = count.span;
                            self.error(
                                Category::Type,
                                17,
                                span,
                                format!(
                                    "const `{name}` is {}; an array repeat count must be a u32 constant",
                                    found.name()
                                ),
                            );
                        }
                        Lookup::Failed => {}
                        // A generic parameter in scope is read per specialization.
                        Lookup::NotConst if self.shadowed_by_generic(&name) => {}
                        Lookup::NotConst => {
                            let span = count.span;
                            self.error(
                                Category::Name,
                                1,
                                span,
                                format!("unknown constant '{name}' in an array repeat count"),
                            );
                        }
                    }
                }
            }
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Unary { operand, .. } => self.expr(operand),
            ExprKind::Propagate(inner) => self.expr(inner),
            ExprKind::Cast { value, target } => {
                self.expr(value);
                self.ty(target);
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Call {
                callee,
                type_arguments,
                arguments,
                interface,
                ..
            } => {
                self.expr(callee);
                self.exprs(arguments);
                self.type_arguments(expr.span, type_arguments);
                if let Some(interface) = interface {
                    self.ty(interface);
                }
            }
            ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => self.expr(base),
            ExprKind::Struct {
                type_arguments,
                fields,
                ..
            } => {
                let span = expr.span;
                self.type_arguments(span, type_arguments);
                for field in fields {
                    self.expr(&mut field.value);
                }
            }
            ExprKind::Block(block) => self.block(block),
            ExprKind::Function(function) => {
                for parameter in &mut function.parameters {
                    if let Some(ty) = &mut parameter.ty {
                        self.ty(ty);
                    }
                }
                if let Some(result) = &mut function.result {
                    self.ty(result);
                }
                self.scopes.push(
                    function
                        .parameters
                        .iter()
                        .map(|parameter| parameter.name.clone())
                        .collect(),
                );
                if let Some(default) = &mut function.default_result {
                    self.expr(default);
                }
                self.block(&mut function.body);
                self.scopes.pop();
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr(condition);
                self.block(then_branch);
                if let Some(other) = else_branch {
                    self.expr(other);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scopes.push(HashSet::new());
                    self.pattern(&mut arm.pattern);
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                    self.scopes.pop();
                }
            }
            ExprKind::Number(_)
            | ExprKind::TypedNumber { .. }
            | ExprKind::ConstArray(_)
            | ExprKind::EmbeddedBytes(_)
            | ExprKind::StringLiteral(_)
            | ExprKind::CharLiteral(_)
            | ExprKind::Bool(_) => {}
        }
    }
}

fn push_text(parts: &mut Vec<InterpolationPart>, text: &str) {
    if text.is_empty() {
        return;
    }
    if let Some(InterpolationPart::Text(last)) = parts.last_mut() {
        last.push_str(text);
    } else {
        parts.push(InterpolationPart::Text(text.to_owned()));
    }
}

fn pad_interpolation(text: &str, format: InterpolationFormat, numeric: bool) -> String {
    let padding = usize::from(format.width).saturating_sub(text.len());
    if padding == 0 {
        return text.to_owned();
    }
    if numeric && format.fill == b'0' && format.alignment == InterpolationAlignment::Right {
        let sign_len = usize::from(text.starts_with('-'));
        let prefix = text.as_bytes()[sign_len..]
            .get(..2)
            .filter(|prefix| matches!(*prefix, b"0b" | b"0o" | b"0x"))
            .map_or(0, |_| 2);
        let split = sign_len + prefix;
        let mut result = String::with_capacity(usize::from(format.width));
        result.push_str(&text[..split]);
        result.extend(std::iter::repeat_n('0', padding));
        result.push_str(&text[split..]);
        return result;
    }
    let (left, right) = match format.alignment {
        InterpolationAlignment::Left => (0, padding),
        InterpolationAlignment::Right => (padding, 0),
        InterpolationAlignment::Center => (padding / 2, padding - padding / 2),
    };
    let fill = format.fill as char;
    let mut result = String::with_capacity(text.len() + padding);
    result.extend(std::iter::repeat_n(fill, left));
    result.push_str(text);
    result.extend(std::iter::repeat_n(fill, right));
    result
}

fn format_integer(value: i128, radix: InterpolationRadix, with_prefix: bool) -> String {
    let (base, negative) = match radix {
        InterpolationRadix::Decimal => return value.to_string(),
        InterpolationRadix::Binary => (2, value < 0),
        InterpolationRadix::Octal => (8, value < 0),
        InterpolationRadix::HexLower => (16, value < 0),
        InterpolationRadix::HexUpper => (16, value < 0),
    };
    let digits = match base {
        2 => format!("{:b}", value.unsigned_abs()),
        8 => format!("{:o}", value.unsigned_abs()),
        _ if radix == InterpolationRadix::HexUpper => format!("{:X}", value.unsigned_abs()),
        _ => format!("{:x}", value.unsigned_abs()),
    };
    let prefix = if with_prefix {
        match radix {
            InterpolationRadix::Binary => "0b",
            InterpolationRadix::Octal => "0o",
            InterpolationRadix::HexLower | InterpolationRadix::HexUpper => "0x",
            InterpolationRadix::Decimal => "",
        }
    } else {
        ""
    };
    format!("{}{prefix}{digits}", if negative { "-" } else { "" })
}

fn format_float(value: impl std::fmt::Display, format: Option<InterpolationFormat>) -> String {
    match format.and_then(|format| format.precision) {
        Some(precision) => format!("{value:.precision$}", precision = usize::from(precision)),
        None => format!("{value}"),
    }
}
