//! Lower a successfully checked standalone primitive module to control-flow IR.
use std::collections::{BTreeSet, HashMap, HashSet};

use memobits_core::string::StringMethod as StrOp;
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_ir::{
    Access, ArrayInit, BinaryOp, Block as IrBlock, BlockId, CanonicalFunction, CanonicalType,
    Constant, Edge, EntryOutcome, FieldDef, Function, Instruction, InstructionKind, LoanId, Local,
    LocalId, LocalKind, Operand, Primitive, Program, Source, StringSearchMode, Terminator,
    TerminatorKind, Type, TypeDef, TypeDefKind, UnaryOp, UseMode, ValueId, VariantDef,
};
use memobits_project::{HostValueType, Project};
use memobits_resolve::Resolution;
use memobits_syntax::{
    Block, Expr, ExprKind, FieldPattern, ItemKind, MatchArm, Module, Statement, StatementKind,
    TupleBinding,
};

mod arrays;
mod calls;
mod interpolation;
mod ranges;
use interpolation::TakeFunctions;
mod operations;
mod patterns;
mod recovery;
mod reuse;
use operations::{binary_op, primitive_type, unary_op};
pub use reuse::{
    check_body_edits, independent_registrations, relower_body_edits, relower_independent_bodies,
    relower_independent_edits, relower_local_changes, relower_shifted_local,
    relower_trusted_bodies, relower_trusted_owned_bodies, shifted_local_eligible, BodyCache,
    BodyEdit, TypeOrigins,
};

fn struct_field_index(definition: &TypeFact, name: &str) -> Option<usize> {
    definition
        .fields
        .iter()
        .position(|field| field.name == name)
        .or_else(|| {
            (definition.module == "\0tuple")
                .then(|| name.parse::<usize>().ok())
                .flatten()
                .filter(|index| *index < definition.fields.len())
        })
}

use crate::types::{
    check_resolved_for_diagnostics, check_resolved_mode, check_typed_module, BuiltinMethod,
    CheckMode, ExprId, FunctionFacts, MatchFact, MatchPattern, PathTarget, PatternLiteral,
    SelectedCall, TypeFact, TypedModule, VariantUse,
};

/// The anonymous functions of one program. A parent's lowering lowers each
/// anonymous function it contains and parks the result here; the program
/// loop moves it into its own function slot afterwards.
struct AnonymousFunctions<'a> {
    facts: HashMap<memobits_ir::FunctionId, &'a FunctionFacts>,
    lowered: std::cell::RefCell<HashMap<u32, Function>>,
}

impl<'a> AnonymousFunctions<'a> {
    fn new(functions: &'a [FunctionFacts]) -> Self {
        Self {
            facts: functions
                .iter()
                .filter(|fact| fact.anonymous.is_some())
                .map(|fact| (fact.id, fact))
                .collect(),
            lowered: std::cell::RefCell::new(HashMap::new()),
        }
    }
}

/// IR type definitions for the checked structs. `module_path` names the module
/// of a standalone definition (whose fact module is empty).
fn program_types(
    structs: &[TypeFact],
    package_of: impl Fn(&str) -> String,
    module_of: impl Fn(&str) -> Vec<String>,
) -> Vec<TypeDef> {
    structs
        .iter()
        .map(|definition| TypeDef {
            path: CanonicalType {
                package: package_of(&definition.module),
                module: if matches!(
                    definition.module.as_str(),
                    "\0tuple" | "\0record" | "\0anonymous-enum" | "__prelude"
                ) {
                    vec![definition.module.clone()]
                } else {
                    module_of(&definition.module)
                },
                name: definition.name.clone(),
            },
            span: definition.span,
            error_ancestry: definition.error_ancestry,
            entry_outcome: definition.entry_outcome,
            kind: if definition.is_enum {
                TypeDefKind::Enum {
                    variants: definition
                        .variants
                        .iter()
                        .map(|variant| VariantDef {
                            name: variant.name.clone(),
                            payload: variant.payload.clone(),
                        })
                        .collect(),
                }
            } else {
                TypeDefKind::Struct {
                    fields: definition
                        .fields
                        .iter()
                        .map(|field| FieldDef {
                            name: field.name.clone(),
                            public: field.public,
                            ty: field.ty.clone(),
                        })
                        .collect(),
                }
            },
        })
        .collect()
}
fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Type, 18).expect("static TE code"),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}

/// Lower a checked standalone module to validated typed IR.
///
/// `package` and `module_path` name the definitions in the resulting program.
/// Type and control-flow errors are returned as diagnostics. Ownership is checked
/// separately with `memobits_ownership::check_moves`.
pub fn lower_module(
    module: &Module,
    package: &str,
    module_path: &[String],
) -> Result<Program, Vec<Diagnostic>> {
    let expanded = memobits_resolve::expand_field_defaults(module)?;
    let module = expanded.as_ref();
    let facts = check_typed_module(module)?;
    let constant_errors = crate::constants::check_module(module, &facts.functions);
    if !constant_errors.is_empty() {
        return Err(constant_errors);
    }
    let mut diagnostics = Vec::new();
    if package.is_empty() || module_path.is_empty() || module_path.iter().any(String::is_empty) {
        let span = module.items.first().map(|i| i.span).unwrap_or(Span {
            source: memobits_diagnostics::SourceId(0),
            start: 0,
            end: 0,
        });
        diagnostics.push(error(span, "package and module path must be nonempty"));
        return Err(diagnostics);
    }
    let interpolations = interpolation::Interpolations::new(facts.functions.len());
    interpolations.borrow_mut().enter(package, module_path);
    let anonymous = AnonymousFunctions::new(&facts.functions);
    let mut functions = Vec::new();
    for (item, fact) in module
        .items
        .iter()
        .filter(|i| matches!(i.kind, ItemKind::Function { .. }))
        .zip(&facts.functions)
    {
        let ItemKind::Function {
            name,
            body,
            parameters,
            default_result,
            ..
        } = &item.kind
        else {
            unreachable!()
        };
        let function = Function {
            path: CanonicalFunction {
                package: package.into(),
                module: module_path.to_vec(),
                name: name.clone(),
            },
            span: item.span,
            signature: fact.signature.clone(),
            parameter_locals: fact
                .locals
                .iter()
                .take(parameters.len())
                .map(|l| l.id)
                .collect(),
            locals: fact
                .locals
                .iter()
                .map(|l| Local {
                    name: l.name.clone(),
                    ty: l.ty.clone(),
                    mutable: l.mutable,
                    kind: LocalKind::Ordinary,
                    span: l.span,
                })
                .collect(),
            values: Vec::new(),
            blocks: vec![IrBlock {
                parameters: Vec::new(),
                instructions: Vec::new(),
                terminator: Terminator {
                    span: None,
                    kind: TerminatorKind::Unreachable,
                },
            }],
            entry: BlockId(0),
        };
        let mut builder = Builder::new(
            function,
            fact,
            &facts.types,
            interpolations.clone(),
            &anonymous,
        );
        builder.default_result = default_result.as_ref();
        builder.lower_body(body);
        functions.push(builder.function);
    }
    for fact in facts
        .functions
        .iter()
        .filter(|fact| fact.anonymous.is_some())
    {
        let Some(function) = anonymous.lowered.borrow_mut().remove(&fact.id.0) else {
            return Err(vec![error(
                fact.span,
                "anonymous function was not lowered with its enclosing function",
            )]);
        };
        functions.push(function);
    }
    functions.extend(interpolations.take_functions());
    let program = Program {
        functions,
        types: program_types(
            &facts.types,
            |_| package.to_owned(),
            |_| module_path.to_vec(),
        ),
    };
    if let Err(errors) = program.validate() {
        for failure in errors {
            let span = failure
                .function
                .and_then(|id| program.functions.get(id.0 as usize))
                .map_or_else(
                    || {
                        module.items.first().map(|i| i.span).unwrap_or(Span {
                            source: memobits_diagnostics::SourceId(0),
                            start: 0,
                            end: 0,
                        })
                    },
                    |f| f.span,
                );
            diagnostics.push(error(
                span,
                format!("IR lowering failed validation: {}", failure.message),
            ));
        }
    }
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

/// Lower all modules retained by a successful target-rooted resolution.
/// Function IDs follow the sorted module and source function order used by the
/// typed facts, so calls preserve canonical identity across module boundaries.
pub fn lower_resolved(
    project: &Project,
    resolution: &Resolution,
) -> Result<Program, Vec<Diagnostic>> {
    let typed = check_resolved_mode(project, resolution, CheckMode::Execution)?;
    lower_checked_project(
        project,
        resolution,
        typed,
        &Default::default(),
        HashMap::new(),
    )
}

/// Collect additional diagnostics from validated IR after errors in supported
/// function or method bodies. The diagnostic program is never returned for
/// execution; a fully valid program follows ordinary lowering unchanged.
pub fn lower_resolved_for_check(
    project: &Project,
    resolution: &Resolution,
    analyze: impl FnOnce(&Program) -> Vec<Diagnostic>,
) -> Result<Program, Vec<Diagnostic>> {
    let (typed, mut diagnostics) = check_resolved_for_diagnostics(project, resolution);
    let typed = typed?;
    if diagnostics.is_empty() {
        return lower_checked_project(
            project,
            resolution,
            typed,
            &Default::default(),
            HashMap::new(),
        );
    }

    // Skip the declarations each error affects and everything that depends
    // on them; see `recovery`. Errors that cannot be attributed to a source
    // declaration keep the phase gate.
    let mut typed = typed;
    let Some(mut skipped) = recovery::poisoned_functions(resolution, &mut typed, &diagnostics)
    else {
        return Err(diagnostics);
    };

    // A body that still fails to lower or validate is skipped as well, and
    // its errors are not reported: they can be consequences of the original
    // errors. Ownership analysis only runs on a program that validated.
    // Every retry skips at least one more function or stops. Validation
    // reports all failing functions at once, so one retry usually suffices;
    // the bound limits whole-program lowerings when early lowering checks
    // reveal failures one at a time. Running out reports no ownership
    // diagnostics, which is the previous phase-gated behavior.
    const LOWERING_ATTEMPTS: usize = 4;
    for _ in 0..LOWERING_ATTEMPTS {
        // Closure bodies are lowered with their enclosing function. When that
        // function is unavailable, preserve every nested closure's ID with an
        // unreachable placeholder as well.
        loop {
            let before = skipped.len();
            for fact in &typed.functions {
                if fact
                    .anonymous
                    .as_ref()
                    .is_some_and(|anonymous| skipped.contains(&anonymous.parent))
                {
                    skipped.insert(fact.id);
                }
            }
            if skipped.len() == before {
                break;
            }
        }
        let failures = match lower_checked_project(
            project,
            resolution,
            typed.clone(),
            &skipped,
            HashMap::new(),
        ) {
            Ok(program) => {
                diagnostics.extend(analyze(&program));
                break;
            }
            Err(failures) => failures,
        };
        let before = skipped.len();
        for span in failures.iter().filter_map(|failure| failure.span) {
            skipped.extend(
                typed
                    .functions
                    .iter()
                    .filter(|fact| {
                        fact.anonymous.is_none()
                            && fact.span.source == span.source
                            && fact.span.start <= span.start
                            && span.end <= fact.span.end
                    })
                    .map(|fact| fact.id),
            );
        }
        if skipped.len() == before {
            break;
        }
    }
    Err(diagnostics)
}

fn lower_checked_project(
    project: &Project,
    resolution: &Resolution,
    typed: TypedModule,
    skipped: &std::collections::HashSet<memobits_ir::FunctionId>,
    reused: HashMap<memobits_ir::FunctionId, Function>,
) -> Result<Program, Vec<Diagnostic>> {
    memobits_diagnostics::compiler_phase!(Lower);
    let program = assemble_checked_project(project, resolution, typed, skipped, reused)?;
    if let Err(errors) = program.validate() {
        let fallback = program
            .functions
            .first()
            .map(|function| function.span)
            .unwrap_or(Span {
                source: memobits_diagnostics::SourceId(0),
                start: 0,
                end: 0,
            });
        return Err(errors
            .into_iter()
            .map(|failure| {
                error(
                    failure
                        .function
                        .and_then(|id| program.functions.get(id.0 as usize))
                        .map_or(fallback, |f| f.span),
                    format!("IR lowering failed validation: {}", failure.message),
                )
            })
            .collect());
    }
    Ok(program)
}

// An editor revision can perform this validation in its own incremental
// verifier. All other callers must validate before accepting the program.
fn assemble_checked_project(
    project: &Project,
    resolution: &Resolution,
    typed: TypedModule,
    skipped: &std::collections::HashSet<memobits_ir::FunctionId>,
    mut reused: HashMap<memobits_ir::FunctionId, Function>,
) -> Result<Program, Vec<Diagnostic>> {
    for (module_name, source) in &resolution.modules {
        for item in &source.syntax.items {
            let ItemKind::Function {
                external: true,
                name,
                generic_parameters,
                parameters,
                result,
                ..
            } = &item.kind
            else {
                continue;
            };
            if resolution
                .binary_imports
                .contains_key(&format!("{module_name}::{name}"))
            {
                continue;
            }
            let name = memobits_resolve::operation_name(module_name, name);
            let declared = project
                .manifest
                .host
                .as_ref()
                .and_then(|host| host.operation(module_name, name));
            let declared = declared.as_ref();
            let type_matches = |ty: &memobits_syntax::Type, expected: HostValueType| {
                if expected == HostValueType::Bytes {
                    if module_name == memobits_core::host::CONSOLE_PATH
                        && !generic_parameters.is_empty()
                    {
                        return ty.path == ["array"]
                            && matches!(ty.arguments.first(),Some(memobits_syntax::TypeArgument::Type(element)) if element.path==["u8"]);
                    }
                    return ty.path.as_slice() == ["array"]
                        && matches!(
                            ty.arguments.as_slice(),
                            [memobits_syntax::TypeArgument::Type(element), memobits_syntax::TypeArgument::Integer(_) | memobits_syntax::TypeArgument::Const(_)]
                                if element.path.as_slice() == ["u8"]
                                    && element.arguments.is_empty()
                        );
                }
                if expected == HostValueType::OptionString {
                    return ty.path.as_slice() == ["?"]
                        && matches!(
                            ty.arguments.as_slice(),
                            [memobits_syntax::TypeArgument::Type(inner)]
                                if inner.path.as_slice() == ["string"]
                                    && inner.arguments.is_empty()
                        );
                }
                ty.path.as_slice()
                    == [match expected {
                        HostValueType::I32 => "i32",
                        HostValueType::U32 => "u32",
                        HostValueType::I64 => "i64",
                        HostValueType::F32 => "f32",
                        HostValueType::F64 => "f64",
                        HostValueType::String => "string",
                        HostValueType::OptionString
                        | HostValueType::Bytes
                        | HostValueType::Unit => return false,
                    }]
                    && ty.arguments.is_empty()
            };
            let signature_matches = (generic_parameters.is_empty()
                || module_name == memobits_core::host::CONSOLE_PATH
                    && generic_parameters.len() == 1
                    && declared.is_some_and(|import| import.params == [HostValueType::Bytes]))
                && declared.is_some_and(|import| {
                    import.params.len() == parameters.len()
                        && parameters
                            .iter()
                            .zip(&import.params)
                            .all(|(parameter, expected)| {
                                let access_ok = match expected {
                                    HostValueType::Bytes => {
                                        parameter.access
                                            == if import.name == "write_bytes" {
                                                memobits_syntax::Access::Borrow
                                            } else {
                                                memobits_syntax::Access::Share
                                            }
                                    }
                                    HostValueType::String => matches!(
                                        parameter.access,
                                        memobits_syntax::Access::Owned
                                            | memobits_syntax::Access::Borrow
                                    ),
                                    _ => parameter.access == memobits_syntax::Access::Owned,
                                };
                                !parameter.mutable
                                    && access_ok
                                    && type_matches(&parameter.ty, *expected)
                            })
                        && match (result, import.result) {
                            (None, HostValueType::Unit) => true,
                            (Some(result), expected) => type_matches(result, expected),
                            _ => false,
                        }
                });
            if signature_matches
                && declared.is_some_and(|import| import.result == HostValueType::OptionString)
                && !project.manifest.alloc()
            {
                return Err(vec![error(
                    item.span,
                    format!("{name} returns an owned string and is unavailable: the project sets `allocator='fixed'`"),
                )]);
            }
            if memobits_core::host::provider(module_name).is_none()
                || !signature_matches
                || declared.is_none()
            {
                return Err(vec![error(
                    item.span,
                    format!("external function '{name}' does not match the selected host provider"),
                )]);
            }
        }
    }
    let mut facts_by_module = HashMap::<&str, Vec<&FunctionFacts>>::new();
    for fact in &typed.functions {
        if reused.contains_key(&fact.id) {
            continue;
        }
        facts_by_module
            .entry(&fact.source_module)
            .or_default()
            .push(fact);
    }
    let mut constant_errors = Vec::new();
    for (module_name, source) in &resolution.modules {
        let module_facts = facts_by_module
            .get(module_name.as_str())
            .map(Vec::as_slice)
            .unwrap_or_default();
        constant_errors.extend(crate::constants::check_module(
            &source.syntax,
            module_facts.iter().copied(),
        ));
    }
    if !constant_errors.is_empty() {
        return Err(constant_errors);
    }
    let interpolations = interpolation::Interpolations::new(typed.functions.len());
    let anonymous = AnonymousFunctions::new(&typed.functions);
    let mut functions = Vec::with_capacity(typed.functions.len());
    // Ordinary functions arrive in declaration order. Skip non-function
    // items, but always require the complete anchor and keep the original
    // fallback for extensions, specializations and out-of-order facts.
    let mut previous_module = None;
    let mut next_item = 0;
    for fact in &typed.functions {
        if let Some(info) = &fact.anonymous {
            if fact.id.0 as usize != functions.len() {
                return Err(vec![error(
                    fact.span,
                    "typed project function ID differs from canonical program order",
                )]);
            }
            if skipped.contains(&fact.id) {
                let Some(parent) = functions.get(info.parent.0 as usize) else {
                    return Err(vec![error(
                        fact.span,
                        "anonymous function has no enclosing function",
                    )]);
                };
                let parent: &Function = parent;
                let count = fact.signature.parameters.len();
                let locals: Vec<Local> = fact
                    .locals
                    .iter()
                    .take(count)
                    .map(|local| Local {
                        name: local.name.clone(),
                        ty: local.ty.clone(),
                        mutable: local.mutable,
                        kind: LocalKind::Ordinary,
                        span: local.span,
                    })
                    .collect();
                functions.push(Function {
                    path: CanonicalFunction {
                        package: parent.path.package.clone(),
                        module: parent.path.module.clone(),
                        name: format!("{}$anonymous${}", parent.path.name, fact.id.0),
                    },
                    span: fact.span,
                    signature: fact.signature.clone(),
                    parameter_locals: fact
                        .locals
                        .iter()
                        .take(count)
                        .map(|local| local.id)
                        .collect(),
                    locals,
                    values: Vec::new(),
                    blocks: vec![IrBlock {
                        parameters: Vec::new(),
                        instructions: Vec::new(),
                        terminator: Terminator {
                            span: None,
                            kind: TerminatorKind::Unreachable,
                        },
                    }],
                    entry: BlockId(0),
                });
                continue;
            }
            let Some(function) = anonymous.lowered.borrow_mut().remove(&fact.id.0) else {
                return Err(vec![error(
                    fact.span,
                    "anonymous function was not lowered with its enclosing function",
                )]);
            };
            functions.push(function);
            continue;
        }
        if fact.source_module == recovery::UNAVAILABLE_MODULE && skipped.contains(&fact.id) {
            // Diagnostic recovery: a function whose signature failed to check.
            // Every body that could call it is skipped as well.
            if fact.id.0 as usize != functions.len() {
                return Err(vec![error(
                    fact.span,
                    "typed project function ID differs from canonical program order",
                )]);
            }
            functions.push(Function {
                path: CanonicalFunction {
                    package: resolution.package.clone(),
                    module: vec!["$unavailable".to_owned()],
                    name: format!("$unavailable${}", fact.id.0),
                },
                span: fact.span,
                signature: fact.signature.clone(),
                parameter_locals: Vec::new(),
                locals: Vec::new(),
                values: Vec::new(),
                blocks: vec![IrBlock {
                    parameters: Vec::new(),
                    instructions: Vec::new(),
                    terminator: Terminator {
                        span: None,
                        kind: TerminatorKind::Unreachable,
                    },
                }],
                entry: BlockId(0),
            });
            continue;
        }
        let Some(source) = resolution.modules.get(&fact.source_module) else {
            return Err(vec![error(
                fact.span,
                "typed fact refers to an unknown source module",
            )]);
        };
        let module_name = &fact.source_module;
        let canonical_module = module_name
            .strip_prefix(&format!(
                "{}::",
                resolution
                    .module_namespaces
                    .get(module_name)
                    .map(String::as_str)
                    .unwrap_or("")
            ))
            .unwrap_or(module_name);
        let module_path = canonical_module
            .split("::")
            .map(str::to_owned)
            .collect::<Vec<_>>();
        if fact.id.0 as usize != functions.len() {
            return Err(vec![error(
                fact.span,
                "typed project function ID differs from canonical program order",
            )]);
        }
        let matches_fact = |item: &memobits_syntax::Item| {
            item.span == fact.span
                && matches!(&item.kind, ItemKind::Function { name, .. } if *name == fact.source_name)
        };
        let items = &source.syntax.items;
        if previous_module != Some(module_name) {
            previous_module = Some(module_name);
            next_item = 0;
        }
        while items
            .get(next_item)
            .is_some_and(|item| !matches!(item.kind, ItemKind::Function { .. }))
        {
            next_item += 1;
        }
        let source_function = items
            .get(next_item)
            .filter(|item| matches_fact(item))
            .or_else(|| {
                next_item = items.iter().position(matches_fact)?;
                items.get(next_item)
            })
            .and_then(|item| {
                next_item += 1;
                if let ItemKind::Function {
                    external,
                    name,
                    body,
                    parameters,
                    default_result,
                    ..
                } = &item.kind
                {
                    Some((
                        name.as_str(),
                        body,
                        parameters.len(),
                        *external,
                        default_result.as_ref(),
                    ))
                } else {
                    None
                }
            });
        let (ir_name, body, parameter_count, external, default_result) =
            if let Some((name, body, count, external, default_result)) = source_function {
                let ir_name = fact.specialization_key.as_ref().map_or_else(
                    || name.to_owned(),
                    |_| format!("{name}$specialization${}", fact.id.0),
                );
                (ir_name, body, count, external, default_result)
            } else {
                let extension = source.syntax.items.iter().find_map(|item| {
                    let (interface, methods) = match &item.kind {
                        ItemKind::Extension {
                            interface, methods, ..
                        } => (Some(interface), methods),
                        ItemKind::InherentExtension { methods, .. } => (None, methods),
                        _ => return None,
                    };
                    methods
                        .iter()
                        .find(|method| method.span == fact.span && method.name == fact.source_name)
                        .and_then(|method| method.body.as_ref().map(|body| (method, body)))
                        .map(|(method, body)| {
                            let name = interface.map_or_else(
                                || inherent_function_name(item.span.start, &fact.source_name),
                                |interface| {
                                    extension_function_name(
                                        module_name,
                                        item.span.start,
                                        interface,
                                        &fact.source_name,
                                    )
                                },
                            );
                            let name =
                                fact.specialization_key.as_ref().map_or(name.clone(), |_| {
                                    format!("{name}$specialization${}", fact.id.0)
                                });
                            (
                                name,
                                body,
                                methods
                                    .iter()
                                    .find(|m| m.span == fact.span)
                                    .unwrap()
                                    .parameters
                                    .len()
                                    + 1,
                                false,
                                method.default_result.as_ref(),
                            )
                        })
                });
                let Some(extension) = extension else {
                    return Err(vec![error(
                        fact.span,
                        "typed fact has no source function body",
                    )]);
                };
                extension
            };
        let binary_import = external
            .then(|| {
                resolution
                    .binary_imports
                    .get(&format!("{module_name}::{ir_name}"))
            })
            .flatten();
        let (module_path, ir_name) = if let Some(import) = binary_import {
            (
                vec![
                    memobits_ir::HOST_IMPORT_MODULE.to_owned(),
                    import.module.clone(),
                ],
                import.name.clone(),
            )
        } else if external {
            let Some(import) = project.manifest.host.as_ref().and_then(|host| {
                host.operation(
                    module_name,
                    memobits_resolve::operation_name(
                        module_name,
                        ir_name.split("$specialization$").next().unwrap(),
                    ),
                )
            }) else {
                return Err(vec![error(
                    fact.span,
                    format!("external function '{ir_name}' requires a matching host capability"),
                )]);
            };
            if memobits_core::host::provider(module_name).is_none() {
                return Err(vec![error(
                    fact.span,
                    "host imports must originate in a host provider",
                )]);
            }
            (
                vec![
                    memobits_ir::HOST_IMPORT_MODULE.to_owned(),
                    import.module.clone(),
                ],
                import.name.clone(),
            )
        } else {
            (module_path, ir_name)
        };
        let path = CanonicalFunction {
            // A sized console wrapper has a unique IR identity but shares
            // the physical host import with every other buffer width.
            package: if external && fact.specialization_key.is_some() {
                format!(
                    "{}#{}",
                    resolution.package_for_module(module_name),
                    fact.id.0
                )
            } else {
                resolution.package_for_module(module_name).to_owned()
            },
            module: module_path,
            name: ir_name,
        };
        if let Some(mut body) = reused.remove(&fact.id) {
            body.path = path;
            functions.push(body);
            continue;
        }
        let function = Function {
            path,
            span: fact.span,
            signature: fact.signature.clone(),
            parameter_locals: fact
                .locals
                .iter()
                .take(parameter_count)
                .map(|local| local.id)
                .collect(),
            locals: fact
                .locals
                .iter()
                .map(|local| Local {
                    name: local.name.clone(),
                    ty: local.ty.clone(),
                    mutable: local.mutable,
                    kind: LocalKind::Ordinary,
                    span: local.span,
                })
                .collect(),
            values: Vec::new(),
            blocks: vec![IrBlock {
                parameters: Vec::new(),
                instructions: Vec::new(),
                terminator: Terminator {
                    span: None,
                    kind: TerminatorKind::Unreachable,
                },
            }],
            entry: BlockId(0),
        };
        if skipped.contains(&fact.id) {
            // Preserve the canonical ID and signature for calls in valid bodies.
            // The unreachable body contains no instructions from the failed AST.
            let mut function = function;
            function.locals.truncate(parameter_count);
            functions.push(function);
            continue;
        }
        interpolations
            .borrow_mut()
            .enter(&function.path.package, &function.path.module);
        let mut builder = Builder::new(
            function,
            fact,
            &typed.types,
            interpolations.clone(),
            &anonymous,
        );
        if !external {
            builder.default_result = default_result;
            builder.lower_body(body);
        } else {
            builder.set_terminator(BlockId(0), TerminatorKind::Return(None), Some(fact.span));
        }
        functions.push(builder.function);
    }
    functions.extend(interpolations.take_functions());
    let program = Program {
        functions,
        types: program_types(
            &typed.types,
            |module| resolution.package_for_module(module).to_owned(),
            |module| {
                let namespace = resolution
                    .module_namespaces
                    .get(module)
                    .map(String::as_str)
                    .unwrap_or("");
                module
                    .strip_prefix(&format!("{namespace}::"))
                    .unwrap_or(module)
                    .split("::")
                    .map(str::to_owned)
                    .collect()
            },
        ),
    };
    Ok(program)
}

fn consume(mut operand: Operand) -> Operand {
    if !matches!(operand.source, Source::Function(_)) {
        operand.mode = UseMode::Consume;
    }
    operand
}
fn extension_function_name(
    _module: &str,
    declaration_start: usize,
    interface: &memobits_syntax::Type,
    method: &str,
) -> String {
    format!(
        "__extension_{}_{}_{}",
        interface.path.join("_"),
        method,
        declaration_start
    )
}
fn inherent_function_name(declaration_start: usize, method: &str) -> String {
    format!("__inherent_{method}_{declaration_start}")
}
fn read(mut operand: Operand) -> Operand {
    operand.mode = UseMode::Read;
    operand
}
fn op(source: Source, span: Span) -> Operand {
    Operand {
        source,
        mode: UseMode::Read,
        span: Some(span),
    }
}
/// One step of a place: an indexed element (its position already evaluated and
/// captured) or a named field.
enum Projection {
    Index(Operand, bool),
    Field(String),
    FieldSlot(u32),
    /// The value inside a box: element 0 of its one-element list.
    Deref,
}
struct LoopTargets {
    header: BlockId,
    exit: BlockId,
    had_break: bool,
    scope_start: usize,
    iterable_loan: Option<Operand>,
}
struct Builder<'a> {
    interpolations: interpolation::SharedInterpolations,
    anonymous: &'a AnonymousFunctions<'a>,
    function: Function,
    facts: &'a FunctionFacts,
    types: &'a [TypeFact],
    local_ids: HashMap<usize, LocalId>,
    expressions: HashMap<usize, &'a crate::types::ExpressionFact>,
    paths: HashMap<ExprId, PathTarget>,
    variants: HashMap<ExprId, VariantUse>,
    explicit_drops: HashSet<ExprId>,
    explicit_asserts: HashSet<ExprId>,
    enum_equalities: HashSet<ExprId>,
    char_from_u32: HashSet<ExprId>,
    list_with_capacity: HashSet<ExprId>,
    explicit_replaces: HashSet<ExprId>,
    explicit_swaps: HashSet<ExprId>,
    self_field_extractions: HashSet<ExprId>,
    temporary_field_extractions: HashSet<ExprId>,
    temporary_field_unboxes: HashMap<ExprId, Type>,
    temporary_index_extractions: HashSet<ExprId>,
    consuming_self_fields: HashMap<String, LocalId>,
    bodyless_constructors: HashSet<ExprId>,
    contextual_defaults: &'a HashMap<ExprId, crate::types::ContextualDefaults>,
    box_constructors: HashSet<ExprId>,
    explicit_unboxes: HashMap<ExprId, Type>,
    match_unboxes: HashMap<ExprId, Type>,
    /// Box depth of expressions whose type is a `Box` (by node address).
    box_exprs: HashMap<usize, u32>,
    box_coercions: HashMap<usize, u32>,
    selected_calls: HashMap<ExprId, &'a SelectedCall>,
    selected_operators: HashMap<ExprId, &'a SelectedCall>,
    negated_operators: HashSet<ExprId>,
    selected_assignments: HashMap<ExprId, &'a SelectedCall>,
    matches: HashMap<ExprId, &'a MatchFact>,
    tuple_projections: HashMap<usize, u32>,
    tuple_initializers: HashMap<usize, Vec<u32>>,
    optional_chains: HashMap<ExprId, bool>,
    current: Option<BlockId>,
    owned_locals: Vec<LocalId>,
    loops: Vec<LoopTargets>,
    next_loan: u32,
    /// When set, the next `if`/`match` expression delivers each branch value
    /// into this hidden owner local instead of joining it as a block
    /// argument (heap values cannot cross a join). Taken on entry.
    value_sink: Option<(LocalId, Type)>,
    /// Values produced by `Load`: read-only provenance that must be copied
    /// before it can be used as an owned value.
    loaded: HashSet<u32>,
    default_result: Option<&'a Expr>,
}

fn index_local_ids(locals: impl IntoIterator<Item = (usize, LocalId)>) -> HashMap<usize, LocalId> {
    let mut ids = HashMap::new();
    for (address, id) in locals {
        ids.entry(address).or_insert(id);
    }
    ids
}

fn is_string_tuple_type(types: &[TypeFact], ty: &Type) -> bool {
    memobits_ir::is_tuple_owner(&FactOwnerModel(types), ty)
}

/// Adapter feeding the analysis type facts to the shared `memobits_ir`
/// transport rule.
struct FactOwnerModel<'t>(&'t [TypeFact]);

impl memobits_ir::OwnerTypeModel for FactOwnerModel<'_> {
    type Ty = Type;
    fn tuple_fields(&self, ty: &Type) -> Option<(u32, Vec<Type>)> {
        let Type::Struct(id) = ty else { return None };
        let def = self.0.get(id.0 as usize)?;
        (def.module == "\0tuple").then(|| (id.0, def.fields.iter().map(|f| f.ty.clone()).collect()))
    }
    fn owns_heap(&self, ty: &Type) -> bool {
        matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || is_string_owner_aggregate_type(self.0, ty)
    }
    fn view<'a>(&self, ty: &'a Type) -> memobits_ir::OwnerTyView<'a, Type> {
        use memobits_ir::OwnerTyView as View;
        match ty {
            Type::String | Type::List(_) | Type::Box(_) => View::String,
            Type::Primitive(_) | Type::Function(_) | Type::EmbeddedBytes => View::Primitive,
            Type::Enum(_) if is_string_owner_aggregate_type(self.0, ty) => View::HeapEnum,
            Type::Enum(_) => View::Primitive,
            Type::Struct(id)
                if self
                    .0
                    .get(id.0 as usize)
                    .is_some_and(|info| info.module == "\0tuple")
                    && is_string_owner_aggregate_type(self.0, ty) =>
            {
                View::Heap
            }
            Type::Struct(id)
                if self
                    .0
                    .get(id.0 as usize)
                    .is_some_and(|info| info.module == "\0tuple") =>
            {
                View::Primitive
            }
            Type::Struct(id) => View::Struct(id.0),
            Type::Array { element, len } => View::Array {
                element,
                nonempty: *len != 0,
            },
            _ => View::Other,
        }
    }
    fn nominal_struct(&self, id: u32) -> Option<memobits_ir::OwnerStructDef<Type>> {
        let info = self.0.get(id as usize)?;
        if info.module == "\0tuple" || info.is_enum {
            return None;
        }
        Some(memobits_ir::OwnerStructDef {
            fields: info.fields.iter().map(|field| field.ty.clone()).collect(),
        })
    }
}

fn is_nominal_owner_type(types: &[TypeFact], ty: &Type) -> bool {
    let Type::Struct(id) = ty else {
        return false;
    };
    memobits_ir::is_nominal_string_owner(&FactOwnerModel(types), id.0)
}

fn is_string_owner_aggregate_type(types: &[TypeFact], ty: &Type) -> bool {
    fn owns(types: &[TypeFact], ty: &Type, visited: &mut HashSet<u32>) -> bool {
        match ty {
            Type::String | Type::List(_) | Type::Box(_) => true,
            Type::Array { element, len } => *len != 0 && owns(types, element, visited),
            Type::Struct(id) | Type::Enum(id) => {
                let Some(info) = types.get(id.0 as usize) else {
                    return false;
                };
                if !visited.insert(id.0) {
                    return false;
                }
                info.fields
                    .iter()
                    .any(|field| owns(types, &field.ty, visited))
                    || info
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|field| owns(types, field, visited))
            }
            _ => false,
        }
    }
    matches!(ty, Type::Array { .. } | Type::Struct(_) | Type::Enum(_))
        && owns(types, ty, &mut HashSet::new())
}

impl<'a> Builder<'a> {
    fn new(
        function: Function,
        facts: &'a FunctionFacts,
        types: &'a [TypeFact],
        interpolations: interpolation::SharedInterpolations,
        anonymous: &'a AnonymousFunctions<'a>,
    ) -> Self {
        // Index facts directly by syntax address. Repeated nodes keep the last
        // recorded fact, as in the old address-to-ID lookup.
        let expressions = facts.expressions.iter().map(|f| (f.node_addr, f)).collect();
        // Some synthetic bindings share an address. Keep the first fact,
        // matching the previous ordered search within this function.
        let local_ids =
            index_local_ids(facts.locals.iter().map(|local| (local.node_addr, local.id)));
        let paths = facts
            .path_uses
            .iter()
            .map(|u| (u.expression, u.target))
            .collect();
        let variants = facts
            .variant_uses
            .iter()
            .map(|u| (u.expression, *u))
            .collect();
        let matches = facts.matches.iter().map(|m| (m.expression, m)).collect();
        let tuple_projections = facts
            .tuple_projections
            .iter()
            .map(|fact| (fact.node_addr, fact.slot))
            .collect();
        let tuple_initializers = facts
            .tuple_initializers
            .iter()
            .map(|fact| (fact.node_addr, fact.slots.clone()))
            .collect();
        let optional_chains = facts
            .optional_chains
            .iter()
            .map(|fact| (fact.expression, fact.flattened))
            .collect();
        let selected_calls = facts
            .selected_calls
            .iter()
            .map(|call| (call.expression, call))
            .collect();
        let selected_operators = facts
            .selected_operators
            .iter()
            .map(|operator| (operator.expression, operator))
            .collect();
        let selected_assignments = facts
            .selected_assignments
            .iter()
            .map(|assignment| (assignment.expression, assignment))
            .collect();
        let owned_locals = function
            .parameter_locals
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(position, local)| {
                let parameter = function.signature.parameters.get(position)?;
                let ty = &function.locals[local.0 as usize].ty;
                (parameter.access == Access::Owned
                    && (matches!(ty, Type::String | Type::List(_) | Type::Box(_))
                        || is_string_owner_aggregate_type(types, ty)))
                .then_some(local)
            })
            .collect();
        Self {
            interpolations,
            anonymous,
            function,
            facts,
            types,
            local_ids,
            expressions,
            paths,
            variants,
            explicit_drops: facts.explicit_drops.iter().copied().collect(),
            explicit_asserts: facts.explicit_asserts.iter().copied().collect(),
            enum_equalities: facts.enum_equalities.iter().copied().collect(),
            negated_operators: facts.negated_operators.iter().copied().collect(),
            char_from_u32: facts.char_from_u32.iter().copied().collect(),
            list_with_capacity: facts.list_with_capacity.iter().copied().collect(),
            explicit_replaces: facts.explicit_replaces.iter().copied().collect(),
            explicit_swaps: facts.explicit_swaps.iter().copied().collect(),
            self_field_extractions: facts.self_field_extractions.iter().copied().collect(),
            temporary_field_extractions: facts
                .temporary_field_extractions
                .iter()
                .copied()
                .collect(),
            temporary_field_unboxes: facts.temporary_field_unboxes.iter().cloned().collect(),
            temporary_index_extractions: facts
                .temporary_index_extractions
                .iter()
                .copied()
                .collect(),
            consuming_self_fields: HashMap::new(),
            contextual_defaults: &facts.contextual_defaults,
            bodyless_constructors: facts.bodyless_constructors.iter().copied().collect(),
            box_constructors: facts.box_constructors.iter().copied().collect(),
            explicit_unboxes: facts.explicit_unboxes.iter().cloned().collect(),
            match_unboxes: facts.match_unboxes.iter().cloned().collect(),
            box_exprs: facts.box_exprs.iter().copied().collect(),
            box_coercions: facts.box_coercions.iter().copied().collect(),
            selected_calls,
            selected_operators,
            selected_assignments,
            matches,
            tuple_projections,
            tuple_initializers,
            optional_chains,
            current: Some(BlockId(0)),
            owned_locals,
            value_sink: None,
            loops: Vec::new(),
            next_loan: 0,
            loaded: HashSet::new(),
            default_result: None,
        }
    }
    /// How many boxes the value of `expr` sits in (zero for a non-box).
    fn box_depth(&self, expr: &Expr) -> u32 {
        self.box_exprs
            .get(&(expr as *const Expr as usize))
            .copied()
            .unwrap_or(0)
    }
    fn expression(&self, expr: &Expr) -> &'a crate::types::ExpressionFact {
        self.expressions[&(expr as *const Expr as usize)]
    }
    fn id(&self, expr: &Expr) -> ExprId {
        self.expression(expr).id
    }
    fn ty(&self, expr: &Expr) -> Option<Type> {
        self.expression(expr).ty.clone()
    }
    fn path(&self, expr: &Expr) -> PathTarget {
        self.paths[&self.id(expr)]
    }
    /// Whole-value destructuring. The initialiser is lowered once. Every field
    /// is then read out of that value with `Extract` (a primitive is copied, an
    /// aggregate field is moved by a bitwise copy) and assigned to its own
    /// local, in pattern order. The last extraction takes the whole value with
    /// `Consume`, so the ownership pass sees the source consumed exactly once
    /// (a source local becomes unavailable, BE001 on later use). A struct with no
    /// fields is consumed by a capture instead.
    fn lower_destructure(&mut self, fields: &[FieldPattern], value: &Expr) {
        let Some(source) = self.lower_expr(value) else {
            return;
        };
        let Some(Type::Struct(id)) = self.operand_type(source) else {
            unreachable!("checked destructuring source");
        };
        let types = self.types;
        let definition = &types[id.0 as usize];
        if fields.is_empty() {
            self.capture_consumed(source);
            return;
        }
        if self.is_string_owner_struct(&Type::Struct(id)) {
            self.lower_owner_destructure(fields, source, id, value.span);
            return;
        }
        for (position, pattern) in fields.iter().enumerate() {
            let index = definition
                .fields
                .iter()
                .position(|field| field.name == pattern.field)
                .expect("checked destructuring field");
            let field_ty = definition.fields[index].ty.clone();
            let mut base = source;
            base.mode = if position + 1 == fields.len() {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            let Some(extracted) = self.emit(
                pattern.span,
                InstructionKind::Extract {
                    base,
                    field: index as u32,
                },
                Some(field_ty),
            ) else {
                return;
            };
            let target = self.local_at(pattern as *const FieldPattern as usize);
            self.initialize_local(target, consume(extracted), pattern.span);
        }
    }
    /// A heap-owning struct moves out whole: every field is extracted in
    /// declaration order (the last extraction consumes the source) into its
    /// pattern binding or a hidden discard local that the scope releases, so
    /// each owner field has exactly one new owner and the source needs no
    /// cleanup of its own. A temporary source is bound to a hidden local first.
    fn lower_owner_destructure(
        &mut self,
        fields: &[FieldPattern],
        source: Operand,
        id: memobits_ir::TypeId,
        span: Span,
    ) {
        let source = if matches!(source.source, Source::Local(_)) {
            source
        } else {
            let staged = self.hidden_local("destructured value", Type::Struct(id), span);
            self.initialize_local(staged, consume(source), span);
            op(Source::Local(staged), span)
        };
        let types = self.types;
        let definition = &types[id.0 as usize];
        let count = definition.fields.len();
        for (index, field) in definition.fields.iter().enumerate() {
            let pattern = fields.iter().find(|pattern| pattern.field == field.name);
            let field_span = pattern.map_or(span, |pattern| pattern.span);
            let mut base = source;
            base.mode = if index + 1 == count {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            let Some(extracted) = self.emit(
                field_span,
                InstructionKind::Extract {
                    base,
                    field: index as u32,
                },
                Some(field.ty.clone()),
            ) else {
                return;
            };
            let target = match pattern {
                Some(pattern) => self.local_at(pattern as *const FieldPattern as usize),
                None => self.hidden_local("discarded field", field.ty.clone(), span),
            };
            self.initialize_local(target, consume(extracted), field_span);
        }
        if let Source::Local(local) = source.source {
            self.owned_locals.retain(|owned| *owned != local);
        }
    }
    /// Tuple patterns bind or discard every slot, then recursively destructure
    /// staged nested tuple locals. This keeps each source extraction ordered
    /// and gives owning discard slots an ordinary local cleanup path.
    fn lower_tuple_destructure(&mut self, elements: &[TupleBinding], value: &Expr) {
        let Some(source) = self.lower_expr(value) else {
            return;
        };
        let Some(ty @ Type::Struct(_)) = self.operand_type(source) else {
            unreachable!("checked tuple destructuring source");
        };
        let source = if self.is_string_tuple(&ty) && !matches!(source.source, Source::Local(_)) {
            let staged = self.hidden_local("destructured tuple", ty.clone(), value.span);
            self.initialize_local(staged, consume(source), value.span);
            op(Source::Local(staged), value.span)
        } else {
            source
        };
        self.lower_tuple_patterns(elements, source, ty);
    }
    fn lower_tuple_patterns(&mut self, elements: &[TupleBinding], source: Operand, ty: Type) {
        let Type::Struct(id) = ty else {
            unreachable!("checked nested tuple pattern");
        };
        let moved_string_tuple = self
            .is_string_tuple(&Type::Struct(id))
            .then_some(source.source)
            .and_then(|source| match source {
                Source::Local(local) => Some(local),
                _ => None,
            });
        if elements.is_empty() {
            self.capture_consumed(source);
            if let Some(local) = moved_string_tuple {
                self.owned_locals.retain(|owned| *owned != local);
            }
            return;
        }
        let definition = &self.types[id.0 as usize];
        let mut nested = Vec::new();
        for (index, element) in elements.iter().enumerate() {
            let field_ty = definition.fields[index].ty.clone();
            let mut base = source;
            base.mode = if index + 1 == elements.len() {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            let Some(extracted) = self.emit(
                element.span,
                InstructionKind::Extract {
                    base,
                    field: index as u32,
                },
                Some(field_ty.clone()),
            ) else {
                return;
            };
            let target = self.local_at(element as *const TupleBinding as usize);
            self.initialize_local(target, consume(extracted), element.span);
            if let Some(pattern) = &element.nested {
                nested.push((pattern.as_slice(), target, field_ty));
            }
        }
        for (pattern, source, ty) in nested {
            self.lower_tuple_patterns(pattern, op(Source::Local(source), self.function.span), ty);
        }
        if let Some(local) = moved_string_tuple {
            self.owned_locals.retain(|owned| *owned != local);
        }
    }
    fn capture_consumed(&mut self, source: Operand) {
        if matches!(source.source, Source::Local(_)) {
            self.emit(
                source.span.unwrap_or(self.function.span),
                InstructionKind::Capture(consume(source)),
                self.operand_type(source),
            );
        }
    }
    fn local_at(&self, addr: usize) -> LocalId {
        *self.local_ids.get(&addr).expect("checked binding fact")
    }
    fn local(&self, statement: &Statement) -> LocalId {
        self.local_at(statement as *const Statement as usize)
    }
    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.function.blocks.len() as u32);
        self.function.blocks.push(IrBlock {
            parameters: Vec::new(),
            instructions: Vec::new(),
            terminator: Terminator {
                span: None,
                kind: TerminatorKind::Unreachable,
            },
        });
        id
    }
    fn new_value(&mut self, ty: Type) -> ValueId {
        let id = ValueId(self.function.values.len() as u32);
        self.function.values.push(ty);
        id
    }
    fn emit(&mut self, span: Span, kind: InstructionKind, ty: Option<Type>) -> Option<Operand> {
        let current = self.current?;
        let output = ty.map(|ty| self.new_value(ty));
        self.function.blocks[current.0 as usize]
            .instructions
            .push(Instruction {
                span: Some(span),
                output,
                kind,
            });
        output.map(|id| op(Source::Value(id), span))
    }
    fn constant(&mut self, span: Span, value: Constant, ty: Type) -> Option<Operand> {
        self.emit(span, InstructionKind::Constant(value), Some(ty))
    }
    /// The wrapper struct of an owned function type (see `types/owned_fn.rs`).
    fn closure_wrapper(&self, ty: &Type) -> Option<memobits_ir::TypeId> {
        match ty {
            Type::Struct(id)
                if self.types.get(id.0 as usize).is_some_and(|info| {
                    info.module == "\0tuple" && info.name.starts_with("fn(")
                }) =>
            {
                Some(*id)
            }
            _ => None,
        }
    }
    /// The scalar function type a function value of type `ty` holds, and
    /// whether it is wrapped. Looks through one reference.
    fn function_signature_of(&self, ty: &Type) -> Option<(memobits_ir::Signature, bool)> {
        match ty {
            Type::Function(signature) => Some((signature.clone(), false)),
            Type::Reference { inner, .. } => self.function_signature_of(inner),
            Type::Struct(id) if self.closure_wrapper(ty).is_some() => {
                match &self.types[id.0 as usize].fields[0].ty {
                    Type::Function(signature) => Some((signature.clone(), true)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    /// Emit a scalar function value of expression type `ty`: bare for a plain
    /// function type, wrapped (with an empty environment) for an owned one.
    fn function_value(&mut self, span: Span, kind: InstructionKind, ty: Type) -> Option<Operand> {
        let Some(wrapper) = self.closure_wrapper(&ty) else {
            return self.emit(span, kind, Some(ty));
        };
        let scalar = self.types[wrapper.0 as usize].fields[0].ty.clone();
        let call = self.emit(span, kind, Some(scalar))?;
        self.wrap_function(call, wrapper, None, span)
    }
    /// Build the wrapper `{ call, env }` around a scalar callable. Without an
    /// environment the `env` box is empty.
    fn wrap_function(
        &mut self,
        call: Operand,
        wrapper: memobits_ir::TypeId,
        env: Option<Operand>,
        span: Span,
    ) -> Option<Operand> {
        let env = match env {
            Some(env) => env,
            None => {
                let env_ty = self.types[wrapper.0 as usize].fields[1].ty.clone();
                consume(self.emit(span, InstructionKind::EmptyList, Some(env_ty))?)
            }
        };
        // Like a struct literal, the value is staged by whoever consumes it.
        self.emit(
            span,
            InstructionKind::StructNew {
                ty: wrapper,
                fields: vec![consume(call), env],
            },
            Some(Type::Struct(wrapper)),
        )
    }
    fn unit(&mut self, span: Span) -> Option<Operand> {
        self.constant(span, Constant::Unit, Type::Primitive(Primitive::Unit))
    }
    fn operand_type(&self, operand: Operand) -> Option<Type> {
        match operand.source {
            Source::Local(id) => Some(self.function.locals[id.0 as usize].ty.clone()),
            Source::Value(id) => Some(self.function.values[id.0 as usize].clone()),
            Source::Function(_) => None,
        }
    }
    fn scalar(&mut self, mut operand: Operand) -> Option<Operand> {
        if let Some(Type::Reference { access, inner }) = self.operand_type(operand) {
            operand.mode = access_mode(access);
            let span = operand.span.unwrap_or(self.function.span);
            if self.is_copy_enum(Some(&inner)) {
                let copy = self.emit(
                    span,
                    InstructionKind::Copy {
                        source: read(operand),
                    },
                    Some(*inner),
                )?;
                if let Source::Value(id) = copy.source {
                    self.loaded.insert(id.0);
                }
                Some(copy)
            } else {
                self.load(operand, *inner, span)
            }
        } else {
            Some(operand)
        }
    }
    fn load(&mut self, reference: Operand, inner: Type, span: Span) -> Option<Operand> {
        let value = self.emit(span, InstructionKind::Load { reference }, Some(inner))?;
        if let Source::Value(id) = value.source {
            self.loaded.insert(id.0);
        }
        Some(value)
    }
    /// Operand for an owned position. Primitive locals and loaded primitives
    /// (read-only provenance) are copied implicitly into a fresh owned value
    /// with an IR `Copy`, which only reads its source. Other temporaries and
    /// aggregates are consumed (moved).
    /// A payload-free enum is automatically `Copy` (LANG-10).
    fn is_copy_enum(&self, ty: Option<&Type>) -> bool {
        matches!(ty, Some(Type::Enum(id))
            if self.types[id.0 as usize].is_enum
                && self.types[id.0 as usize].variants.iter().all(|v| v.payload.is_empty())
                && !self.types[id.0 as usize].variants.is_empty())
    }
    fn owned(&mut self, operand: Operand) -> Option<Operand> {
        let primitive = matches!(
            self.operand_type(operand),
            Some(Type::Primitive(kind)) if kind != Primitive::Unit
        ) || matches!(
            self.operand_type(operand),
            Some(Type::Function(_) | Type::EmbeddedBytes)
        ) || self.is_copy_enum(self.operand_type(operand).as_ref());
        match operand.source {
            Source::Local(_) if primitive => self.copy_of(operand),
            Source::Value(id) if primitive && self.loaded.contains(&id.0) => self.copy_of(operand),
            _ => Some(consume(operand)),
        }
    }
    fn copy_of(&mut self, operand: Operand) -> Option<Operand> {
        let ty = self.operand_type(operand);
        let span = operand.span.unwrap_or(self.function.span);
        let copy = self.emit(
            span,
            InstructionKind::Copy {
                source: read(operand),
            },
            ty,
        )?;
        Some(consume(copy))
    }
    /// `owned` for a destination of type `target`: a reference read into a
    /// non-reference destination is loaded first (the checker only allows this
    /// for primitive referents).
    fn owned_to(&mut self, operand: Operand, target: &Type) -> Option<Operand> {
        let operand = if matches!(target, Type::Reference { .. }) {
            operand
        } else {
            self.scalar(operand)?
        };
        self.owned(operand)
    }
    /// `owned_to` followed by a capture, so locals are read in source order.
    fn owned_captured(&mut self, operand: Operand, target: &Type) -> Option<Operand> {
        let operand = self.owned_to(operand, target)?;
        Some(consume(self.capture(operand)?))
    }
    fn is_string_tuple(&self, ty: &Type) -> bool {
        is_string_tuple_type(self.types, ty)
    }
    /// Inline tuples and nominal structs admitted for internal by-value transfer.
    fn is_string_transport_owner(&self, ty: &Type) -> bool {
        is_string_tuple_type(self.types, ty) || is_nominal_owner_type(self.types, ty)
    }
    /// A String or String-owning aggregate that a call just produced is not
    /// yet bound to any owner. Stage it in a hidden owner local so the value
    /// has a direct binding and exact cleanup wherever it is consumed
    /// (tail, `return`, element, payload, field, argument).
    fn stage_fresh_call(&mut self, value: Operand, ty: &Type, span: Span) -> Operand {
        self.stage_owner_result(value, ty, span, false)
    }

    fn stage_owner_result(
        &mut self,
        value: Operand,
        ty: &Type,
        span: Span,
        element: bool,
    ) -> Operand {
        let owner = matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || self.is_string_owner_struct(ty);
        let Source::Value(id) = value.source else {
            return value;
        };
        let (true, Some(current)) = (owner, self.current) else {
            return value;
        };
        let producer = self.function.blocks[current.0 as usize]
            .instructions
            .iter()
            .rev()
            .find(|instruction| instruction.output == Some(id));
        // A propagated payload, including one returned through a block
        // tail, needs a local owner before insertion or fallible reserve.
        let name = match producer.map(|instruction| &instruction.kind) {
            Some(InstructionKind::Call { .. }) => "call result",
            Some(InstructionKind::ArrayNew { .. }) if element => "nested array element",
            Some(InstructionKind::VariantExtract { .. }) if element && self.owns_storage(ty) => {
                "propagated element"
            }
            _ => return value,
        };
        let staged = self.hidden_local(name, ty.clone(), span);
        self.initialize_local(staged, consume(value), span);
        consume(op(Source::Local(staged), span))
    }
    fn element_operand(&mut self, element: &Expr, element_ty: &Type) -> Option<Operand> {
        let value = self.lower_expr(element)?;
        Some(self.stage_owner_result(value, element_ty, element.span, true))
    }

    /// Evaluate one element expression that moves into an array or List.
    fn owned_element(&mut self, element: &Expr, element_ty: &Type) -> Option<Operand> {
        let value = self.element_operand(element, element_ty)?;
        if self.is_string_transport_owner(element_ty)
            || (matches!(element_ty, Type::Enum(_))
                && self.is_string_owner_struct(element_ty)
                && !matches!(value.source, Source::Local(_)))
        {
            // An owner element (literal or call result) is staged in a hidden
            // local first, as for tuple elements, so its construction has a
            // direct binding.
            let value = self.owned_to(value, element_ty)?;
            let staged = self.hidden_local("owner element", element_ty.clone(), element.span);
            self.initialize_local(staged, value, element.span);
            return Some(consume(op(Source::Local(staged), element.span)));
        }
        // Capture locals now so every element is read in source order.
        self.owned_captured(value, element_ty)
    }

    /// `[a, b, c]` with an expected `List<T>`: a hidden List local that starts
    /// empty and takes each element in written order.
    fn lower_list_literal(
        &mut self,
        expr: &Expr,
        elements: &[Expr],
        list_ty: Type,
    ) -> Option<Operand> {
        let (Type::List(element_ty) | Type::Box(element_ty)) = &list_ty else {
            unreachable!("checked List or Box literal type")
        };
        let element_ty = element_ty.as_ref().clone();
        let empty = self.emit(expr.span, InstructionKind::EmptyList, Some(list_ty.clone()))?;
        if elements.is_empty() {
            return Some(empty);
        }
        let list = self.hidden_local("list literal", list_ty, expr.span);
        self.initialize_local(list, consume(empty), expr.span);
        for element in elements {
            let value = if element_ty.is_scalar() {
                let value = self.lower_expr(element)?;
                read(self.scalar(value)?)
            } else {
                self.owned_element(element, &element_ty)?
            };
            self.emit(
                element.span,
                InstructionKind::ListPush {
                    target: list,
                    value,
                },
                None,
            );
        }
        Some(consume(op(Source::Local(list), expr.span)))
    }

    /// Append a value if the List can reserve one more slot. The value is
    /// routed through the mutually exclusive success/failure branches so an
    /// owner is either moved into the List or returned in `Some` exactly once.
    fn lower_list_try_push(&mut self, expr: &Expr, base: &Expr, value: &Expr) -> Option<Operand> {
        let scope_start = self.owned_locals.len();
        let place = self.list_place(base)?;
        let mut receiver_ty = self.ty(base);
        while let Some(Type::Reference { inner, .. } | Type::Box(inner)) = receiver_ty {
            receiver_ty = Some(*inner);
        }
        let Some(Type::List(element_ty)) = receiver_ty else {
            unreachable!("checked List try_push receiver")
        };
        let element_ty = *element_ty;
        let value_operand = self.element_operand(value, &element_ty)?;
        let value = if element_ty.is_scalar() {
            let value_operand = self.scalar(value_operand)?;
            self.owned(value_operand)?
        } else {
            self.owned_to(value_operand, &element_ty)?
        };
        // The reservation splits control flow. Keep a fresh owner in a
        // typed local so both branches see its cleanup obligations, including
        // the branch that returns the value inside Some.
        let value = if matches!(value.source, Source::Value(_)) && self.owns_storage(&element_ty) {
            let slot = self.hidden_local("try_push item", element_ty.clone(), expr.span);
            self.initialize_local(slot, value, expr.span);
            consume(op(Source::Local(slot), expr.span))
        } else {
            value
        };
        let target = self.list_target(place, base.span)?;
        let one = self.constant(
            expr.span,
            Constant::Integer("1".into()),
            Type::Primitive(Primitive::U32),
        )?;
        let can_append = self.emit(
            expr.span,
            InstructionKind::ListTryReserve {
                target,
                additional: read(one),
            },
            Some(Type::Primitive(Primitive::Bool)),
        )?;
        let Some(Type::Enum(option_id)) = self.ty(expr) else {
            unreachable!("checked try_push returns an Option")
        };
        debug_assert_eq!(
            self.types[option_id.0 as usize].entry_outcome,
            Some(EntryOutcome::Option)
        );
        let result_local = self.hidden_local("try_push result", Type::Enum(option_id), expr.span);

        let success_id = self.new_block();
        let failure_id = self.new_block();
        let join_id = self.new_block();
        let current = self.current.expect("List reservation completed");
        self.finish(
            current,
            TerminatorKind::Branch {
                condition: read(can_append),
                then_edge: Edge {
                    target: success_id,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: failure_id,
                    arguments: Vec::new(),
                },
            },
            Some(expr.span),
        );

        self.current = Some(success_id);
        let mut appended_value = value;
        if element_ty.is_scalar() {
            appended_value.mode = UseMode::Read;
        }
        self.emit(
            expr.span,
            InstructionKind::ListPush {
                target,
                value: appended_value,
            },
            None,
        );
        let empty = self.emit(
            expr.span,
            InstructionKind::EnumNew {
                ty: option_id,
                variant: EntryOutcome::NONE,
                payload: Vec::new(),
            },
            Some(Type::Enum(option_id)),
        )?;
        self.emit(
            expr.span,
            InstructionKind::Assign {
                target: result_local,
                value: consume(empty),
                initialize: true,
            },
            None,
        );
        self.end_owned_locals(scope_start, expr.span);
        self.goto(join_id, Vec::new(), expr.span);

        self.current = Some(failure_id);
        let mut rejected_value = value;
        rejected_value.mode = UseMode::Consume;
        let rejected = self.emit(
            expr.span,
            InstructionKind::EnumNew {
                ty: option_id,
                variant: EntryOutcome::SOME,
                payload: vec![rejected_value],
            },
            Some(Type::Enum(option_id)),
        )?;
        self.emit(
            expr.span,
            InstructionKind::Assign {
                target: result_local,
                value: consume(rejected),
                initialize: true,
            },
            None,
        );
        self.end_owned_locals(scope_start, expr.span);
        self.goto(join_id, Vec::new(), expr.span);

        self.owned_locals.truncate(scope_start);
        if matches!(
            self.function.locals[result_local.0 as usize].ty,
            Type::Enum(_)
        ) && self.is_string_owner_struct(&Type::Enum(option_id))
        {
            self.owned_locals.push(result_local);
        }
        self.current = Some(join_id);
        Some(consume(op(Source::Local(result_local), expr.span)))
    }

    /// `unbox(b)`: the box moves into a hidden list that gives its only value
    /// back through `pop`; the emptied block is released with the hidden owner.
    fn lower_unbox(&mut self, expr: &Expr, argument: &Expr) -> Option<Operand> {
        let option_ty = self.explicit_unboxes[&self.id(expr)].clone();
        let value_ty = self.ty(expr)?;
        let boxed = self.lower_expr(argument)?;
        self.take_box_value(boxed, option_ty, value_ty, expr.span)
    }
    /// Move the value out of an owned box operand (a one-element list).
    fn take_box_value(
        &mut self,
        boxed: Operand,
        option_ty: Type,
        value_ty: Type,
        span: Span,
    ) -> Option<Operand> {
        let list_ty = self.operand_type(boxed)?;
        let boxed = self.stage_fresh_call(boxed, &list_ty, span);
        let staged = self.hidden_local("unboxed box", list_ty, span);
        self.initialize_local(staged, consume(boxed), span);
        let popped = self.emit(
            span,
            InstructionKind::ListPop { target: staged },
            Some(option_ty.clone()),
        )?;
        // The extraction below consumes the option, so it needs no cleanup.
        let option = self.hidden_local("unboxed value", option_ty, span);
        self.bind_local(option, consume(popped), span);
        let extracted = self.emit(
            span,
            InstructionKind::VariantExtract {
                base: consume(op(Source::Local(option), span)),
                variant: 0,
                field: 0,
            },
            Some(value_ty.clone()),
        )?;
        if value_ty.is_scalar() {
            return Some(extracted);
        }
        let result = self.hidden_local("unboxed result", value_ty, span);
        self.initialize_local(result, consume(extracted), span);
        Some(consume(op(Source::Local(result), span)))
    }

    /// Consume an extracted Box local, moving out its only element and ending
    /// the now-empty box allocation before the match continues.
    fn take_box_local_value(
        &mut self,
        boxed: LocalId,
        option_ty: Type,
        value_ty: Type,
        span: Span,
    ) -> Option<Operand> {
        let popped = self.emit(
            span,
            InstructionKind::ListPop { target: boxed },
            Some(option_ty.clone()),
        )?;
        let option = self.hidden_local("unboxed value", option_ty, span);
        self.bind_local(option, consume(popped), span);
        let extracted = self.emit(
            span,
            InstructionKind::VariantExtract {
                base: consume(op(Source::Local(option), span)),
                variant: 0,
                field: 0,
            },
            Some(value_ty.clone()),
        )?;
        if value_ty.is_scalar() {
            return Some(extracted);
        }
        Some(consume(extracted))
    }

    fn is_string_owner_struct(&self, ty: &Type) -> bool {
        is_string_owner_aggregate_type(self.types, ty)
    }
    fn borrow(&mut self, mut owner: Operand, access: Access) -> Option<Operand> {
        let ty = self.operand_type(owner).expect("checked borrow source");
        let inner = match ty {
            Type::Reference { inner, .. } => inner,
            ty => Box::new(ty),
        };
        owner.mode = access_mode(access);
        let loan = LoanId(self.next_loan);
        self.next_loan += 1;
        self.emit(
            owner.span.unwrap_or(self.function.span),
            InstructionKind::Borrow {
                loan,
                owner,
                access,
            },
            Some(Type::Reference { access, inner }),
        )
    }
    fn capture(&mut self, operand: Operand) -> Option<Operand> {
        if !matches!(operand.source, Source::Local(_)) {
            return Some(operand);
        }
        let ty = match operand.source {
            Source::Local(local) => self.function.locals[local.0 as usize].ty.clone(),
            _ => unreachable!(),
        };
        let span = operand.span.unwrap_or(self.function.span);
        self.emit(
            span,
            InstructionKind::Capture(if matches!(ty, Type::Reference { .. }) {
                consume(operand)
            } else {
                operand
            }),
            Some(ty),
        )
    }
    fn use_iteration_loans(&mut self) {
        // An iteration loan is lexical. Give it a use at every body block's
        // end, including paths that break, return, or never reach a backedge.
        for index in 0..self.loops.len() {
            if let Some(receiver) = self.loops[index].iterable_loan {
                self.borrow(receiver, Access::Borrow);
            }
        }
    }

    fn finish(&mut self, block: BlockId, kind: TerminatorKind, span: Option<Span>) {
        self.use_iteration_loans();
        self.set_terminator(block, kind, span);
    }

    fn set_terminator(&mut self, block: BlockId, kind: TerminatorKind, span: Option<Span>) {
        let completed = &mut self.function.blocks[block.0 as usize];
        completed.terminator = Terminator { span, kind };
        // Finished blocks stay live through analysis. Release unused instruction slots.
        if completed.instructions.capacity() - completed.instructions.len() >= 2 {
            completed.instructions.shrink_to_fit();
        }
        if self.current == Some(block) {
            self.current = None;
        }
    }
    fn goto(&mut self, target: BlockId, arguments: Vec<Operand>, span: Span) {
        if let Some(current) = self.current {
            self.finish(
                current,
                TerminatorKind::Goto(Edge { target, arguments }),
                Some(span),
            );
        }
    }
    fn initialize_local(&mut self, local: LocalId, value: Operand, span: Span) {
        self.emit(
            span,
            InstructionKind::Assign {
                target: local,
                value,
                initialize: true,
            },
            None,
        );
        let ty = &self.function.locals[local.0 as usize].ty;
        if matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || self.is_string_owner_struct(ty)
        {
            self.owned_locals.push(local);
        }
    }

    fn replace_local(&mut self, local: LocalId, value: Operand, target_span: Span, span: Span) {
        let kind = if matches!(
            self.function.locals[local.0 as usize].ty,
            Type::Reference { .. }
        ) {
            let mut reference = op(Source::Local(local), target_span);
            reference.mode = UseMode::Share;
            InstructionKind::Store { reference, value }
        } else {
            InstructionKind::Assign {
                target: local,
                value,
                initialize: false,
            }
        };
        self.emit(span, kind, None);
    }

    fn lower_concat_initializer(
        &mut self,
        target: LocalId,
        left: &Expr,
        right: &Expr,
        span: Span,
    ) -> Option<()> {
        let left = self.lower_concat_operand(left)?;
        let right = self.lower_concat_operand(right)?;
        self.initialize_concat(target, left, right, span);
        Some(())
    }

    fn lower_concat_operand(&mut self, expr: &Expr) -> Option<Operand> {
        if matches!(expr.kind, ExprKind::Index { .. } | ExprKind::Field { .. }) {
            self.lower_read_receiver(expr)
        } else {
            let owner = self.lower_expr(expr)?;
            self.borrow(owner, Access::Borrow)
        }
    }

    fn initialize_concat(&mut self, target: LocalId, left: Operand, right: Operand, span: Span) {
        self.emit(
            span,
            InstructionKind::InitConcatString {
                target,
                strings: [read(left), read(right)],
            },
            None,
        );
        self.owned_locals.push(target);
    }

    fn lower_string_push_str(
        &mut self,
        expr: &Expr,
        base: &Expr,
        suffix: &Expr,
        fallible: bool,
    ) -> Option<Operand> {
        let PathTarget::Local(_) = self.path(base) else {
            unreachable!("checked push_str receiver")
        };
        let receiver = self.lower_expr(base)?;
        // Keep the exclusive loan live across suffix evaluation. The append
        // instruction mutates through it after the suffix has been evaluated.
        let exclusive = self.borrow(receiver, Access::Share)?;
        let scope_start = self.owned_locals.len();
        let suffix_span = suffix.span;
        let suffix = self.lower_expr(suffix)?;
        // A heap String call result is staged so the suffix is released here.
        let suffix = self.stage_fresh_call(suffix, &Type::String, suffix_span);
        let right = self.borrow(suffix, Access::Borrow)?;
        let appended = self.emit(
            expr.span,
            InstructionKind::AppendString {
                owner: exclusive,
                suffix: right,
            },
            fallible.then_some(Type::Primitive(Primitive::Bool)),
        );
        self.end_owned_locals(scope_start, expr.span);
        self.owned_locals.truncate(scope_start);
        appended.or_else(|| self.unit(expr.span))
    }

    // A named tail already has storage. In particular, discarding a block
    // ending in an outer local must not move that local into a new owner.
    fn has_fresh_tail(mut expr: &Expr) -> bool {
        while let ExprKind::Block(block) = &expr.kind {
            let Some(tail) = block.tail.as_deref() else {
                return false;
            };
            expr = tail;
        }
        matches!(expr.kind, ExprKind::Call { .. } | ExprKind::Tuple(_))
    }

    fn lower_expression_statement(&mut self, expr: &Expr) {
        // Bind fresh results even when the caller discards them. In
        // particular StructNew transfers the elements of an owning tuple
        // and clears their old descriptors. The tuple must now be dropped.
        if Self::has_fresh_tail(expr)
            || matches!(expr.kind, ExprKind::Interpolation(_) | ExprKind::Block(_))
        {
            if let Some(ty) = self.ty(expr).filter(|ty| self.owns_storage(ty)) {
                let start = self.owned_locals.len();
                if let Some(result) = self.lower_expr(expr) {
                    // A local is already tracked. Only end owners created
                    // here, never an outer binding named by a block tail.
                    if matches!(result.source, Source::Value(_)) {
                        let owner = self.hidden_local("discarded result", ty, expr.span);
                        self.initialize_local(owner, consume(result), expr.span);
                    }
                    self.end_owned_locals(start, expr.span);
                }
                self.owned_locals.truncate(start);
                return;
            }
        }
        self.lower_expr(expr);
    }

    fn is_concat_call(&self, expr: &Expr) -> bool {
        self.expression(expr).string_method == Some(StrOp::Concat)
    }

    fn is_fresh_string(&self, expr: &Expr) -> bool {
        // Calls through methods and function values have the same
        // ownership contract as a named function returning String.
        matches!(
            expr.kind,
            ExprKind::Interpolation(_) | ExprKind::Call { .. }
        ) && self.ty(expr) == Some(Type::String)
    }

    fn lower_with_temporary_owner(&mut self, base: &Expr) -> Option<Operand> {
        if matches!(base.kind, ExprKind::StringLiteral(_)) {
            let literal = self.lower_expr(base)?;
            let owner = self.hidden_local("string literal temporary", Type::String, base.span);
            self.initialize_local(owner, consume(literal), base.span);
            return Some(op(Source::Local(owner), base.span));
        }
        if matches!(base.kind, ExprKind::Interpolation(_)) {
            // Already staged in a named owner by `lower_interpolation`.
            let mut owner = self.lower_expr(base)?;
            owner.mode = UseMode::Read;
            return Some(owner);
        }
        if self.is_concat_call(base) {
            if let ExprKind::Call {
                callee, arguments, ..
            } = &base.kind
            {
                if let ExprKind::Field { base: left, .. } = &callee.kind {
                    let owner = self.hidden_local("String temporary", Type::String, base.span);
                    self.lower_concat_initializer(owner, left, &arguments[0], base.span)?;
                    return Some(op(Source::Local(owner), base.span));
                }
            }
        }
        if matches!(base.kind, ExprKind::Call { .. }) {
            if let Some(ty @ (Type::String | Type::List(_))) = self.ty(base) {
                let result = self.lower_expr(base)?;
                let owner = self.hidden_local("temporary owner", ty, base.span);
                self.initialize_local(owner, consume(result), base.span);
                return Some(op(Source::Local(owner), base.span));
            }
        }
        self.lower_expr(base)
    }

    /// `is_some()`, `is_none()`, `is_ok()`, `is_err()`: read the receiver's
    /// variant tag through a borrow and compare it with the named variant's
    /// index. The receiver is never moved. The outer `None` means the call is
    /// not one of these predicates; `Some(None)` is a lowering failure.
    fn lower_outcome_predicate(
        &mut self,
        expr: &Expr,
        base: &Expr,
        method: BuiltinMethod,
    ) -> Option<Option<Operand>> {
        let mut receiver = self.ty(base)?;
        while let Type::Reference { inner, .. } = receiver {
            receiver = *inner;
        }
        let Type::Enum(enum_id) = receiver else {
            return None;
        };
        let index = match (self.types[enum_id.0 as usize].entry_outcome?, method) {
            (EntryOutcome::Option, BuiltinMethod::IsSome) => EntryOutcome::SOME,
            (EntryOutcome::Option, BuiltinMethod::IsNone) => EntryOutcome::NONE,
            (EntryOutcome::Result, BuiltinMethod::IsOk) => EntryOutcome::OK,
            (EntryOutcome::Result, BuiltinMethod::IsErr) => EntryOutcome::ERR,
            _ => return None,
        };
        Some((|| {
            let scope_start = self.owned_locals.len();
            let is_place = matches!(
                base.kind,
                ExprKind::Path(_) | ExprKind::Index { .. } | ExprKind::Field { .. }
            );
            let reference = if is_place {
                self.lower_read_receiver(base)?
            } else {
                // A call result or other temporary: hold it in a hidden owner
                // for the duration of the tag read.
                let value = self.lower_expr(base)?;
                let ty = self.operand_type(value)?;
                if matches!(ty, Type::Reference { .. }) {
                    self.borrow(value, Access::Borrow)?
                } else {
                    let owner = self.hidden_local("temporary outcome", ty, base.span);
                    self.initialize_local(owner, consume(value), base.span);
                    self.borrow(op(Source::Local(owner), base.span), Access::Borrow)?
                }
            };
            let mut tag_base = reference;
            tag_base.mode = UseMode::Borrow;
            let tag = self.emit(
                expr.span,
                InstructionKind::EnumTag { base: tag_base },
                Some(Type::Primitive(Primitive::U32)),
            )?;
            let wanted = self.constant(
                expr.span,
                Constant::Integer(index.to_string()),
                Type::Primitive(Primitive::U32),
            )?;
            let result = self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Equal,
                    left: read(tag),
                    right: read(wanted),
                },
                self.ty(expr),
            );
            self.end_owned_locals(scope_start, expr.span);
            self.owned_locals.truncate(scope_start);
            result
        })())
    }

    /// The variant tag of an enum operand, read through a borrow: a place is
    /// read in place; any other value is held in a hidden owner that the caller
    /// releases with its scope.
    fn enum_operand_tag(&mut self, base: &Expr) -> Option<Operand> {
        let is_place = matches!(
            base.kind,
            ExprKind::Path(_) | ExprKind::Index { .. } | ExprKind::Field { .. }
        );
        let reference = if is_place {
            self.lower_read_receiver(base)?
        } else {
            let value = self.lower_expr(base)?;
            let ty = self.operand_type(value)?;
            if matches!(ty, Type::Reference { .. }) {
                self.borrow(value, Access::Borrow)?
            } else {
                // A payload-free enum owns nothing, so its owner needs no scope exit.
                let owner = self.hidden_local("temporary enum", ty, base.span);
                self.initialize_local(owner, consume(value), base.span);
                self.borrow(op(Source::Local(owner), base.span), Access::Borrow)?
            }
        };
        let mut tag_base = reference;
        tag_base.mode = UseMode::Borrow;
        self.emit(
            base.span,
            InstructionKind::EnumTag { base: tag_base },
            Some(Type::Primitive(Primitive::U32)),
        )
    }

    /// `==` / `!=` on a payload-free enum: compare the variant tags; neither
    /// operand is moved.
    fn lower_enum_equality(
        &mut self,
        expr: &Expr,
        operator: &str,
        left: &Expr,
        right: &Expr,
    ) -> Option<Operand> {
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let left_tag = self.enum_operand_tag(left)?;
            let right_tag = self.enum_operand_tag(right)?;
            self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: binary_op(operator),
                    left: read(left_tag),
                    right: read(right_tag),
                },
                self.ty(expr),
            )
        })();
        self.end_owned_locals(scope_start, expr.span);
        self.owned_locals.truncate(scope_start);
        result
    }

    fn lower_read_receiver(&mut self, base: &Expr) -> Option<Operand> {
        let depth = self.box_depth(base);
        if depth > 0 {
            // A built-in method on a boxed String or List reads through the
            // box: a borrow of the value the box holds.
            let (root, mut projections) = if matches!(
                base.kind,
                ExprKind::Path(_) | ExprKind::Index { .. } | ExprKind::Field { .. }
            ) {
                self.lower_place(base)?
            } else {
                let value = self.lower_expr(base)?;
                let ty = self.operand_type(value)?;
                let owner = self.hidden_local("temporary boxed read receiver", ty, base.span);
                self.initialize_local(owner, consume(value), base.span);
                (op(Source::Local(owner), base.span), Vec::new())
            };
            for _ in 0..depth {
                projections.push(Projection::Deref);
            }
            return self.address_chain(root, &projections, Access::Borrow, base.span);
        }
        if matches!(base.kind, ExprKind::Index { .. } | ExprKind::Field { .. }) {
            let (root, projections) = self.lower_place(base)?;
            self.address_chain(root, &projections, Access::Borrow, base.span)
        } else {
            let owner = self.lower_with_temporary_owner(base)?;
            self.borrow(owner, Access::Borrow)
        }
    }

    /// The List a mutating method acts on: a named local, or an element of
    /// an outer List (`outer[i].push(x)`) whose path is evaluated now.
    fn list_place(&mut self, base: &Expr) -> Option<ListPlace> {
        let depth = self.box_depth(base);
        if depth > 0 {
            let (root, mut projections) = if matches!(base.kind, ExprKind::Call { .. }) {
                let value = self.lower_expr(base)?;
                let ty = self.operand_type(value)?;
                let owner = self.hidden_local("temporary boxed list", ty, base.span);
                self.initialize_local(owner, consume(value), base.span);
                (op(Source::Local(owner), base.span), Vec::new())
            } else {
                self.lower_place(base)?
            };
            for _ in 0..depth {
                projections.push(Projection::Deref);
            }
            return Some(ListPlace::Element(root, projections));
        }
        if let ExprKind::Index { .. } | ExprKind::Field { .. } = base.kind {
            let (root, positions) = self.lower_place(base)?;
            return Some(ListPlace::Element(root, positions));
        }
        if matches!(base.kind, ExprKind::Call { .. }) {
            let value = self.lower_expr(base)?;
            let ty = self.operand_type(value)?;
            let owner = self.hidden_local("temporary list", ty, base.span);
            self.initialize_local(owner, consume(value), base.span);
            return Some(ListPlace::Local(owner));
        }
        let PathTarget::Local(local) = self.path(base) else {
            unreachable!("checked List receiver")
        };
        Some(ListPlace::Local(local))
    }
    /// The local the List instructions target. An element of an outer List is
    /// reached through a checked share address held in a hidden local.
    fn list_target(&mut self, place: ListPlace, span: Span) -> Option<LocalId> {
        match place {
            ListPlace::Local(local) => Some(local),
            ListPlace::Element(root, positions) => {
                let reference = self.address_chain(root, &positions, Access::Share, span)?;
                let ty = self.operand_type(reference)?;
                let local = self.hidden_local("list element", ty, span);
                self.emit(
                    span,
                    InstructionKind::Assign {
                        target: local,
                        value: consume(reference),
                        initialize: true,
                    },
                    None,
                );
                Some(local)
            }
        }
    }

    fn lower_collection_read(
        &mut self,
        expr: &Expr,
        base: &Expr,
        builtin: Option<BuiltinMethod>,
        string: Option<StrOp>,
        arguments: &[Expr],
    ) -> Option<Operand> {
        let scope_start = self.owned_locals.len();
        let result = (|| {
            let search = matches!(
                builtin,
                Some(BuiltinMethod::Contains | BuiltinMethod::IndexOf)
            );
            let string_search = string.is_some_and(StrOp::searches);
            if string == Some(StrOp::View) {
                // Keep the source loan attached to the named receiver. The IR
                // instruction records the root provenance and owns the clipped
                // descriptor for the duration of the current frame.
                let source = read(self.lower_read_receiver(base)?);
                let start = self.lower_expr(&arguments[0])?;
                let start = self.scalar(start)?;
                let start = read(self.owned(start)?);
                let end = self.lower_expr(&arguments[1])?;
                let end = read(self.scalar(end)?);
                let loan = LoanId(self.next_loan);
                self.next_loan += 1;
                return self.emit(
                    expr.span,
                    InstructionKind::StringView {
                        loan,
                        access: Access::Borrow,
                        source,
                        start,
                        end,
                        error: None,
                    },
                    self.ty(expr),
                );
            }
            let string_field =
                (matches!(base.kind, ExprKind::Field { .. } | ExprKind::Index { .. })
                    && matches!(self.ty(base), Some(Type::String | Type::List(_))))
                    || self.box_depth(base) > 0;
            let receiver = if search || string_search || string_field {
                // Keep the receiver loan live across value evaluation.
                self.lower_read_receiver(base)?
            } else {
                self.lower_with_temporary_owner(base)?
            };
            // A static descriptor has no owner to borrow. Snapshot its address
            // before evaluating the index, including for a reference receiver.
            let embedded = matches!(self.operand_type(receiver), Some(Type::EmbeddedBytes))
                || matches!(self.operand_type(receiver), Some(Type::Reference { inner, .. }) if *inner == Type::EmbeddedBytes);
            let instruction = if embedded {
                let value = self.scalar(receiver)?;
                let source = read(self.owned(value)?);
                if string == Some(StrOp::Len) {
                    InstructionKind::StringLen { source }
                } else {
                    let index = self.lower_expr(&arguments[0])?;
                    InstructionKind::StringByteAt {
                        source,
                        offset: read(self.scalar(index)?),
                    }
                }
            } else if string_search {
                let needle = self.lower_read_receiver(&arguments[0])?;
                let start = if string == Some(StrOp::SplitNext) {
                    let value = self.lower_expr(&arguments[1])?;
                    let value = self.scalar(value)?;
                    Some(read(self.owned(value)?))
                } else {
                    None
                };
                InstructionKind::StringSearch {
                    source: read(receiver),
                    needle: read(needle),
                    start,
                    mode: match string {
                        Some(StrOp::StartsWith) => StringSearchMode::Prefix,
                        Some(StrOp::EndsWith) => StringSearchMode::Suffix,
                        Some(StrOp::SplitNext) => StringSearchMode::SplitNext,
                        Some(StrOp::Find) => StringSearchMode::Find,
                        _ => unreachable!("validated String search"),
                    },
                }
            } else if search {
                let value = self.lower_expr(&arguments[0])?;
                InstructionKind::CollectionSearch {
                    return_index: builtin == Some(BuiltinMethod::IndexOf),
                    source: read(receiver),
                    value: read(self.scalar(value)?),
                }
            } else if string == Some(StrOp::Len) {
                InstructionKind::StringLen {
                    source: read(receiver),
                }
            } else if builtin == Some(BuiltinMethod::ListLen) {
                InstructionKind::ListLen {
                    source: read(receiver),
                }
            } else if builtin == Some(BuiltinMethod::ListGet) {
                let receiver = if matches!(receiver.source, Source::Local(_)) {
                    receiver
                } else {
                    // An element of an outer List: hold the loan in a local.
                    let ty = self.operand_type(receiver)?;
                    let local = self.hidden_local("list element", ty, expr.span);
                    self.emit(
                        expr.span,
                        InstructionKind::Assign {
                            target: local,
                            value: consume(receiver),
                            initialize: true,
                        },
                        None,
                    );
                    op(Source::Local(local), expr.span)
                };
                let index = self.lower_expr(&arguments[0])?;
                InstructionKind::ListGet {
                    source: read(receiver),
                    index: read(self.scalar(index)?),
                }
            } else if string == Some(StrOp::Slice) {
                let source = read(self.borrow(receiver, Access::Borrow)?);
                let start = self.lower_expr(&arguments[0])?;
                let start = self.scalar(start)?;
                let start = read(self.owned(start)?);
                let end = self.lower_expr(&arguments[1])?;
                let end = read(self.scalar(end)?);
                InstructionKind::StringSlice { source, start, end }
            } else {
                // Keep the receiver loan live while evaluating the offset.
                let source = read(self.borrow(receiver, Access::Borrow)?);
                let offset = self.lower_expr(&arguments[0])?;
                let offset = read(self.scalar(offset)?);
                match string {
                    Some(StrOp::ByteAt) => InstructionKind::StringByteAt { source, offset },
                    Some(StrOp::ScalarAt) => InstructionKind::StringScalarAt { source, offset },
                    Some(StrOp::NextScalar) => InstructionKind::StringNextScalar { source, offset },
                    Some(StrOp::Boundary) => {
                        InstructionKind::StringIsCharBoundary { source, offset }
                    }
                    _ => unreachable!("validated String offset operation"),
                }
            };
            self.emit(expr.span, instruction, self.ty(expr))
        })();
        if result.is_some() {
            self.end_owned_locals(scope_start, expr.span);
        }
        self.owned_locals.truncate(scope_start);
        result
    }

    fn end_owned_locals(&mut self, from: usize, span: Span) {
        for index in (from..self.owned_locals.len()).rev() {
            let local = self.owned_locals[index];
            let end = match self.function.locals[local.0 as usize].ty {
                Type::List(_) | Type::Box(_) => InstructionKind::EndListLocal { local },
                Type::Struct(_) | Type::Enum(_) | Type::Array { .. } => {
                    InstructionKind::EndStructLocal { local }
                }
                _ => InstructionKind::EndStringLocal { local },
            };
            self.emit(span, end, None);
        }
    }

    fn preserve_scope_result(&mut self, value: Operand, from: usize) -> Option<Operand> {
        if matches!(value.source, Source::Local(local) if self.owned_locals[from..].contains(&local))
        {
            self.capture(consume(value))
        } else {
            Some(value)
        }
    }

    fn return_from_body(&mut self, returned: Option<Operand>, span: Span) {
        if let Some(current) = self.current {
            let returned = returned
                .and_then(|value| self.preserve_scope_result(value, 0))
                .map(consume);
            // Stage the return operand before the lexical loans' final uses
            // so the ownership checker sees any move of an iterated collection.
            let returned = if self
                .loops
                .iter()
                .any(|targets| targets.iterable_loan.is_some())
            {
                returned.and_then(|value| self.capture(value)).map(consume)
            } else {
                returned
            };
            self.use_iteration_loans();
            self.end_owned_locals(0, span);
            self.set_terminator(current, TerminatorKind::Return(returned), Some(span));
        }
    }

    /// An anonymous function: lower its body as a function of its own and
    /// produce its function value.
    fn lower_anonymous(
        &mut self,
        expr: &Expr,
        function: &memobits_syntax::AnonymousFunction,
    ) -> Option<Operand> {
        let node = expr as *const Expr as usize;
        let id = self
            .facts
            .anonymous_functions
            .iter()
            .find_map(|(address, id)| (*address == node).then_some(*id))
            .expect("checked anonymous function");
        let fact = self.anonymous.facts[&id];
        let captures = fact
            .anonymous
            .as_ref()
            .map(|info| info.captures.clone())
            .unwrap_or_default();
        let lowered = Function {
            path: CanonicalFunction {
                package: self.function.path.package.clone(),
                module: self.function.path.module.clone(),
                name: format!("{}$anonymous${}", self.function.path.name, id.0),
            },
            span: expr.span,
            signature: fact.signature.clone(),
            parameter_locals: fact
                .locals
                .iter()
                .take(function.parameters.len() + captures.len())
                .map(|local| local.id)
                .collect(),
            locals: fact
                .locals
                .iter()
                .map(|local| Local {
                    name: local.name.clone(),
                    ty: local.ty.clone(),
                    mutable: local.mutable,
                    kind: LocalKind::Ordinary,
                    span: local.span,
                })
                .collect(),
            values: Vec::new(),
            blocks: vec![IrBlock {
                parameters: Vec::new(),
                instructions: Vec::new(),
                terminator: Terminator {
                    span: None,
                    kind: TerminatorKind::Unreachable,
                },
            }],
            entry: BlockId(0),
        };
        let mut builder = Builder::new(
            lowered,
            fact,
            self.types,
            self.interpolations.clone(),
            self.anonymous,
        );
        builder.default_result = function.default_result.as_ref();
        builder.lower_body(&function.body);
        self.anonymous
            .lowered
            .borrow_mut()
            .insert(id.0, builder.function);
        let ty = self.ty(expr).expect("checked anonymous function type");
        if captures.is_empty() {
            return self.function_value(
                expr.span,
                InstructionKind::Constant(Constant::Function(id)),
                ty,
            );
        }
        if let Some(owned) = fact.anonymous.as_ref().and_then(|info| info.owned) {
            return self.lower_owned_closure(expr.span, id, &captures, owned);
        }
        // A closure: reference every captured variable of this function with
        // the access the closure holds, then create the function value.
        let mut references = Vec::new();
        for capture in &captures {
            let owner = op(Source::Local(capture.local), expr.span);
            let mut reference = self.borrow(owner, capture.access)?;
            reference.mode = access_mode(capture.access);
            references.push(reference);
        }
        self.function_value(
            expr.span,
            InstructionKind::ClosureNew {
                function: id,
                captures: references,
            },
            ty,
        )
    }

    /// An owned closure: move the captured variables into a heap environment
    /// (a variant of the environment enum of its function type, held in a box)
    /// and wrap the callable word with the owner of that box.
    fn lower_owned_closure(
        &mut self,
        span: Span,
        function: memobits_ir::FunctionId,
        captures: &[crate::types::CaptureFact],
        owned: crate::types::OwnedClosure,
    ) -> Option<Operand> {
        let wrapper = memobits_ir::TypeId(owned.wrapper);
        let enum_id = memobits_ir::TypeId(owned.env);
        let enum_ty = Type::Enum(enum_id);
        let box_ty = self.types[wrapper.0 as usize].fields[1].ty.clone();
        let field_types = self.types[enum_id.0 as usize].variants[owned.variant as usize]
            .payload
            .clone();
        let mut payload = Vec::new();
        for (capture, field_ty) in captures.iter().zip(&field_types) {
            let source = op(Source::Local(capture.local), span);
            payload.push(self.owned_captured(source, field_ty)?);
        }
        let value = self.emit(
            span,
            InstructionKind::EnumNew {
                ty: enum_id,
                variant: owned.variant,
                payload,
            },
            Some(enum_ty.clone()),
        )?;
        let staged = self.hidden_local("closure environment value", enum_ty, span);
        self.initialize_local(staged, consume(value), span);
        let empty = self.emit(span, InstructionKind::EmptyList, Some(box_ty.clone()))?;
        let environment = self.hidden_local("closure environment", box_ty, span);
        self.initialize_local(environment, consume(empty), span);
        self.emit(
            span,
            InstructionKind::ListPush {
                target: environment,
                value: consume(op(Source::Local(staged), span)),
            },
            None,
        );
        let scalar = self.types[wrapper.0 as usize].fields[0].ty.clone();
        let call = self.emit(
            span,
            InstructionKind::ClosureOwned {
                function,
                env: read(op(Source::Local(environment), span)),
                enum_ty: enum_id,
                variant: owned.variant,
            },
            Some(scalar),
        )?;
        self.wrap_function(
            call,
            wrapper,
            Some(consume(op(Source::Local(environment), span))),
            span,
        )
    }

    fn extract_consuming_self_fields(&mut self, span: Span) {
        if self.self_field_extractions.is_empty() {
            return;
        }
        let Some((&self_local, parameter)) =
            self.function.parameter_locals.first().and_then(|local| {
                self.function
                    .signature
                    .parameters
                    .first()
                    .map(|parameter| (local, parameter))
            })
        else {
            return;
        };
        if parameter.access != Access::Owned
            || self.function.locals[self_local.0 as usize].name != "self"
        {
            return;
        }
        let Type::Struct(type_id) = &self.function.locals[self_local.0 as usize].ty else {
            return;
        };
        let Some(definition) = self.types.get(type_id.0 as usize) else {
            return;
        };
        if definition.is_enum || definition.fields.is_empty() {
            return;
        }
        let fields = definition.fields.clone();
        for (index, field) in fields.iter().enumerate() {
            let mut base = op(Source::Local(self_local), span);
            base.mode = if index + 1 == fields.len() {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            let Some(extracted) = self.emit(
                span,
                InstructionKind::Extract {
                    base,
                    field: index as u32,
                },
                Some(field.ty.clone()),
            ) else {
                return;
            };
            let target = self.hidden_local("consuming self field", field.ty.clone(), span);
            self.initialize_local(target, consume(extracted), span);
            self.consuming_self_fields
                .insert(field.name.clone(), target);
        }
        self.owned_locals.retain(|local| *local != self_local);
    }

    /// Consume a temporary aggregate completely, preserving the selected field
    /// and cleaning up every other owning field exactly once.
    fn lower_temporary_field_extraction(
        &mut self,
        base: &Expr,
        name: &str,
        expression: &Expr,
    ) -> Option<Operand> {
        let span = expression.span;
        let source = if let ExprKind::Field { base: parent, name } = &base.kind {
            self.lower_temporary_field_extraction(parent, name, base)?
        } else {
            self.lower_expr(base)?
        };
        let source = if let Some(option) = self.temporary_field_unboxes.get(&self.id(base)).cloned()
        {
            let Type::Box(inner) = self.operand_type(source)? else {
                return None;
            };
            self.take_box_value(source, option, *inner, span)?
        } else {
            source
        };
        let Type::Struct(id) = self.operand_type(source)? else {
            return None;
        };
        let selected = self
            .tuple_projections
            .get(&(expression as *const Expr as usize))
            .map(|slot| *slot as usize)
            .or_else(|| struct_field_index(&self.types[id.0 as usize], name))?;
        let owner = self.hidden_local("temporary extracted owner", Type::Struct(id), span);
        self.initialize_local(owner, consume(source), span);
        self.extract_owned_field(owner, id, selected, span)
    }

    /// Retire an aggregate as a unit, including unselected heap fields.
    fn extract_owned_field(
        &mut self,
        owner: LocalId,
        id: memobits_ir::TypeId,
        selected: usize,
        span: Span,
    ) -> Option<Operand> {
        let fields = self.types[id.0 as usize].fields.clone();
        let mut result = None;
        for (index, field) in fields.iter().enumerate() {
            let mut source = op(Source::Local(owner), span);
            source.mode = if index + 1 == fields.len() {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            let extracted = self.emit(
                span,
                InstructionKind::Extract {
                    base: source,
                    field: index as u32,
                },
                Some(field.ty.clone()),
            )?;
            let local = self.hidden_local(
                if index == selected {
                    "temporary extracted field"
                } else {
                    "discarded temporary field"
                },
                field.ty.clone(),
                span,
            );
            self.initialize_local(local, consume(extracted), span);
            if index == selected {
                result = Some(local);
            }
        }
        self.owned_locals.retain(|local| *local != owner);
        Some(op(Source::Local(result?), span))
    }

    fn lower_default_result(&mut self) -> Option<Operand> {
        let default = self.default_result.take()?;
        let value = self.lower_expr(default);
        self.default_result = Some(default);
        value
    }

    fn lower_body(&mut self, body: &Block) {
        self.extract_consuming_self_fields(body.span);
        let value = self.lower_block(body);
        let result = self.function.signature.result.as_ref().clone();
        let valueless = body
            .tail
            .as_deref()
            .is_none_or(|tail| self.ty(tail) == Some(Type::Primitive(Primitive::Unit)));
        let value = if valueless && self.current.is_some() {
            if self.default_result.is_some() {
                self.lower_default_result()
            } else {
                value
            }
        } else {
            value
        };
        let returned = if result == Type::Primitive(Primitive::Unit) {
            None
        } else {
            value.and_then(|value| self.owned_result(value, &result))
        };
        self.return_from_body(returned, body.span);
    }

    /// Fresh owner literals need a whole local before the return capture.
    fn is_owner_result_literal(&self, value: Operand, result: &Type) -> bool {
        if !matches!(result, Type::List(_) | Type::Struct(_)) || !self.owns_storage(result) {
            return false;
        }
        let (Source::Value(id), Some(current)) = (value.source, self.current) else {
            return false;
        };
        self.function.blocks[current.0 as usize]
            .instructions
            .iter()
            .rev()
            .find(|instruction| instruction.output == Some(id))
            .is_some_and(|instruction| {
                matches!(
                    instruction.kind,
                    InstructionKind::EmptyList | InstructionKind::StructNew { .. }
                )
            })
    }
    /// Stage fresh calls, owning struct literals and empty Lists in a whole
    /// local for both explicit returns and function tails.
    fn owned_result(&mut self, value: Operand, result: &Type) -> Option<Operand> {
        let value = self.stage_fresh_call(value, result, self.function.span);
        let value = self.owned_to(value, result)?;

        if self.is_owner_result_literal(value, result) {
            let staged = self.hidden_local("result value", result.clone(), self.function.span);
            self.initialize_local(staged, value, self.function.span);
            return Some(consume(op(Source::Local(staged), self.function.span)));
        }
        Some(value)
    }

    fn lower_block(&mut self, block: &Block) -> Option<Operand> {
        self.lower_block_with(block, None)
    }
    /// Lower a block. With a value sink the tail moves into the sink's hidden
    /// local before the block's own locals are released, and a unit
    /// placeholder stands for "delivered".
    fn lower_block_with(
        &mut self,
        block: &Block,
        sink: Option<&(LocalId, Type)>,
    ) -> Option<Operand> {
        let scope_start = self.owned_locals.len();
        for statement in &block.statements {
            if self.current.is_none() {
                break;
            }
            match &statement.kind {
                StatementKind::Binding { value, .. } => {
                    if let ExprKind::Call {
                        callee, arguments, ..
                    } = &value.kind
                    {
                        if let ExprKind::Field { base, .. } = &callee.kind {
                            if self.is_concat_call(value) {
                                self.lower_concat_initializer(
                                    self.local(statement),
                                    base,
                                    &arguments[0],
                                    value.span,
                                );
                                continue;
                            }
                        }
                    }
                    let rhs = self.lower_expr(value);
                    if let Some(rhs) = rhs {
                        let target = self.local(statement);
                        let ty = self.function.locals[target.0 as usize].ty.clone();
                        if matches!(value.kind, ExprKind::Function(_))
                            && self.closure_wrapper(&ty).is_some()
                        {
                            // A second-class closure may be lent to a `share fn`
                            // parameter; the checker never lets it be assigned.
                            self.function.locals[target.0 as usize].mutable = true;
                        }
                        if let Some(rhs) = self.owned_to(rhs, &ty) {
                            self.initialize_local(target, rhs, statement.span);
                        }
                    }
                }
                StatementKind::Destructure { fields, value, .. } => {
                    self.lower_destructure(fields, value);
                }
                StatementKind::TupleDestructure {
                    elements, value, ..
                } => self.lower_tuple_destructure(elements, value),
                StatementKind::Assign {
                    target,
                    operator,
                    value,
                } => {
                    if operator == "??=" {
                        self.lower_optional_assignment(statement.span, target, value);
                        continue;
                    }
                    if matches!(target.kind, ExprKind::Index { .. } | ExprKind::Field { .. })
                        || (self.is_whole_owner_overwrite(target, operator)
                            && matches!(self.path(target), PathTarget::Local(local)
                                if self.is_reference_place(local)))
                        || (operator != "="
                            && self.selected_assignments.contains_key(&self.id(target)))
                    {
                        self.lower_place_assign(statement.span, target, operator, value);
                        continue;
                    }
                    let PathTarget::Local(local) = self.path(target) else {
                        unreachable!("checked assignment")
                    };
                    if self.is_whole_owner_overwrite(target, operator)
                        && !self.is_reference_place(local)
                    {
                        // Whole-owner reassignment: the right-hand side is
                        // staged completely first (it may move or read the
                        // old value; an early exit leaves the local intact),
                        // then the assignment releases whatever the local
                        // still owns exactly once and installs the new value.
                        let scope_start = self.owned_locals.len();
                        if let Some(place_ty) = self.ty(target) {
                            if let Some(staged) = self.stage_replacement(value, &place_ty) {
                                self.replace_local(
                                    local,
                                    consume(op(Source::Local(staged), value.span)),
                                    target.span,
                                    statement.span,
                                );
                                self.end_owned_locals(scope_start, statement.span);
                            }
                        }
                        self.owned_locals.truncate(scope_start);
                        continue;
                    }
                    if self.is_concat_call(value) {
                        if let ExprKind::Call {
                            callee, arguments, ..
                        } = &value.kind
                        {
                            if let ExprKind::Field { base, .. } = &callee.kind {
                                let staged = self.hidden_local(
                                    "String replacement",
                                    Type::String,
                                    value.span,
                                );
                                let scope_start = self.owned_locals.len();
                                if self
                                    .lower_concat_initializer(
                                        staged,
                                        base,
                                        &arguments[0],
                                        value.span,
                                    )
                                    .is_some()
                                {
                                    self.replace_local(
                                        local,
                                        consume(op(Source::Local(staged), value.span)),
                                        target.span,
                                        statement.span,
                                    );
                                    self.end_owned_locals(scope_start, statement.span);
                                    self.owned_locals.truncate(scope_start);
                                }
                                continue;
                            }
                        }
                    }
                    let previous = (operator != "=").then(|| op(Source::Local(local), target.span));
                    let previous = previous
                        .and_then(|operand| self.scalar(operand))
                        .and_then(|operand| self.capture(operand));
                    let rhs = self
                        .lower_expr(value)
                        .and_then(|operand| self.scalar(operand));
                    if let Some(rhs) = rhs {
                        let assigned = if operator == "=" {
                            rhs
                        } else {
                            let ty = match self.function.locals[local.0 as usize].ty.clone() {
                                Type::Reference { inner, .. } => *inner,
                                ty => ty,
                            };
                            self.emit(
                                statement.span,
                                InstructionKind::Binary {
                                    op: binary_op(operator),
                                    left: read(previous.expect("compound old value captured")),
                                    right: read(rhs),
                                },
                                Some(ty),
                            )
                            .expect("live compound result")
                        };
                        let Some(assigned) = self.owned(assigned) else {
                            continue;
                        };
                        self.replace_local(local, assigned, target.span, statement.span);
                    }
                }
                StatementKind::Expression(expr) => {
                    self.lower_expression_statement(expr);
                }
                StatementKind::Return(value) => {
                    let returned = match value {
                        Some(expr) => {
                            let result = self.function.signature.result.as_ref().clone();
                            self.lower_expr(expr)
                                .and_then(|value| self.owned_result(value, &result))
                        }
                        None => {
                            let result = self.function.signature.result.as_ref().clone();
                            self.lower_default_result()
                                .and_then(|value| self.owned_result(value, &result))
                        }
                    };
                    self.return_from_body(returned, statement.span);
                }
                StatementKind::MultipleAssign(group) => {
                    let start = self.owned_locals.len();
                    if self.lower_multiple_assign(group).is_some() {
                        self.end_owned_locals(start, group.span);
                    }
                    self.owned_locals.truncate(start);
                }
                StatementKind::Loop(body) => self.lower_loop(body, statement.span),
                StatementKind::LoopIf { condition, body } => {
                    self.lower_loop_if(condition, body, statement.span);
                }
                StatementKind::ForEach { items, body, .. } => {
                    self.lower_for_each(statement, items, body);
                }
                StatementKind::RangeLoop {
                    start,
                    end,
                    inclusive,
                    body,
                    ..
                } => {
                    self.lower_range_loop(statement, start, end, *inclusive, body);
                }
                StatementKind::Break(depth) | StatementKind::Continue(depth) => {
                    let index = self.loops.len() - 1 - depth;
                    let targets = &mut self.loops[index];
                    let target = if matches!(statement.kind, StatementKind::Break(_)) {
                        targets.had_break = true;
                        targets.exit
                    } else {
                        targets.header
                    };
                    let start = targets.scope_start;
                    // The destination may be outside the scope that owns an
                    // inner iterable. Finish its loan before ending that scope.
                    self.use_iteration_loans();
                    self.end_owned_locals(start, statement.span);
                    self.set_terminator(
                        self.current.expect("live loop jump"),
                        TerminatorKind::Goto(Edge {
                            target,
                            arguments: Vec::new(),
                        }),
                        Some(statement.span),
                    );
                }
            }
        }
        let value = if self.current.is_some() {
            match (block.tail.as_deref(), sink) {
                (Some(tail), Some(sink)) => self
                    .lower_branch_into(tail, sink)
                    .and_then(|()| self.unit(block.span)),
                (Some(tail), None) => self.lower_expr(tail),
                (None, _) => self.unit(block.span),
            }
        } else {
            None
        };
        // Keep a block-local tail as a whole owner until its consumer moves
        // it. Only a function return needs a capture. Move its cleanup into
        // the parent scope without reordering the other locals.
        let mut cleanup_start = scope_start;
        if let Some(Operand {
            source: Source::Local(local),
            ..
        }) = value
        {
            let locals = &mut self.owned_locals[scope_start..];
            if let Some(index) = locals.iter().position(|id| *id == local) {
                locals[..=index].rotate_right(1);
                cleanup_start += 1;
            }
        }
        if self.current.is_some() {
            self.end_owned_locals(cleanup_start, block.span);
        }
        self.owned_locals.truncate(cleanup_start);
        value
    }
    /// Address one element of an array operand. The bounds check is part of the
    /// instruction; the result is a reference with the requested access.
    fn element_addr(
        &mut self,
        mut array: Operand,
        position: Operand,
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        let element = self.array_element(array);
        let loan = LoanId(self.next_loan);
        self.next_loan += 1;
        array.mode = access_mode(access);
        let mut reference = self.emit(
            span,
            InstructionKind::ElementAddr {
                bounds_proven: false,
                loan,
                base: array,
                index: read(position),
                access,
            },
            Some(Type::Reference {
                access,
                inner: element,
            }),
        )?;
        reference.mode = access_mode(access);
        Some(reference)
    }
    /// Element type of an array owner or of a reference to an array.
    fn array_element(&self, array: Operand) -> Box<Type> {
        match self.operand_type(array) {
            Some(Type::Array { element, .. } | Type::List(element) | Type::Box(element)) => element,
            Some(Type::Reference { inner, .. }) => match *inner {
                Type::Array { element, .. } | Type::List(element) | Type::Box(element) => element,
                _ => unreachable!("checked array index base"),
            },
            _ => unreachable!("checked array index base"),
        }
    }
    /// Evaluate the root and every index of a projection chain such as
    /// `a[i].pts[j].x` left to right, each index captured at its evaluation
    /// point. No address is formed yet, so index effects precede any bounds
    /// check and the right-hand side of a write.
    fn lower_place(&mut self, expr: &Expr) -> Option<(Operand, Vec<Projection>)> {
        if matches!(expr.kind, ExprKind::Path(_)) {
            return Some((self.lower_expr(expr)?, Vec::new()));
        }
        let (base, step) = match &expr.kind {
            ExprKind::Index { base, .. } => (base, None),
            ExprKind::Field { base, name } => (base, Some(name)),
            _ => unreachable!("checked projection place"),
        };
        let (root, mut projections) =
            if matches!(base.kind, ExprKind::Index { .. } | ExprKind::Field { .. }) {
                self.lower_place(base)?
            } else if matches!(self.ty(base), Some(Type::Reference { .. })) {
                // Preserve the loan when projecting through a reference result.
                (self.lower_expr(base)?, Vec::new())
            } else if base.kind.is_range()
                || matches!(
                    base.kind,
                    ExprKind::Call { .. }
                        | ExprKind::Struct { .. }
                        | ExprKind::Tuple(_)
                        | ExprKind::Array(_)
                        | ExprKind::RepeatArray { .. }
                        | ExprKind::If { .. }
                        | ExprKind::Match { .. }
                        | ExprKind::Block(_)
                )
            {
                let value = self.lower_expr(base)?;
                let ty = self.operand_type(value)?;
                let owner = self.hidden_local("temporary projection owner", ty, base.span);
                self.initialize_local(owner, consume(value), base.span);
                (op(Source::Local(owner), base.span), Vec::new())
            } else {
                (self.lower_expr(base)?, Vec::new())
            };
        for _ in 0..self.box_depth(base) {
            projections.push(Projection::Deref);
        }
        match (&expr.kind, step) {
            (ExprKind::Index { index, .. }, _) => {
                let position = self.lower_expr(index)?;
                let position = self.scalar(position)?;
                let statically_known = matches!(
                    index.kind,
                    ExprKind::Number(_) | ExprKind::TypedNumber { .. }
                );
                projections.push(Projection::Index(self.capture(position)?, statically_known));
            }
            (_, Some(name)) => {
                if let Some(slot) = self.tuple_projections.get(&(expr as *const Expr as usize)) {
                    projections.push(Projection::FieldSlot(*slot));
                } else {
                    projections.push(Projection::Field(name.clone()));
                }
            }
            _ => unreachable!(),
        }
        Some((root, projections))
    }
    /// Chain of checked element and field addresses from `root` through
    /// `projections`. Every level carries `access`, so a write needs `Share`
    /// references down to the target.
    fn address_chain(
        &mut self,
        root: Operand,
        projections: &[Projection],
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        let mut current = root;
        for projection in projections {
            current = match projection {
                Projection::Index(position, _) => {
                    self.element_addr(current, *position, access, span)?
                }
                Projection::Field(name) => self.field_addr(current, name, access, span)?,
                Projection::FieldSlot(slot) => {
                    self.field_addr_slot(current, *slot, access, span)?
                }
                Projection::Deref => {
                    let zero = self.constant(
                        span,
                        Constant::Integer("0".into()),
                        Type::Primitive(Primitive::U32),
                    )?;
                    self.element_addr(current, zero, access, span)?
                }
            };
        }
        Some(current)
    }
    fn load_element(&mut self, reference: Operand, span: Span) -> Option<Operand> {
        let Some(Type::Reference { inner, .. }) = self.operand_type(reference) else {
            unreachable!("element address is a reference")
        };
        if self.is_copy_enum(Some(&inner)) {
            // A payload-free enum element is copied out of its owner.
            let mut source = reference;
            source.mode = UseMode::Read;
            return self.emit(span, InstructionKind::Copy { source }, Some(*inner));
        }
        self.load(reference, *inner, span)
    }
    fn lower_multiple_assign(&mut self, group: &Block) -> Option<()> {
        // Keep each staged owner live while the remaining expressions run.
        // Return, break and continue therefore use normal scope cleanup.
        let mut staged = Vec::with_capacity(group.statements.len());
        for item in &group.statements {
            let StatementKind::Assign { target, value, .. } = &item.kind else {
                unreachable!("parser builds assignment groups from plain assignments")
            };
            let ty = match self.ty(target)? {
                Type::Reference { inner, .. } => *inner,
                ty => ty,
            };
            let local = self.stage_replacement(value, &ty)?;
            staged.push((target, local));
        }
        // Snapshot indices before any write, including i in i, a[i] = ...
        let mut places = Vec::with_capacity(staged.len());
        for (target, local) in staged {
            let (root, positions) = self.lower_place(target)?;
            places.push((target.span, root, positions, local));
        }
        for (span, root, positions, staged) in places {
            let ty = &self.function.locals[staged.0 as usize].ty;
            let needs_swap = matches!(ty, Type::String | Type::List(_) | Type::Box(_))
                || self.is_string_owner_struct(ty)
                || self.closure_wrapper(ty).is_some();
            let value = consume(op(Source::Local(staged), span));
            if positions.is_empty() {
                if let Source::Local(local) = root.source {
                    if !needs_swap
                        || !matches!(
                            self.function.locals[local.0 as usize].ty,
                            Type::Reference { .. }
                        )
                    {
                        self.replace_local(local, value, span, group.span);
                        continue;
                    }
                }
            }
            if needs_swap {
                self.swap_into_place(root, &positions, staged, span)?;
            } else {
                let reference = self.place_reference(root, &positions, Access::Share, span)?;
                self.emit(span, InstructionKind::Store { reference, value }, None);
            }
        }
        Some(())
    }

    /// Hold one checked place across the tag test and lazy initialization.
    fn lower_optional_assignment(&mut self, span: Span, target: &Expr, value: &Expr) -> Option<()> {
        let (root, positions) = self.lower_place(target)?;
        let place = self.place_reference(root, &positions, Access::Share, target.span)?;
        let Type::Reference { inner, .. } = self.operand_type(place)? else {
            return None;
        };
        let Type::Enum(id) = *inner else { return None };
        let mut base = place;
        base.mode = UseMode::Borrow;
        let tag = self.emit(
            span,
            InstructionKind::EnumTag { base },
            Some(Type::Primitive(Primitive::U32)),
        )?;
        let missing = self.new_block();
        let done = self.new_block();
        let edge = |target| Edge {
            target,
            arguments: vec![],
        };
        self.finish(
            self.current?,
            TerminatorKind::Switch {
                tag: read(tag),
                ty: id,
                targets: vec![(0, edge(done)), (1, edge(missing))],
                default: None,
            },
            Some(span),
        );
        self.current = Some(missing);
        let scope = self.owned_locals.len();
        if let Some(some) = self.construct_variant(value.span, id, 0, std::slice::from_ref(value)) {
            if self.owns_storage(&Type::Enum(id)) {
                let staged = self.hidden_local("optional assignment", Type::Enum(id), span);
                self.initialize_local(staged, consume(some), span);
                let other = self.place_reference(
                    op(Source::Local(staged), span),
                    &[],
                    Access::Share,
                    span,
                )?;
                self.emit(
                    span,
                    InstructionKind::SwapPlaces {
                        left: place,
                        right: other,
                    },
                    None,
                );
            } else {
                self.emit(
                    span,
                    InstructionKind::Store {
                        reference: place,
                        value: consume(some),
                    },
                    None,
                );
            }
            self.end_owned_locals(scope, span);
            self.goto(done, vec![], span);
        }
        self.owned_locals.truncate(scope);
        self.current = Some(done);
        Some(())
    }

    /// `a[i] = v`, `p.x = v`, `a[i].pts[j] += v` and every other projection
    /// chain, plain or compound. The root and every index are evaluated and
    /// captured first, then the right-hand side; the checked address chain and
    /// the store are adjacent, so a bounds trap fires after the right-hand
    /// side's effects. A compound write reads the place first. A
    /// whole-aggregate target (`l.a = P { .. }`, `m[i] = [..]`) stores the
    /// consumed aggregate with a memory copy.
    fn lower_place_assign(
        &mut self,
        span: Span,
        target: &Expr,
        operator: &str,
        value: &Expr,
    ) -> Option<()> {
        let (root, positions) = self.lower_place(target)?;
        if operator != "=" {
            if let Some(selected) = self.selected_assignments.get(&self.id(target)).copied() {
                let scope_start = self.owned_locals.len();
                let result = (|| {
                    // Capture the narrowest safely addressable owner before RHS.
                    // Field projections do not trap; the first index does.
                    let first_index = positions
                        .iter()
                        .position(|projection| matches!(projection, Projection::Index(_, false)));
                    let (receiver, delayed_index) = if let Some(index) = first_index {
                        let prefix = &positions[..index];
                        let array_owner = if prefix.is_empty() {
                            self.borrow(root, Access::Share)?
                        } else {
                            self.address_chain(root, prefix, Access::Share, target.span)?
                        };
                        (array_owner, Some(index))
                    } else if positions.is_empty() {
                        (self.borrow(root, Access::Share)?, None)
                    } else {
                        (
                            self.address_chain(root, &positions, Access::Share, target.span)?,
                            None,
                        )
                    };
                    let rhs = self.lower_expr(value)?;
                    // Forming the indexed address after RHS keeps bounds traps
                    // after RHS effects and lets early return skip the access.
                    let receiver = if let Some(index) = delayed_index {
                        self.address_chain(
                            receiver,
                            &positions[index..],
                            Access::Share,
                            target.span,
                        )?
                    } else {
                        receiver
                    };
                    let receiver =
                        self.lower_selected_argument(receiver, &selected.signature.parameters[0])?;
                    let rhs =
                        self.lower_selected_argument(rhs, &selected.signature.parameters[1])?;
                    self.emit(
                        span,
                        InstructionKind::Call {
                            callee: read(op(Source::Function(selected.function), span)),
                            arguments: vec![receiver, rhs],
                        },
                        Some(selected.signature.result.as_ref().clone()),
                    )?;
                    Some(())
                })();
                if result.is_some() {
                    self.end_owned_locals(scope_start, span);
                }
                self.owned_locals.truncate(scope_start);
                return result;
            }
        }
        if operator == "=" {
            if let Some((local, field)) = self.local_string_field(target, root) {
                if matches!(value.kind, ExprKind::Path(_) | ExprKind::StringLiteral(_))
                    || self.is_fresh_string(value)
                {
                    // Stage the RHS before the write so it can borrow the old field.
                    let scope_start = self.owned_locals.len();
                    let Some(rhs) = self.lower_with_temporary_owner(value) else {
                        self.owned_locals.truncate(scope_start);
                        return None;
                    };
                    let rhs = if matches!(value.kind, ExprKind::StringLiteral(_)) {
                        let staged =
                            self.hidden_local("String field replacement", Type::String, value.span);
                        self.initialize_local(staged, consume(rhs), value.span);
                        op(Source::Local(staged), value.span)
                    } else {
                        rhs
                    };
                    self.emit(
                        span,
                        InstructionKind::ReplaceStringField {
                            target: local,
                            field,
                            value: consume(rhs),
                        },
                        None,
                    );
                    self.end_owned_locals(scope_start, span);
                    self.owned_locals.truncate(scope_start);
                    return Some(());
                }
            }
        }
        if operator == "=" {
            if let Some(place_ty) = self.ty(target).map(|ty| match ty {
                Type::Reference { inner, .. } if matches!(target.kind, ExprKind::Path(_)) => *inner,
                ty => ty,
            }) {
                if matches!(place_ty, Type::String | Type::List(_) | Type::Box(_))
                    || self.is_string_owner_struct(&place_ty)
                    || self.closure_wrapper(&place_ty).is_some()
                {
                    // Owning overwrite: stage the value first (it may read the
                    // old one), exchange it into the place, then release what
                    // came out exactly once.
                    let scope_start = self.owned_locals.len();
                    let result = (|| {
                        let staged = self.stage_replacement(value, &place_ty)?;
                        self.swap_into_place(root, &positions, staged, span)
                    })();
                    if result.is_some() {
                        self.end_owned_locals(scope_start, span);
                    }
                    self.owned_locals.truncate(scope_start);
                    return result;
                }
            }
        }
        let previous = if operator == "=" {
            None
        } else {
            let reference = self.address_chain(root, &positions, Access::Borrow, span)?;
            Some(self.load_element(reference, span)?)
        };
        let rhs = self.lower_expr(value)?;
        let rhs = self.scalar(rhs)?;
        let assigned = match previous {
            None => rhs,
            Some(previous) => {
                let element = self
                    .operand_type(previous)
                    .expect("compound element read is a value");
                self.emit(
                    span,
                    InstructionKind::Binary {
                        op: binary_op(operator),
                        left: read(previous),
                        right: read(rhs),
                    },
                    Some(element),
                )?
            }
        };
        let assigned = self.owned(assigned)?;
        let reference = self.address_chain(root, &positions, Access::Share, span)?;
        self.emit(
            span,
            InstructionKind::Store {
                reference,
                value: assigned,
            },
            None,
        );
        Some(())
    }
    /// A reference writes through to an existing place. A mutable owned
    /// parameter, like a local, can also be initialized again after a move.
    fn is_reference_place(&self, local: LocalId) -> bool {
        matches!(
            self.function.locals[local.0 as usize].ty,
            Type::Reference { .. }
        )
    }
    /// `x = value` on a whole local (or `share` parameter) of a struct, tuple,
    /// enum, array or function value that owns heap data. Stage the RHS
    /// before replacing the previous owner, as for fields and elements.
    fn is_whole_owner_overwrite(&self, target: &Expr, operator: &str) -> bool {
        if operator != "=" || !matches!(target.kind, ExprKind::Path(_)) {
            return false;
        }
        let PathTarget::Local(local) = self.path(target) else {
            return false;
        };
        match &self.function.locals[local.0 as usize].ty {
            // Assignment through a mutable handle replaces the referent.
            // Keep the handle bound to the same place throughout the swap.
            Type::Reference {
                access: Access::Share,
                inner,
            } => self.owns_storage(inner),
            ty => self.is_string_owner_struct(ty) || self.closure_wrapper(ty).is_some(),
        }
    }
    /// Reference to a place: the projection chain's checked address, or a
    /// whole-local borrow when the place is a bare local.
    fn place_reference(
        &mut self,
        root: Operand,
        positions: &[Projection],
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        let mut reference = if positions.is_empty() {
            self.borrow(root, access)?
        } else {
            self.address_chain(root, positions, access, span)?
        };
        reference.mode = access_mode(access);
        Some(reference)
    }
    /// Evaluate the replacement value into a fresh hidden owner local that the
    /// place will exchange with. The local is registered for cleanup.
    fn stage_replacement(&mut self, value: &Expr, place_ty: &Type) -> Option<LocalId> {
        let scope_start = self.owned_locals.len();
        let span = value.span;
        if matches!(value.kind, ExprKind::If { .. } | ExprKind::Match { .. })
            && (matches!(place_ty, Type::String | Type::List(_) | Type::Box(_))
                || self.is_string_owner_struct(place_ty))
        {
            // Branch values move into the hidden local from inside each
            // branch; nothing heap-typed crosses the join.
            let staged = self.hidden_local("replacement value", place_ty.clone(), span);
            self.value_sink = Some((staged, place_ty.clone()));
            let result = self.lower_expr(value);
            self.value_sink = None;
            result?;
            self.owned_locals.push(staged);
            return Some(staged);
        }
        let rhs = if place_ty.is_scalar() {
            let rhs = self.lower_expr(value)?;
            let rhs = self.scalar(rhs)?;
            self.owned(rhs)?
        } else if *place_ty == Type::String && self.is_fresh_string(value) {
            self.lower_with_temporary_owner(value)?
        } else if !matches!(value.kind, ExprKind::Path(_))
            && self.is_string_transport_owner(place_ty)
        {
            self.owned_element(value, place_ty)?
        } else if !matches!(value.kind, ExprKind::Path(_))
            && matches!(place_ty, Type::Enum(_))
            && self.is_string_owner_struct(place_ty)
        {
            // A heap-owning enum (`string?`, `Box<T>?`) from a call is bound
            // to its hidden call-result local, which is the staged value: a
            // single replacement value has no element order to preserve, so
            // it is not captured again (`head = push(head, value)`).
            let rhs = self.lower_expr(value)?;
            let rhs = self.stage_fresh_call(rhs, place_ty, span);
            if matches!(rhs.source, Source::Local(_)) {
                rhs
            } else {
                self.owned_to(rhs, place_ty)?
            }
        } else {
            let rhs = self.lower_expr(value)?;
            self.owned_to(rhs, place_ty)?
        };
        if let Source::Local(local) = rhs.source {
            if self.owned_locals[scope_start..].contains(&local) {
                return Some(local);
            }
        }
        let staged = self.hidden_local("replacement value", place_ty.clone(), span);
        self.initialize_local(staged, consume(rhs), span);
        Some(staged)
    }
    /// Exchange the place with the staged local. Index paths were evaluated
    /// and captured earlier; the checked address is formed last, after the
    /// right-hand side.
    fn swap_into_place(
        &mut self,
        root: Operand,
        positions: &[Projection],
        staged: LocalId,
        span: Span,
    ) -> Option<()> {
        let place = self.place_reference(root, positions, Access::Share, span)?;
        let other = self.borrow(op(Source::Local(staged), span), Access::Share)?;
        let mut other = other;
        other.mode = UseMode::Share;
        self.emit(
            span,
            InstructionKind::SwapPlaces {
                left: place,
                right: other,
            },
            None,
        );
        Some(())
    }
    /// `replace(place, value)`: value first, then the checked address, then a
    /// bitwise exchange; the old value is the result and is not released.
    fn lower_replace(&mut self, expr: &Expr, arguments: &[Expr]) -> Option<Operand> {
        let place_ty = self.ty(expr)?;
        let (root, positions) = self.lower_place(&arguments[0])?;
        let staged = self.stage_replacement(&arguments[1], &place_ty)?;
        self.swap_into_place(root, &positions, staged, expr.span)?;
        let old = op(Source::Local(staged), expr.span);
        if place_ty.is_scalar() {
            self.owned(old)
        } else {
            Some(consume(old))
        }
    }
    /// `swap(a, b)`: both place paths are evaluated left to right, then both
    /// checked addresses are formed and their values exchanged.
    fn lower_swap(&mut self, expr: &Expr, arguments: &[Expr]) -> Option<Operand> {
        let (left_root, left_positions) = self.lower_place(&arguments[0])?;
        let (right_root, right_positions) = self.lower_place(&arguments[1])?;
        let left = self.place_reference(left_root, &left_positions, Access::Share, expr.span)?;
        let right = self.place_reference(right_root, &right_positions, Access::Share, expr.span)?;
        self.emit(expr.span, InstructionKind::SwapPlaces { left, right }, None);
        self.unit(expr.span)
    }
    fn local_string_field(&self, target: &Expr, root: Operand) -> Option<(LocalId, u32)> {
        let (ExprKind::Field { base, name }, Source::Local(local)) = (&target.kind, root.source)
        else {
            return None;
        };
        let binding = &self.function.locals[local.0 as usize];
        let id = match &binding.ty {
            Type::Struct(id)
                if binding.mutable && !self.function.parameter_locals.contains(&local) =>
            {
                *id
            }
            Type::Reference {
                access: Access::Share,
                inner,
            } if self.function.parameter_locals.contains(&local) => {
                let Type::Struct(id) = inner.as_ref() else {
                    return None;
                };
                let position = self
                    .function
                    .parameter_locals
                    .iter()
                    .position(|parameter| *parameter == local)?;
                if self.function.signature.parameters[position].access != Access::Share {
                    return None;
                }
                *id
            }
            _ => return None,
        };
        if !matches!(base.kind, ExprKind::Path(_)) {
            return None;
        }
        let definition = &self.types[id.0 as usize];
        struct_field_index(definition, name)
            .filter(|field| definition.fields[*field].ty == Type::String)
            .map(|field| (local, field as u32))
    }

    /// Address one field of a struct owner or of a reference to a struct. The
    /// result is a reference with the requested access.
    fn field_addr(
        &mut self,
        owner: Operand,
        field_name: &str,
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        let id = match self.operand_type(owner) {
            Some(Type::Struct(id)) => id,
            Some(Type::Reference { inner, .. }) => match *inner {
                Type::Struct(id) => id,
                _ => unreachable!("checked struct field base"),
            },
            _ => unreachable!("checked struct field base"),
        };
        let definition = &self.types[id.0 as usize];
        let index = struct_field_index(definition, field_name).expect("checked struct field");
        self.field_addr_index(owner, index, access, span)
    }
    fn field_addr_slot(
        &mut self,
        owner: Operand,
        slot: u32,
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        self.field_addr_index(owner, slot as usize, access, span)
    }
    fn field_addr_index(
        &mut self,
        mut owner: Operand,
        index: usize,
        access: Access,
        span: Span,
    ) -> Option<Operand> {
        let id = match self.operand_type(owner) {
            Some(Type::Struct(id)) => id,
            Some(Type::Reference { inner, .. }) => match *inner {
                Type::Struct(id) => id,
                _ => unreachable!("checked struct field base"),
            },
            _ => unreachable!("checked struct field base"),
        };
        let definition = &self.types[id.0 as usize];
        let field_type = definition.fields[index].ty.clone();
        let loan = LoanId(self.next_loan);
        self.next_loan += 1;
        owner.mode = access_mode(access);
        let mut reference = self.emit(
            span,
            InstructionKind::FieldAddr {
                loan,
                base: owner,
                field: index as u32,
                access,
            },
            Some(Type::Reference {
                access,
                inner: Box::new(field_type),
            }),
        )?;
        reference.mode = access_mode(access);
        Some(reference)
    }
    fn hidden_local(&mut self, name: &str, ty: Type, span: Span) -> LocalId {
        self.hidden_local_of_kind(name, ty, span, LocalKind::Ordinary)
    }
    fn hidden_local_of_kind(
        &mut self,
        name: &str,
        ty: Type,
        span: Span,
        kind: LocalKind,
    ) -> LocalId {
        let id = LocalId(self.function.locals.len() as u32);
        self.function.locals.push(Local {
            name: name.into(),
            ty,
            mutable: true,
            kind,
            span,
        });
        id
    }
    /// `[expr; N]`. Zero evaluates nothing and one evaluates once without a
    /// loop. Larger counts always lower to a loop over a hidden zeroed
    /// accumulator and a hidden counter, so the IR size does not depend on N and
    /// an owned element expression is a repeated move that ownership rejects.
    fn lower_loop(&mut self, body: &Block, span: Span) {
        let header = self.new_block();
        let exit = self.new_block();
        self.goto(header, Vec::new(), span);
        self.current = Some(header);
        let had_break = self.lower_loop_body(body, header, exit, None);
        self.current = had_break.then_some(exit);
    }

    fn lower_loop_if(&mut self, condition: &Expr, body: &Block, span: Span) -> Option<()> {
        let header = self.new_block();
        let entry = self.new_block();
        let exit = self.new_block();
        self.goto(header, Vec::new(), span);
        self.current = Some(header);
        let scope_start = self.owned_locals.len();
        let cond_value = self.lower_expr(condition)?;
        let cond_value = self.scalar(cond_value)?;
        self.end_owned_locals(scope_start, condition.span);
        let current = self.current?;
        self.finish(
            current,
            TerminatorKind::Branch {
                condition: read(cond_value),
                then_edge: Edge {
                    target: entry,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: exit,
                    arguments: Vec::new(),
                },
            },
            Some(condition.span),
        );
        self.current = Some(entry);
        let _had_break = self.lower_loop_body(body, header, exit, None);
        self.current = Some(exit);
        Some(())
    }

    fn lower_loop_body(
        &mut self,
        body: &Block,
        header: BlockId,
        exit: BlockId,
        iterable_loan: Option<Operand>,
    ) -> bool {
        self.loops.push(LoopTargets {
            header,
            exit,
            had_break: false,
            scope_start: self.owned_locals.len(),
            iterable_loan,
        });
        self.lower_block(body);
        self.goto(header, Vec::new(), body.span);
        self.loops.pop().unwrap().had_break
    }

    /// `loop i in a..b` / `loop i in a..=b`. The bounds are evaluated once,
    /// left to right, into hidden locals. A hidden cursor holds the next value;
    /// it is copied into `i` and advanced before the body runs, so `continue`
    /// reuses the header like a bare loop. Half-open: the header tests
    /// `cursor < end`, so advancing cannot pass `end`. Inclusive: a hidden flag
    /// says whether a value remains; the cursor is advanced only when it is not
    /// yet `end`, so the increment never executes at the type's maximum.
    fn lower_range_loop(
        &mut self,
        statement: &Statement,
        start: &Expr,
        end: &Expr,
        inclusive: bool,
        body: &Block,
    ) -> Option<()> {
        let first = self.range_operand(start)?;
        let last = self.range_operand(end)?;
        self.lower_captured_range(statement, first, last, inclusive, body)
    }

    fn lower_captured_range(
        &mut self,
        statement: &Statement,
        first: Operand,
        last: Operand,
        inclusive: bool,
        body: &Block,
    ) -> Option<()> {
        if matches!(&statement.kind, StatementKind::RangeLoop { step, reversed, .. } | StatementKind::ForEach { step, reversed, .. } if step.is_some() || *reversed)
        {
            return self.lower_progression(statement, first, last, inclusive, body);
        }
        let span = statement.span;
        let bool_ty = Type::Primitive(Primitive::Bool);
        let ty = self.operand_type(first)?;
        let cursor = self.hidden_local("range cursor", ty.clone(), span);
        self.initialize_local(cursor, first, span);
        let limit = self.hidden_local("range end", ty.clone(), span);
        self.initialize_local(limit, last, span);
        let remaining = if inclusive {
            let flag = self.hidden_local("range remaining", bool_ty.clone(), span);
            let from = self.capture(op(Source::Local(cursor), span))?;
            let to = self.capture(op(Source::Local(limit), span))?;
            let ordered = self.emit(
                span,
                InstructionKind::Binary {
                    op: BinaryOp::LessEqual,
                    left: read(from),
                    right: read(to),
                },
                Some(bool_ty.clone()),
            )?;
            self.initialize_local(flag, consume(ordered), span);
            Some(flag)
        } else {
            None
        };

        let header = self.new_block();
        let entry = self.new_block();
        let exit = self.new_block();
        self.goto(header, Vec::new(), span);
        self.current = Some(header);
        let more = match remaining {
            Some(flag) => self.capture(op(Source::Local(flag), span))?,
            None => {
                let position = self.capture(op(Source::Local(cursor), span))?;
                let bound = self.capture(op(Source::Local(limit), span))?;
                self.emit(
                    span,
                    InstructionKind::Binary {
                        op: BinaryOp::Less,
                        left: read(position),
                        right: read(bound),
                    },
                    Some(bool_ty.clone()),
                )?
            }
        };
        self.finish(
            header,
            TerminatorKind::Branch {
                condition: read(more),
                then_edge: Edge {
                    target: entry,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: exit,
                    arguments: Vec::new(),
                },
            },
            Some(span),
        );
        self.current = Some(entry);
        let position = self.capture(op(Source::Local(cursor), span))?;
        let value = self.owned(position)?;
        self.initialize_local(self.local(statement), value, span);
        let one = self.constant(span, Constant::Integer("1".into()), ty.clone())?;
        match remaining {
            None => {
                let position = self.capture(op(Source::Local(cursor), span))?;
                let next = self.emit(
                    span,
                    InstructionKind::Binary {
                        op: BinaryOp::Add,
                        left: read(position),
                        right: read(one),
                    },
                    Some(ty),
                )?;
                self.replace_local(cursor, consume(next), span, span);
            }
            Some(flag) => {
                let position = self.capture(op(Source::Local(cursor), span))?;
                let bound = self.capture(op(Source::Local(limit), span))?;
                let at_end = self.emit(
                    span,
                    InstructionKind::Binary {
                        op: BinaryOp::Equal,
                        left: read(position),
                        right: read(bound),
                    },
                    Some(bool_ty.clone()),
                )?;
                let last_value = self.new_block();
                let advance = self.new_block();
                let join = self.new_block();
                let current = self.current?;
                self.finish(
                    current,
                    TerminatorKind::Branch {
                        condition: read(at_end),
                        then_edge: Edge {
                            target: last_value,
                            arguments: Vec::new(),
                        },
                        else_edge: Edge {
                            target: advance,
                            arguments: Vec::new(),
                        },
                    },
                    Some(span),
                );
                self.current = Some(last_value);
                let no = self.constant(span, Constant::Bool(false), bool_ty)?;
                self.replace_local(flag, consume(no), span, span);
                self.goto(join, Vec::new(), span);
                self.current = Some(advance);
                let position = self.capture(op(Source::Local(cursor), span))?;
                let next = self.emit(
                    span,
                    InstructionKind::Binary {
                        op: BinaryOp::Add,
                        left: read(position),
                        right: read(one),
                    },
                    Some(ty),
                )?;
                self.replace_local(cursor, consume(next), span, span);
                self.goto(join, Vec::new(), span);
                self.current = Some(join);
            }
        }
        self.lower_loop_body(body, header, exit, None);
        self.current = Some(exit);
        Some(())
    }

    fn lower_propagate(&mut self, expr: &Expr, inner: &Expr) -> Option<Operand> {
        let span = expr.span;
        let source = self.lower_expr(inner)?;
        let Some(ty @ Type::Enum(enum_id)) = self.operand_type(source) else {
            unreachable!("checked propagate scrutinee")
        };
        let cell = self.hidden_local("propagate scrutinee", ty, span);
        let moved = self.owned(source)?;
        self.bind_local(cell, moved, span);
        let tag = self.emit(
            span,
            InstructionKind::EnumTag {
                base: read(op(Source::Local(cell), span)),
            },
            Some(Type::Primitive(Primitive::U32)),
        )?;
        let ok_block = self.new_block();
        let err_block = self.new_block();
        let edge = |target| Edge {
            target,
            arguments: Vec::new(),
        };
        let current = self.current?;
        self.finish(
            current,
            TerminatorKind::Switch {
                tag: read(tag),
                ty: enum_id,
                targets: vec![(0, edge(ok_block)), (1, edge(err_block))],
                default: None,
            },
            Some(span),
        );
        let (ok_payload_ty, err_payload_ty) = {
            let def = &self.types[enum_id.0 as usize];
            (
                def.variants[0].payload.first().cloned(),
                def.variants[1].payload.first().cloned(),
            )
        };
        self.current = Some(err_block);
        let Type::Enum(ret_enum_id) = self.function.signature.result.as_ref().clone() else {
            unreachable!("checked propagate return type")
        };
        let error_scope = self.owned_locals.len();
        let err_payload = match err_payload_ty {
            Some(err_ty) => {
                let extracted = self.emit(
                    span,
                    InstructionKind::VariantExtract {
                        base: consume(op(Source::Local(cell), span)),
                        variant: 1,
                        field: 0,
                    },
                    Some(err_ty.clone()),
                )?;
                // Give the extracted owner a destination before rebuilding Err.
                if self.is_string_owner_struct(&err_ty) {
                    let owner = self.hidden_local("propagated error", err_ty, span);
                    self.bind_local(owner, consume(extracted), span);
                    self.owned_locals.push(owner);
                    vec![consume(op(Source::Local(owner), span))]
                } else {
                    vec![consume(extracted)]
                }
            }
            None => Vec::new(),
        };
        let ret_val = self.emit(
            span,
            InstructionKind::EnumNew {
                ty: ret_enum_id,
                variant: 1,
                payload: err_payload,
            },
            Some(Type::Enum(ret_enum_id)),
        )?;
        self.return_from_body(Some(consume(ret_val)), span);
        self.owned_locals.truncate(error_scope);

        self.current = Some(ok_block);
        match ok_payload_ty {
            Some(ok_ty) => {
                let value = self.emit(
                    span,
                    InstructionKind::VariantExtract {
                        base: consume(op(Source::Local(cell), span)),
                        variant: 0,
                        field: 0,
                    },
                    Some(ok_ty.clone()),
                )?;
                // A successful propagation transfers the payload from the
                // consumed variant. Give it a cleanup slot before evaluating
                // another operand, regardless of the consuming expression.
                if self.owns_storage(&ok_ty) {
                    let slot = self.hidden_local("propagated payload", ok_ty, span);
                    self.initialize_local(slot, consume(value), span);
                    return Some(op(Source::Local(slot), span));
                }
                Some(value)
            }
            None => self.unit(span),
        }
    }

    // Projections already extracted into independent owners must still go
    // through lower_expr. In particular, consuming self may no longer exist.
    fn optional_base_is_place(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Field { base, name } => {
                !self.temporary_field_extractions.contains(&self.id(expr))
                    && !(matches!(&base.kind, ExprKind::Path(path) if path.as_slice() == ["self"])
                        && self.consuming_self_fields.contains_key(name))
            }
            ExprKind::Index { .. } => !self.temporary_index_extractions.contains(&self.id(expr)),
            _ => matches!(self.ty(expr), Some(Type::Reference { .. })),
        }
    }

    fn lower_optional_chain(
        &mut self,
        expr: &Expr,
        base: &Expr,
        name: &str,
        arguments: Option<&[Expr]>,
    ) -> Option<Operand> {
        let span = expr.span;
        let flattened = self.optional_chains[&self.id(expr)];
        let (sink, own_sink) = self.take_value_sink(expr);
        let Some(Type::Enum(result_enum_id)) = self.ty(expr) else {
            unreachable!("checked optional chain result")
        };
        // A projected Option belongs to its enclosing place. Hold its address
        // across the switch, as for an in-place match, so indices run once.
        let result = &self.types[result_enum_id.0 as usize].variants[0].payload[0];
        let core_method = self.expression(expr).core_method;
        let in_place = if core_method.is_some() {
            self.optional_base_is_place(base)
                || (matches!(base.kind, ExprKind::Path(_))
                    && matches!(self.path(base), PathTarget::Local(_)))
        } else if arguments.is_some() {
            self.optional_base_is_place(base)
                && self.selected_calls[&self.id(expr)].signature.parameters[0].access
                    == Access::Borrow
        } else {
            self.optional_base_is_place(base)
                && !flattened
                && (matches!(result, Type::Primitive(kind) if *kind != Primitive::Unit)
                    || self.is_copy_enum(Some(result)))
        };
        let base_scope = self.owned_locals.len();
        let source = if in_place {
            self.lower_read_receiver(base)?
        } else {
            self.lower_expr(base)?
        };
        let ty = self.operand_type(source)?;
        let (enum_id, mode) = match &ty {
            Type::Reference { inner, .. } if in_place => {
                let Type::Enum(id) = **inner else {
                    unreachable!("checked optional place")
                };
                (id, UseMode::Borrow)
            }
            Type::Enum(id) => (*id, UseMode::Read),
            _ => unreachable!("checked optional chain base"),
        };
        let cell = self.hidden_local("optional chain base", ty, span);
        let value = self.owned(source)?;
        self.bind_local(cell, value, span);
        let mut receiver = op(Source::Local(cell), span);
        receiver.mode = mode;
        let tag = self.emit(
            span,
            InstructionKind::EnumTag { base: receiver },
            Some(Type::Primitive(Primitive::U32)),
        )?;
        let some_block = self.new_block();
        let none_block = self.new_block();
        let join_block = self.new_block();
        let result_ty = self.ty(expr).filter(|_| sink.is_none());
        let parameter = result_ty.map(|ty| {
            let id = self.new_value(ty);
            self.function.blocks[join_block.0 as usize]
                .parameters
                .push(id);
            id
        });
        let edge = |target| Edge {
            target,
            arguments: Vec::new(),
        };
        let current = self.current?;
        self.finish(
            current,
            TerminatorKind::Switch {
                tag: read(tag),
                ty: enum_id,
                targets: vec![(0, edge(some_block)), (1, edge(none_block))],
                default: None,
            },
            Some(span),
        );

        let payload_ty = self.types[enum_id.0 as usize].variants[0].payload[0].clone();
        self.current = Some(some_block);
        let payload_local = if in_place {
            self.variant_reference(receiver, 0, 0, payload_ty, span)?
        } else {
            let extracted = self.emit(
                span,
                InstructionKind::VariantExtract {
                    base: consume(receiver),
                    variant: 0,
                    field: 0,
                },
                Some(payload_ty.clone()),
            )?;
            let local = self.hidden_local("optional chain payload", payload_ty, span);
            self.bind_local(local, consume(extracted), span);
            local
        };
        let payload_ty = self.function.locals[payload_local.0 as usize].ty.clone();
        let payload_scope = self.owned_locals.len();
        let payload_is_owned_heap =
            matches!(payload_ty, Type::String | Type::List(_) | Type::Box(_))
                || self.is_string_owner_struct(&payload_ty);
        let consumes_payload = arguments.is_some()
            && self
                .selected_calls
                .get(&self.id(expr))
                .is_some_and(|call| call.signature.parameters[0].access == Access::Owned);
        let uses_struct_extract = arguments.is_none() && matches!(payload_ty, Type::Struct(_));
        if payload_is_owned_heap && !consumes_payload && !uses_struct_extract {
            self.owned_locals.push(payload_local);
        }

        let inner_val = if let (Some(method), Some(arguments)) = (core_method, arguments) {
            let ty = if flattened {
                Type::Enum(result_enum_id)
            } else {
                result.clone()
            };
            self.lower_integer_method(
                expr,
                op(Source::Local(payload_local), span),
                method,
                arguments,
                ty,
            )
        } else if let Some(arguments) = arguments {
            let selected = self.selected_calls[&self.id(expr)];
            self.lower_selected_call_on_operand(
                expr,
                op(Source::Local(payload_local), span),
                selected,
                arguments,
            )
        } else if let Type::Struct(struct_id) = &payload_ty {
            let field_index =
                if let Some(&slot) = self.tuple_projections.get(&(expr as *const Expr as usize)) {
                    slot
                } else {
                    self.types[struct_id.0 as usize]
                        .fields
                        .iter()
                        .position(|field| field.name == name)
                        .expect("checked struct field") as u32
                };
            if payload_is_owned_heap {
                self.extract_owned_field(payload_local, *struct_id, field_index as usize, span)
            } else {
                let field_ty = self.types[struct_id.0 as usize].fields[field_index as usize]
                    .ty
                    .clone();
                self.emit(
                    span,
                    InstructionKind::Extract {
                        base: consume(op(Source::Local(payload_local), span)),
                        field: field_index,
                    },
                    Some(field_ty),
                )
            }
        } else {
            let mut projections = Vec::new();
            let mut cur_ty = &payload_ty;
            if let Type::Reference { inner, .. } = cur_ty {
                cur_ty = inner;
            }
            while let Type::Box(inner) = cur_ty {
                projections.push(Projection::Deref);
                cur_ty = inner;
            }
            if let Some(&slot) = self.tuple_projections.get(&(expr as *const Expr as usize)) {
                projections.push(Projection::FieldSlot(slot));
            } else {
                projections.push(Projection::Field(name.to_owned()));
            }
            let reference = self.address_chain(
                op(Source::Local(payload_local), span),
                &projections,
                Access::Borrow,
                span,
            )?;
            self.load_element(reference, span)
        };
        if let Some(inner_val) = inner_val {
            let out_val = if flattened {
                inner_val
            } else {
                let owned_inner = self.owned(inner_val)?;
                self.emit(
                    span,
                    InstructionKind::EnumNew {
                        ty: result_enum_id,
                        variant: 0,
                        payload: vec![owned_inner],
                    },
                    Some(Type::Enum(result_enum_id)),
                )?
            };
            if let Some(sink) = &sink {
                self.deliver_to_sink(sink, out_val, span)?;
            }
            self.end_owned_locals(payload_scope, span);
            self.owned_locals.truncate(payload_scope);
            if sink.is_some() {
                self.goto(join_block, Vec::new(), span);
            } else {
                self.join(join_block, out_val, span);
            }
        } else {
            self.owned_locals.truncate(payload_scope);
        }

        self.current = Some(none_block);
        let none_val = self.emit(
            span,
            InstructionKind::EnumNew {
                ty: result_enum_id,
                variant: 1,
                payload: Vec::new(),
            },
            Some(Type::Enum(result_enum_id)),
        )?;
        if let Some(sink) = &sink {
            self.deliver_to_sink(sink, none_val, span)?;
            self.goto(join_block, Vec::new(), span);
        } else {
            self.join(join_block, none_val, span);
        }

        self.current = Some(join_block);
        if in_place {
            self.end_owned_locals(base_scope, span);
            self.owned_locals.truncate(base_scope);
        }
        if sink.is_some() {
            return self.finish_value_sink(expr, own_sink, true);
        }
        parameter.map(|id| op(Source::Value(id), span))
    }

    fn lower_for_each(&mut self, statement: &Statement, items: &Expr, body: &Block) -> Option<()> {
        let Some(item_ty) = self.ty(items) else {
            // A diverging iterable has no IR result type, but still transfers
            // control (for example, returning from the enclosing function).
            self.lower_expr(items)?;
            return None;
        };
        let base_ty = match &item_ty {
            Type::Reference { inner, .. } => inner.as_ref(),
            other => other,
        };
        if let Type::Struct(id) = base_ty {
            if let Some(inclusive) = self.types[id.0 as usize].range_inclusive {
                let (first, last) = self.snapshot_bounds(items, item_ty)?;
                return self.lower_captured_range(statement, first, last, inclusive, body);
            }
        }
        let scope_start = self.owned_locals.len();
        let receiver = self.lower_read_receiver(items)?;
        let Some(Type::Reference { inner, .. }) = self.operand_type(receiver) else {
            unreachable!("checked iteration receiver")
        };
        let span = statement.span;
        let u32_ty = Type::Primitive(Primitive::U32);
        let limit = match *inner {
            Type::Array { len: 0, .. } => return Some(()),
            Type::Array { len, .. } => {
                self.constant(span, Constant::Integer(len.to_string()), u32_ty.clone())?
            }
            Type::List(_) => self.emit(
                span,
                InstructionKind::ListLen {
                    source: read(receiver),
                },
                Some(u32_ty.clone()),
            )?,
            Type::String => self.emit(
                span,
                InstructionKind::StringLen {
                    source: read(receiver),
                },
                Some(u32_ty.clone()),
            )?,
            _ => unreachable!("checked iteration collection"),
        };
        let counter = self.hidden_local("iteration index", u32_ty.clone(), span);
        let start = self.constant(span, Constant::Integer("0".into()), u32_ty.clone())?;
        self.initialize_local(counter, consume(start), span);

        let header = self.new_block();
        let entry = self.new_block();
        let exit = self.new_block();
        self.goto(header, Vec::new(), span);
        self.current = Some(header);
        let position = self.capture(op(Source::Local(counter), span))?;
        let more = self.emit(
            span,
            InstructionKind::Binary {
                op: BinaryOp::Less,
                left: read(position),
                right: read(limit),
            },
            Some(Type::Primitive(Primitive::Bool)),
        )?;
        self.finish(
            header,
            TerminatorKind::Branch {
                condition: read(more),
                then_edge: Edge {
                    target: entry,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: exit,
                    arguments: Vec::new(),
                },
            },
            Some(span),
        );
        self.current = Some(entry);
        if let StatementKind::ForEach {
            index: Some((name, span)),
            ..
        } = &statement.kind
        {
            let index = self.local_at(name as *const String as usize);
            let current = self.copy_of(position)?;
            self.initialize_local(index, current, *span);
        }
        let copy = match *inner {
            // The counter is a byte offset that always sits on a scalar start.
            Type::String => consume(self.emit(
                items.span,
                InstructionKind::StringScalarRead {
                    source: read(receiver),
                    offset: read(position),
                    width: false,
                },
                Some(Type::Primitive(Primitive::Char)),
            )?),
            Type::List(ref element) if element.is_scalar() => consume(self.emit(
                items.span,
                InstructionKind::ListRead {
                    source: read(receiver),
                    index: read(position),
                },
                Some(element.as_ref().clone()),
            )?),
            Type::List(_) => {
                // A non-copyable element is lent: the binding is a read-only
                // reference into the list, which stays loaned for the loop.
                consume(self.element_addr(receiver, position, Access::Borrow, items.span)?)
            }
            Type::Array { ref element, .. } if !element.is_scalar() => {
                consume(self.element_addr(receiver, position, Access::Borrow, items.span)?)
            }
            _ => {
                let element = self.element_addr(receiver, position, Access::Borrow, items.span)?;
                let loaded = self.load_element(element, items.span)?;
                self.owned(loaded)?
            }
        };
        self.initialize_local(self.local(statement), copy, span);

        // Advance before user code so continue uses the same header as a bare loop.
        let step = if *inner == Type::String {
            self.emit(
                span,
                InstructionKind::StringScalarRead {
                    source: read(receiver),
                    offset: read(position),
                    width: true,
                },
                Some(u32_ty.clone()),
            )?
        } else {
            self.constant(span, Constant::Integer("1".into()), u32_ty.clone())?
        };
        let next = self.emit(
            span,
            InstructionKind::Binary {
                op: BinaryOp::Add,
                left: read(position),
                right: read(step),
            },
            Some(u32_ty),
        )?;
        self.replace_local(counter, consume(next), span, span);
        self.lower_loop_body(body, header, exit, Some(receiver));
        self.current = Some(exit);
        self.end_owned_locals(scope_start, span);
        self.owned_locals.truncate(scope_start);
        Some(())
    }

    fn lower_integer_method(
        &mut self,
        expr: &Expr,
        left: Operand,
        method: memobits_core::Method,
        arguments: &[Expr],
        result: Type,
    ) -> Option<Operand> {
        use memobits_core::Method::*;
        let op = match method {
            Overflowing(op) => {
                return self.lower_overflowing_method(expr, left, op, arguments, result)
            }
            Power => BinaryOp::Power,
            Absolute => return self.lower_scalar_unary(expr, left, UnaryOp::Absolute, result),
            Inline(op) if op.arity() == 0 => {
                return self.lower_scalar_unary(expr, left, UnaryOp::Core(op), result)
            }
            Inline(op) => BinaryOp::Core(op),
            Saturating(op) => BinaryOp::Saturating(op),
            Checked(op) => BinaryOp::Checked(op),
            CheckedNeg => {
                BinaryOp::Checked(memobits_core::CheckedOp::Math(memobits_core::Math::Sub))
            }
        };

        let left = self.scalar(left)?;
        let (left, right) = if arguments.is_empty() {
            // Checked negation computes `0 - value`.
            let ty = self.operand_type(left)?;
            let zero = self.constant(expr.span, Constant::Integer("0".into()), ty)?;
            let right = self.capture(left)?;
            (zero, right)
        } else {
            let left = self.capture(left)?;
            let right = self.lower_expr(&arguments[0])?;
            (left, self.scalar(right)?)
        };
        self.emit(
            expr.span,
            InstructionKind::Binary {
                op,
                left: read(left),
                right: read(right),
            },
            Some(result),
        )
    }

    fn lower_scalar_unary(
        &mut self,
        expr: &Expr,
        value: Operand,
        op: UnaryOp,
        result: Type,
    ) -> Option<Operand> {
        let value = self.scalar(value)?;
        self.emit(
            expr.span,
            InstructionKind::Unary {
                op,
                operand: read(value),
            },
            Some(result),
        )
    }

    fn lower_overflowing_method(
        &mut self,
        expr: &Expr,
        left: Operand,
        operation: memobits_core::Overflow,
        arguments: &[Expr],
        result: Type,
    ) -> Option<Operand> {
        use memobits_core::Overflow;
        let Type::Struct(tuple_id) = result else {
            return None;
        };
        let fields = &self.types.get(tuple_id.0 as usize)?.fields;
        if fields.len() != 2 || fields[1].ty != Type::Primitive(Primitive::Bool) {
            return None;
        }

        let left = self.scalar(left)?;
        let int_ty = self.operand_type(left)?;
        let signed = matches!(
            int_ty,
            Type::Primitive(Primitive::I8 | Primitive::I16 | Primitive::I32 | Primitive::I64)
        );
        let (op, left, right) = if operation == Overflow::Neg {
            let left = self.capture(left)?;
            let zero = self.constant(expr.span, Constant::Integer("0".into()), int_ty.clone())?;
            (
                BinaryOp::Core(memobits_core::CoreOperation::WRAPPING_SUB),
                zero,
                left,
            )
        } else {
            let op = match operation {
                Overflow::Add => BinaryOp::Core(memobits_core::CoreOperation::WRAPPING_ADD),
                Overflow::Mul => BinaryOp::Core(memobits_core::CoreOperation::WRAPPING_MUL),
                _ => BinaryOp::Core(memobits_core::CoreOperation::WRAPPING_SUB),
            };
            let left = self.capture(left)?;
            let right = self.lower_expr(arguments.first()?)?;
            let right = self.scalar(right)?;
            (op, left, right)
        };
        let result = self.emit(
            expr.span,
            InstructionKind::Binary {
                op,
                left: read(left),
                right: read(right),
            },
            Some(int_ty.clone()),
        )?;

        let overflow = if operation == Overflow::Neg {
            if signed {
                let minimum = match int_ty {
                    Type::Primitive(Primitive::I8) => "-128",
                    Type::Primitive(Primitive::I16) => "-32768",
                    Type::Primitive(Primitive::I32) => "-2147483648",
                    Type::Primitive(Primitive::I64) => "-9223372036854775808",
                    _ => unreachable!("signed integer type"),
                };
                let min =
                    self.constant(expr.span, Constant::Integer(minimum.into()), int_ty.clone())?;
                self.emit(
                    expr.span,
                    InstructionKind::Binary {
                        op: BinaryOp::Equal,
                        left: read(result),
                        right: read(min),
                    },
                    Some(Type::Primitive(Primitive::Bool)),
                )?
            } else {
                let zero = self.constant(expr.span, Constant::Integer("0".into()), int_ty)?;
                self.emit(
                    expr.span,
                    InstructionKind::Binary {
                        op: BinaryOp::NotEqual,
                        left: read(result),
                        right: read(zero),
                    },
                    Some(Type::Primitive(Primitive::Bool)),
                )?
            }
        } else if operation == Overflow::Mul {
            self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::MultiplyOverflowed,
                    left: read(left),
                    right: read(right),
                },
                Some(Type::Primitive(Primitive::Bool)),
            )?
        } else if signed {
            let lhs_xor = self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Core(memobits_core::CoreOperation::BIT_XOR),
                    left: read(left),
                    right: read(if operation == Overflow::Add {
                        result
                    } else {
                        right
                    }),
                },
                Some(int_ty.clone()),
            )?;
            let rhs_xor = self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Core(memobits_core::CoreOperation::BIT_XOR),
                    left: read(if operation == Overflow::Add {
                        right
                    } else {
                        left
                    }),
                    right: read(result),
                },
                Some(int_ty.clone()),
            )?;
            let sign_bits = self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Core(memobits_core::CoreOperation::BIT_AND),
                    left: read(lhs_xor),
                    right: read(rhs_xor),
                },
                Some(int_ty.clone()),
            )?;
            let zero = self.constant(expr.span, Constant::Integer("0".into()), int_ty)?;
            self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Less,
                    left: read(sign_bits),
                    right: read(zero),
                },
                Some(Type::Primitive(Primitive::Bool)),
            )?
        } else if operation == Overflow::Add {
            self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Less,
                    left: read(result),
                    right: read(left),
                },
                Some(Type::Primitive(Primitive::Bool)),
            )?
        } else {
            self.emit(
                expr.span,
                InstructionKind::Binary {
                    op: BinaryOp::Less,
                    left: read(left),
                    right: read(right),
                },
                Some(Type::Primitive(Primitive::Bool)),
            )?
        };

        self.emit(
            expr.span,
            InstructionKind::StructNew {
                ty: tuple_id,
                fields: vec![consume(result), consume(overflow)],
            },
            Some(Type::Struct(tuple_id)),
        )
    }

    /// Inference can end at a diverging slot before an aggregate has a
    /// concrete type. Finish earlier moves in source order so every exit
    /// sees the same live owners as a fully typed initializer.
    fn lower_partial_aggregate<'e>(
        &mut self,
        inputs: impl Iterator<Item = &'e Expr>,
    ) -> Option<Operand> {
        let start = self.owned_locals.len();
        for input in inputs {
            let Some(value) = self.lower_expr(input) else {
                break;
            };
            let ty = self.operand_type(value)?;
            let value = self.owned_to(value, &ty)?;
            if self.owns_storage(&ty) {
                let slot = self.hidden_local("partial initializer", ty, input.span);
                self.initialize_local(slot, value, input.span);
            } else {
                self.capture(value)?;
            }
        }
        self.owned_locals.truncate(start);
        None
    }

    fn lower_expr(&mut self, expr: &Expr) -> Option<Operand> {
        self.current?;
        match &expr.kind {
            ExprKind::Tuple(elements) => {
                let Some(Type::Struct(id)) = self.ty(expr) else {
                    return self.lower_partial_aggregate(elements.iter().map(|item| &item.value));
                };
                let fields_def = self.types[id.0 as usize]
                    .fields
                    .iter()
                    .map(|field| (field.name.clone(), field.ty.clone()))
                    .collect::<Vec<_>>();
                let scope_start = self.owned_locals.len();
                let mut slots: Vec<Option<Operand>> = vec![None; fields_def.len()];
                let resolved_slots = self
                    .tuple_initializers
                    .get(&(expr as *const Expr as usize))
                    .cloned();
                for (position, element) in elements.iter().enumerate() {
                    let index = resolved_slots
                        .as_ref()
                        .and_then(|indices| indices.get(position).copied())
                        .map(|index| index as usize)
                        .unwrap_or(position);
                    let field_ty = &fields_def[index].1;
                    let Some(value) = self.lower_expr(&element.value) else {
                        self.owned_locals.truncate(scope_start);
                        return None;
                    };
                    let value = self.stage_fresh_call(value, field_ty, element.span);
                    let Some(mut value) = (if *field_ty == Type::String {
                        self.owned_to(value, field_ty)
                    } else if self.is_string_transport_owner(field_ty)
                        || matches!(field_ty, Type::List(_) | Type::Box(_))
                        || (matches!(field_ty, Type::Enum(_) | Type::Array { .. })
                            && self.is_string_owner_struct(field_ty))
                    {
                        let Some(value) = self.owned_to(value, field_ty) else {
                            self.owned_locals.truncate(scope_start);
                            return None;
                        };
                        let staged = self.hidden_local(
                            "nested String owner element",
                            field_ty.clone(),
                            element.span,
                        );
                        self.initialize_local(staged, value, element.span);
                        Some(consume(op(Source::Local(staged), element.span)))
                    } else {
                        self.owned_captured(value, field_ty)
                    }) else {
                        self.owned_locals.truncate(scope_start);
                        return None;
                    };
                    if *field_ty == Type::String
                        && position + 1 < elements.len()
                        && matches!(value.source, Source::Local(_))
                    {
                        let staged =
                            self.hidden_local("tuple String element", Type::String, element.span);
                        self.initialize_local(staged, value, element.span);
                        value = consume(op(Source::Local(staged), element.span));
                    }
                    slots[index] = Some(value);
                }
                let result = self.emit(
                    expr.span,
                    InstructionKind::StructNew {
                        ty: id,
                        fields: slots
                            .into_iter()
                            .map(|slot| slot.expect("checked complete tuple initializer"))
                            .collect(),
                    },
                    Some(Type::Struct(id)),
                );
                if result.is_some() {
                    self.end_owned_locals(scope_start, expr.span);
                }
                self.owned_locals.truncate(scope_start);
                result
            }
            ExprKind::Array(elements) => {
                if let Some(list_ty @ Type::List(_)) = self.ty(expr) {
                    return self.lower_list_literal(expr, elements, list_ty);
                }
                let Some(Type::Array {
                    element: element_ty,
                    ..
                }) = self.ty(expr)
                else {
                    return self.lower_partial_aggregate(elements.iter());
                };
                let mut operands = Vec::with_capacity(elements.len());
                for (index, element) in elements.iter().enumerate() {
                    // A later element can branch or propagate an error. Keep
                    // early owners in locals so those exits can drop them.
                    let operand = if index + 1 < elements.len() && self.owns_storage(&element_ty) {
                        let value = self.lower_expr(element)?;
                        let value = self.owned_to(value, &element_ty)?;
                        let local =
                            self.hidden_local("array element", *element_ty.clone(), element.span);
                        self.initialize_local(local, value, element.span);
                        consume(op(Source::Local(local), element.span))
                    } else {
                        self.owned_element(element, &element_ty)?
                    };
                    operands.push(operand);
                }
                self.emit(
                    expr.span,
                    InstructionKind::ArrayNew {
                        init: ArrayInit::Elements(operands),
                    },
                    self.ty(expr),
                )
            }
            ExprKind::Field { base, name }
                if matches!(&base.kind, ExprKind::Path(path) if path.as_slice() == ["self"])
                    && self.consuming_self_fields.contains_key(name) =>
            {
                Some(op(
                    Source::Local(self.consuming_self_fields[name]),
                    expr.span,
                ))
            }
            ExprKind::Field { base, name }
                if self.temporary_field_extractions.contains(&self.id(expr)) =>
            {
                self.lower_temporary_field_extraction(base, name, expr)
            }
            ExprKind::Index { base, index }
                if self.temporary_index_extractions.contains(&self.id(expr)) =>
            {
                let value = self.lower_expr(base)?;
                let owner_ty = self.operand_type(value)?;
                let owner = self.hidden_local("temporary indexed list", owner_ty, base.span);
                self.function.locals[owner.0 as usize].mutable = true;
                self.initialize_local(owner, consume(value), base.span);
                let index = self.lower_expr(index)?;
                let index = read(self.scalar(index)?);
                // Check the original integer width before narrowing for
                // ListRemove, so negative and wide indices cannot wrap.
                self.element_addr(
                    op(Source::Local(owner), base.span),
                    index,
                    Access::Borrow,
                    expr.span,
                )?;
                let index_ty = self.operand_type(index)?;
                let index = if index_ty == Type::Primitive(Primitive::U32) {
                    index
                } else {
                    self.emit(
                        expr.span,
                        InstructionKind::Cast {
                            value: index,
                            source: primitive_type(&index_ty)?,
                            target: Primitive::U32,
                        },
                        Some(Type::Primitive(Primitive::U32)),
                    )?
                };
                let ty = self.ty(expr)?;
                let value = self.emit(
                    expr.span,
                    InstructionKind::ListRemove {
                        target: owner,
                        index,
                    },
                    Some(ty.clone()),
                )?;
                let selected = self.hidden_local("temporary indexed element", ty, expr.span);
                self.initialize_local(selected, consume(value), expr.span);
                Some(consume(op(Source::Local(selected), expr.span)))
            }
            ExprKind::Index { .. } | ExprKind::Field { .. } => {
                let scope_start = self.owned_locals.len();
                let (root, projections) = self.lower_place(expr)?;
                let reference =
                    self.address_chain(root, &projections, Access::Borrow, expr.span)?;
                let result = self.load_element(reference, expr.span)?;
                self.end_owned_locals(scope_start, expr.span);
                self.owned_locals.truncate(scope_start);
                Some(result)
            }
            ExprKind::OptionalField { base, name } => {
                self.lower_optional_chain(expr, base, name, None)
            }
            ExprKind::RepeatArray { value, .. } => self.lower_repeat(expr, value),
            ExprKind::ConstArray(inner) => self.lower_expr(inner),
            ExprKind::Number(raw) => {
                let ty = self.ty(expr).expect("checked number type");
                let value = if raw.is_float() {
                    Constant::Float(raw.canonical.clone())
                } else {
                    Constant::Integer(raw.canonical.clone())
                };
                self.constant(expr.span, value, ty)
            }
            ExprKind::TypedNumber { raw, .. } => {
                let ty = self.ty(expr).expect("checked constant type");
                let value = if matches!(ty, Type::Primitive(Primitive::F32 | Primitive::F64)) {
                    Constant::Float(raw.clone())
                } else {
                    Constant::Integer(raw.clone())
                };
                self.constant(expr.span, value, ty)
            }
            ExprKind::CharLiteral(value) => self.constant(
                expr.span,
                Constant::Integer((*value as u32).to_string()),
                Type::Primitive(Primitive::Char),
            ),
            ExprKind::Interpolation(parts) => self.lower_interpolation(expr, parts),
            ExprKind::EmbeddedBytes(bytes) => self.constant(
                expr.span,
                Constant::Bytes(bytes.clone()),
                Type::EmbeddedBytes,
            ),
            ExprKind::StringLiteral(text) => {
                self.constant(expr.span, Constant::String(text.clone()), Type::String)
            }
            ExprKind::Bool(value) => self.constant(
                expr.span,
                Constant::Bool(*value),
                Type::Primitive(Primitive::Bool),
            ),
            ExprKind::Path(_) if self.variants.contains_key(&self.id(expr)) => {
                self.lower_variant(expr, &[])
            }
            ExprKind::Path(_) => match self.path(expr) {
                PathTarget::Local(id) => Some(op(Source::Local(id), expr.span)),
                PathTarget::Const(value) => self.constant(
                    expr.span,
                    Constant::Integer(value.to_string()),
                    Type::Primitive(Primitive::U32),
                ),
                // A function named as a value: its table slot, no environment.
                // A direct call names its callee through `lower_callee`.
                PathTarget::Function(id) => {
                    let ty = self.ty(expr).expect("checked function value type");
                    self.function_value(
                        expr.span,
                        InstructionKind::Constant(Constant::Function(id)),
                        ty,
                    )
                }
            },
            ExprKind::Function(function) => self.lower_anonymous(expr, function),
            ExprKind::Unary { operator, operand } => {
                let op = unary_op(operator);
                if op == UnaryOp::Negate && self.selected_operators.contains_key(&self.id(expr)) {
                    return self.lower_selected_unary_operator(expr, operand);
                }
                // Signed minimum is a single negative constant: its positive
                // literal cannot be represented in the target signed type.
                if op == UnaryOp::Negate
                    && !self
                        .expressions
                        .contains_key(&(operand.as_ref() as *const Expr as usize))
                {
                    if let ExprKind::Number(raw) = &operand.kind {
                        return self.constant(
                            expr.span,
                            Constant::Integer(format!("-{raw}")),
                            self.ty(expr).expect("checked negative type"),
                        );
                    }
                }
                let input = self.lower_expr(operand)?;
                let input = self.scalar(input)?;
                self.emit(
                    expr.span,
                    InstructionKind::Unary {
                        op,
                        operand: read(input),
                    },
                    self.ty(expr),
                )
            }
            ExprKind::Propagate(inner) => self.lower_propagate(expr, inner),
            ExprKind::Cast { value, .. } => {
                let source = self.lower_expr(value)?;
                let source = self.scalar(source)?;
                let source_ty = match self.ty(value).expect("checked cast source type") {
                    Type::Reference { inner, .. } => *inner,
                    other => other,
                };
                let target_ty = self.ty(expr).expect("checked cast target type");
                self.emit(
                    expr.span,
                    InstructionKind::Cast {
                        value: read(source),
                        source: primitive_type(&source_ty).expect("checked numeric source"),
                        target: primitive_type(&target_ty).expect("checked numeric target"),
                    },
                    self.ty(expr),
                )
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if operator == "in" => self.lower_membership(left, right, expr.span),
            ExprKind::Binary {
                operator,
                left,
                right,
            } if matches!(operator.as_str(), ".." | "..=") => {
                let first = self.range_operand(left)?;
                let last = self.range_operand(right)?;
                let Some(Type::Struct(ty)) = self.ty(expr) else {
                    unreachable!("checked range type")
                };
                self.emit(
                    expr.span,
                    InstructionKind::StructNew {
                        ty,
                        fields: vec![first, last],
                    },
                    Some(Type::Struct(ty)),
                )
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if self.selected_operators.contains_key(&self.id(expr)) => {
                self.lower_selected_operator(expr, left, right)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } if self.enum_equalities.contains(&self.id(expr)) => {
                self.lower_enum_equality(expr, operator, left, right)
            }
            ExprKind::Binary {
                operator,
                left,
                right,
            } => {
                let op = binary_op(operator);
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    return self.lower_short_circuit(expr, op, left, right);
                }
                let lhs = self.lower_expr(left)?;
                let lhs = self.scalar(lhs)?;
                let lhs = self.capture(lhs)?;
                let rhs = self.lower_expr(right)?;
                let rhs = self.scalar(rhs)?;
                self.emit(
                    expr.span,
                    InstructionKind::Binary {
                        op,
                        left: read(lhs),
                        right: read(rhs),
                    },
                    self.ty(expr),
                )
            }
            ExprKind::Call { arguments, .. } if self.variants.contains_key(&self.id(expr)) => {
                self.lower_variant(expr, arguments)
            }
            ExprKind::Call { arguments, .. }
                if self.list_with_capacity.contains(&self.id(expr)) =>
            {
                let additional = self.lower_expr(&arguments[0])?;
                let additional = self.scalar(additional)?;
                let list_ty = self.ty(expr)?;
                let empty =
                    self.emit(expr.span, InstructionKind::EmptyList, Some(list_ty.clone()))?;
                let kind = crate::constants::known_u32_expression(&arguments[0], self.facts)
                    .map(LocalKind::ListCapacityRequest)
                    .or_else(|| {
                        let Source::Local(local) = additional.source else {
                            return None;
                        };
                        if self.function.locals[local.0 as usize].mutable {
                            return None;
                        }
                        Some(
                            self.function
                                .parameter_locals
                                .iter()
                                .position(|parameter| *parameter == local)
                                .map(LocalKind::ListCapacityParameter)
                                .unwrap_or(LocalKind::ListCapacityLocal(local)),
                        )
                    })
                    .unwrap_or(LocalKind::Ordinary);
                let list = self.hidden_local_of_kind(
                    "List capacity constructor",
                    list_ty,
                    expr.span,
                    kind,
                );
                self.function.locals[list.0 as usize].mutable = true;
                self.initialize_local(list, consume(empty), expr.span);
                self.emit(
                    expr.span,
                    InstructionKind::ListReserve {
                        target: list,
                        additional: read(additional),
                    },
                    None,
                );
                Some(consume(op(Source::Local(list), expr.span)))
            }
            ExprKind::Call { arguments, .. } if self.char_from_u32.contains(&self.id(expr)) => {
                let value = self.lower_expr(&arguments[0])?;
                let value = self.scalar(value)?;
                self.emit(
                    expr.span,
                    InstructionKind::CharFromU32 { value: read(value) },
                    self.ty(expr),
                )
            }
            ExprKind::Call { arguments, .. } if self.explicit_asserts.contains(&self.id(expr)) => {
                let condition = self.lower_expr(&arguments[0])?;
                let condition = self.scalar(condition)?;
                self.emit(
                    expr.span,
                    InstructionKind::Assert {
                        condition: read(condition),
                    },
                    None,
                );
                self.unit(expr.span)
            }
            ExprKind::Call { arguments, .. } if self.explicit_replaces.contains(&self.id(expr)) => {
                self.lower_replace(expr, arguments)
            }
            ExprKind::Call { arguments, .. } if self.explicit_swaps.contains(&self.id(expr)) => {
                self.lower_swap(expr, arguments)
            }
            ExprKind::Call { .. } if self.bodyless_constructors.contains(&self.id(expr)) => {
                let Some(Type::Struct(ty)) = self.ty(expr) else {
                    unreachable!("checked bodyless constructor")
                };
                self.emit(
                    expr.span,
                    InstructionKind::StructNew {
                        ty,
                        fields: Vec::new(),
                    },
                    Some(Type::Struct(ty)),
                )
            }
            ExprKind::Call { arguments, .. }
                if self.facts.diverging_boxes.contains(&self.id(expr)) =>
            {
                self.lower_expr(&arguments[0])
            }
            ExprKind::Call { arguments, .. } if self.box_constructors.contains(&self.id(expr)) => {
                let list_ty = self.ty(expr)?;
                self.lower_list_literal(expr, arguments, list_ty)
            }
            ExprKind::Call { arguments, .. }
                if self.explicit_unboxes.contains_key(&self.id(expr)) =>
            {
                self.lower_unbox(expr, &arguments[0])
            }
            ExprKind::Call { arguments, .. } if self.explicit_drops.contains(&self.id(expr)) => {
                let value = consume(self.lower_expr(&arguments[0])?);
                self.emit(expr.span, InstructionKind::DropLocal { value }, None);
                self.unit(expr.span)
            }
            ExprKind::Call {
                callee, arguments, ..
            } if matches!(callee.kind, ExprKind::OptionalField { .. }) => {
                let ExprKind::OptionalField { base, name } = &callee.kind else {
                    unreachable!();
                };
                self.lower_optional_chain(expr, base, name, Some(arguments))
            }
            ExprKind::Call {
                callee, arguments, ..
            } if self.selected_calls.contains_key(&self.id(expr)) => {
                self.lower_selected_call(expr, callee, arguments)
            }
            ExprKind::Call {
                callee, arguments, ..
            } => {
                if let ExprKind::Field { base, .. } = &callee.kind {
                    let fact = self.expression(expr);
                    if let Some(method) = fact.core_method {
                        let receiver = self.lower_expr(base)?;
                        return self.lower_integer_method(
                            expr,
                            receiver,
                            method,
                            arguments,
                            self.ty(expr)?,
                        );
                    }
                    if let Some(method) = fact.builtin_method {
                        match method {
                            BuiltinMethod::Float(operation) => {
                                let source = self.lower_expr(base)?;
                                let source = self.scalar(source)?;
                                return self.emit(
                                    expr.span,
                                    InstructionKind::Unary {
                                        op: UnaryOp::Float(operation),
                                        operand: read(source),
                                    },
                                    self.ty(expr),
                                );
                            }
                            BuiltinMethod::ToU32 => {
                                let source = self.lower_expr(base)?;
                                let source = self.scalar(source)?;
                                return self.emit(
                                    expr.span,
                                    InstructionKind::Cast {
                                        value: read(source),
                                        source: Primitive::U8,
                                        target: Primitive::U32,
                                    },
                                    self.ty(expr),
                                );
                            }
                            BuiltinMethod::Copy => {
                                // Read the receiver (loading through a reference or
                                // element address) and produce a fresh owned value.
                                let source = self.lower_expr(base)?;
                                let source = self.scalar(source)?;
                                return self.emit(
                                    expr.span,
                                    InstructionKind::Copy {
                                        source: read(source),
                                    },
                                    self.ty(expr),
                                );
                            }
                            BuiltinMethod::ViewStr | BuiltinMethod::ViewStrChecked => {
                                let source = read(self.lower_read_receiver(base)?);
                                let start = self.lower_expr(&arguments[0])?;
                                let start = self.scalar(start)?;
                                let start = read(self.owned(start)?);
                                let end = self.lower_expr(&arguments[1])?;
                                let end = self.scalar(end)?;
                                let end = read(self.owned(end)?);
                                let error = if method == BuiltinMethod::ViewStrChecked {
                                    let value = self.lower_expr(&arguments[2])?;
                                    Some(read(value))
                                } else {
                                    None
                                };
                                let loan = LoanId(self.next_loan);
                                self.next_loan += 1;
                                return self.emit(
                                    expr.span,
                                    InstructionKind::StringView {
                                        loan,
                                        access: Access::Borrow,
                                        source,
                                        start,
                                        end,
                                        error,
                                    },
                                    self.ty(expr),
                                );
                            }
                            BuiltinMethod::ValidateUtf8 | BuiltinMethod::ToUtf8String => {
                                let source = read(self.lower_read_receiver(base)?);
                                let length = self.lower_expr(&arguments[0])?;
                                let length = read(self.scalar(length)?);
                                return self.emit(
                                    expr.span,
                                    InstructionKind::ValidateUtf8 {
                                        source,
                                        length,
                                        construct_string: method == BuiltinMethod::ToUtf8String,
                                    },
                                    self.ty(expr),
                                );
                            }
                            BuiltinMethod::IsSome
                            | BuiltinMethod::IsNone
                            | BuiltinMethod::IsOk
                            | BuiltinMethod::IsErr => {
                                if let Some(result) =
                                    self.lower_outcome_predicate(expr, base, method)
                                {
                                    return result;
                                }
                            }
                            BuiltinMethod::ListCapacity => {
                                let scope_start = self.owned_locals.len();
                                let receiver = self.lower_read_receiver(base)?;
                                let result = self.emit(
                                    expr.span,
                                    InstructionKind::ListCapacity {
                                        source: read(receiver),
                                    },
                                    self.ty(expr),
                                );
                                if result.is_some() {
                                    self.end_owned_locals(scope_start, expr.span);
                                }
                                self.owned_locals.truncate(scope_start);
                                return result;
                            }
                            BuiltinMethod::ListClear => {
                                let place = self.list_place(base)?;
                                let target = self.list_target(place, base.span)?;
                                self.emit(expr.span, InstructionKind::ListClear { target }, None);
                                return self.unit(expr.span);
                            }
                            BuiltinMethod::ListShrink => {
                                let place = self.list_place(base)?;
                                let target = self.list_target(place, base.span)?;
                                self.emit(expr.span, InstructionKind::ListShrink { target }, None);
                                return self.unit(expr.span);
                            }
                            BuiltinMethod::ListReserve | BuiltinMethod::ListTryReserve => {
                                let place = self.list_place(base)?;
                                let additional = self.lower_expr(&arguments[0])?;
                                let additional = self.scalar(additional)?;
                                let target = self.list_target(place, base.span)?;
                                return if method == BuiltinMethod::ListTryReserve {
                                    self.emit(
                                        expr.span,
                                        InstructionKind::ListTryReserve {
                                            target,
                                            additional: read(additional),
                                        },
                                        self.ty(expr),
                                    )
                                } else {
                                    self.emit(
                                        expr.span,
                                        InstructionKind::ListReserve {
                                            target,
                                            additional: read(additional),
                                        },
                                        None,
                                    );
                                    self.unit(expr.span)
                                };
                            }
                            BuiltinMethod::ListPop => {
                                let place = self.list_place(base)?;
                                let target = self.list_target(place, base.span)?;
                                let ty = self.ty(expr);
                                let result = self.emit(
                                    expr.span,
                                    InstructionKind::ListPop { target },
                                    ty.clone(),
                                )?;
                                if let Some(ty) = ty.filter(|ty| self.is_string_owner_struct(ty)) {
                                    // A returned Option can own its popped element.
                                    // Track it across cleanup of the temporary List.
                                    let owner = self.hidden_local("popped value", ty, expr.span);
                                    self.initialize_local(owner, consume(result), expr.span);
                                    return Some(consume(op(Source::Local(owner), expr.span)));
                                }
                                return Some(result);
                            }
                            BuiltinMethod::ListTryPush => {
                                return self.lower_list_try_push(expr, base, &arguments[0]);
                            }
                            BuiltinMethod::ListPush => {
                                // The place path (indices) is evaluated first, then the
                                // element, then the checked address of the target list.
                                let place = self.list_place(base)?;
                                let mut receiver_ty = self.ty(base);
                                // Look through a reference and any boxes to the List.
                                while let Some(Type::Reference { inner, .. } | Type::Box(inner)) =
                                    receiver_ty
                                {
                                    receiver_ty = Some(*inner);
                                }
                                let Some(Type::List(element_ty)) = receiver_ty else {
                                    unreachable!("checked List push receiver")
                                };
                                let element_ty = *element_ty;
                                let value = if element_ty.is_scalar() {
                                    let value = self.lower_expr(&arguments[0])?;
                                    read(self.scalar(value)?)
                                } else {
                                    self.owned_element(&arguments[0], &element_ty)?
                                };
                                let target = self.list_target(place, base.span)?;
                                self.emit(
                                    expr.span,
                                    InstructionKind::ListPush { target, value },
                                    None,
                                );
                                return self.unit(expr.span);
                            }
                            BuiltinMethod::ListRemove => {
                                let place = self.list_place(base)?;
                                let index = self.lower_expr(&arguments[0])?;
                                let index = read(self.scalar(index)?);
                                let target = self.list_target(place, base.span)?;
                                let element_ty = self.ty(expr);
                                let removed = self.emit(
                                    expr.span,
                                    InstructionKind::ListRemove { target, index },
                                    element_ty.clone(),
                                )?;
                                if let Some(ty) = element_ty.filter(|ty| !ty.is_scalar()) {
                                    let staged =
                                        self.hidden_local("removed element", ty, expr.span);
                                    self.initialize_local(staged, consume(removed), expr.span);
                                    return Some(consume(op(Source::Local(staged), expr.span)));
                                }
                                return Some(removed);
                            }
                            BuiltinMethod::ListInsert => {
                                let place = self.list_place(base)?;
                                let mut receiver_ty = self.ty(base);
                                while let Some(Type::Reference { inner, .. } | Type::Box(inner)) =
                                    receiver_ty
                                {
                                    receiver_ty = Some(*inner);
                                }
                                let Some(Type::List(element_ty)) = receiver_ty else {
                                    unreachable!("checked List insert receiver")
                                };
                                let element_ty = *element_ty;
                                let index = self.lower_expr(&arguments[0])?;
                                let index = read(self.scalar(index)?);
                                let value = if element_ty.is_scalar() {
                                    let value = self.lower_expr(&arguments[1])?;
                                    read(self.scalar(value)?)
                                } else {
                                    self.owned_element(&arguments[1], &element_ty)?
                                };
                                let target = self.list_target(place, base.span)?;
                                self.emit(
                                    expr.span,
                                    InstructionKind::ListInsert {
                                        target,
                                        index,
                                        value,
                                    },
                                    None,
                                );
                                return self.unit(expr.span);
                            }
                            BuiltinMethod::StringPushStr | BuiltinMethod::StringTryPushStr => {
                                return self.lower_string_push_str(
                                    expr,
                                    base,
                                    &arguments[0],
                                    method == BuiltinMethod::StringTryPushStr,
                                );
                            }
                            BuiltinMethod::ListLen
                            | BuiltinMethod::ListGet
                            | BuiltinMethod::Contains
                            | BuiltinMethod::IndexOf => {
                                return self.lower_collection_read(
                                    expr,
                                    base,
                                    Some(method),
                                    None,
                                    arguments,
                                );
                            }
                            BuiltinMethod::Reference(access) => {
                                let coerced = self
                                    .box_coercions
                                    .get(&(expr as *const Expr as usize))
                                    .copied()
                                    .unwrap_or(0);
                                if coerced > 0 {
                                    let (root, mut projections) = self.lower_place(base)?;
                                    for _ in 0..coerced {
                                        projections.push(Projection::Deref);
                                    }
                                    return self.address_chain(
                                        root,
                                        &projections,
                                        access,
                                        expr.span,
                                    );
                                }
                                if matches!(
                                    base.kind,
                                    ExprKind::Index { .. } | ExprKind::Field { .. }
                                ) {
                                    // A row, element or field that is itself an aggregate: the
                                    // chain of addresses is the reference, with `access` on
                                    // every level.
                                    let (root, projections) = self.lower_place(base)?;
                                    return self.address_chain(
                                        root,
                                        &projections,
                                        access,
                                        expr.span,
                                    );
                                }
                                let owner = self.lower_expr(base)?;
                                return self.borrow(owner, access);
                            }
                        }
                    }
                    let string = fact.string_method;
                    if string == Some(StrOp::Concat) {
                        // An owned aggregate slot can consume a freshly
                        // allocated String. Keep it live across later slots.
                        return self.lower_with_temporary_owner(expr).map(consume);
                    }
                    if string.is_some() {
                        return self.lower_collection_read(expr, base, None, string, arguments);
                    }
                    // Any other name is a call through a function-valued field.
                }
                self.lower_call(expr, callee, arguments)
            }
            ExprKind::Struct { fields, .. } => {
                let Some(Type::Struct(id)) = self.ty(expr) else {
                    return self.lower_partial_aggregate(fields.iter().map(|field| &field.value));
                };
                let types = self.types;
                let definition = &types[id.0 as usize];
                if let Some((base, overrides)) = fields
                    .split_last()
                    .filter(|(base, _)| base.name == memobits_syntax::RECORD_BASE)
                {
                    let scope = self.owned_locals.len();
                    let result = (|| {
                        // Capture overrides before evaluating the base. A failed
                        // call or propagation must release already staged owners.
                        let mut staged = Vec::with_capacity(overrides.len());
                        for field in overrides {
                            let slot = struct_field_index(definition, &field.name)?;
                            let local =
                                self.stage_replacement(&field.value, &definition.fields[slot].ty)?;
                            staged.push((slot, local, field.span));
                        }
                        let owner = self.stage_replacement(&base.value, &Type::Struct(id))?;
                        let root = op(Source::Local(owner), expr.span);
                        for (slot, local, span) in staged {
                            // Each temporary takes the old field and drops it at
                            // scope exit. Omitted fields stay in the moved base.
                            self.swap_into_place(
                                root,
                                &[Projection::FieldSlot(slot as u32)],
                                local,
                                span,
                            )?;
                        }
                        Some(owner)
                    })();
                    let Some(owner) = result else {
                        self.owned_locals.truncate(scope);
                        return None;
                    };
                    // Forward the whole local directly. Heap records cannot
                    // escape via a temporary SSA capture at this point.
                    let retained = self.owned_locals[scope..]
                        .iter()
                        .position(|id| *id == owner);
                    if let Some(index) = retained {
                        self.owned_locals.remove(scope + index);
                    }
                    self.end_owned_locals(scope, expr.span);
                    self.owned_locals.truncate(scope);
                    if retained.is_some() {
                        self.owned_locals.push(owner);
                    }
                    return Some(consume(op(Source::Local(owner), expr.span)));
                }
                // Evaluate and capture every initialiser in source order, then
                // hand them to StructNew in declaration order.
                let scope_start = self.owned_locals.len();
                let mut slots: Vec<Option<Operand>> = vec![None; definition.fields.len()];
                let generated = self.contextual_defaults.get(&self.id(expr));
                for init in fields
                    .iter()
                    .chain(generated.into_iter().flat_map(|defaults| defaults.0.iter()))
                {
                    let index = definition
                        .fields
                        .iter()
                        .position(|field| field.name == init.name)
                        .expect("checked struct field");
                    let ty = &definition.fields[index].ty;
                    if *ty == Type::String && self.is_fresh_string(&init.value) {
                        // Keep each finished temporary live while later fields evaluate.
                        let Some(staged) = self.lower_with_temporary_owner(&init.value) else {
                            self.owned_locals.truncate(scope_start);
                            return None;
                        };
                        slots[index] = Some(consume(staged));
                        continue;
                    }
                    let Some(value) = self.lower_expr(&init.value) else {
                        self.owned_locals.truncate(scope_start);
                        return None;
                    };
                    // A branch result (including ??) already has a local
                    // owner. Preserve it just like a named string move.
                    let operand = if *ty == Type::String
                        && matches!(value.source, Source::Local(id)
                            if self.function.locals[id.0 as usize].ty == Type::String)
                    {
                        // A later initializer can return or leave the loop.
                        // Register the move as a lexical owner before evaluating it.
                        let staged = self.hidden_local(
                            "String field initializer",
                            Type::String,
                            init.value.span,
                        );
                        self.initialize_local(staged, consume(value), init.value.span);
                        consume(op(Source::Local(staged), init.value.span))
                    } else if matches!(ty, Type::List(_) | Type::Box(_))
                        || (matches!(ty, Type::Enum(_)) && self.is_string_owner_struct(ty))
                        || self.is_string_tuple(ty)
                        || self.is_string_transport_owner(ty)
                        || (matches!(ty, Type::Array { .. }) && self.is_string_owner_struct(ty))
                    {
                        let Some(owned) = self.owned_to(value, ty) else {
                            self.owned_locals.truncate(scope_start);
                            return None;
                        };
                        let staged = self.hidden_local(
                            "nested String tuple field",
                            ty.clone(),
                            init.value.span,
                        );
                        self.initialize_local(staged, owned, init.value.span);
                        consume(op(Source::Local(staged), init.value.span))
                    } else if let Some(operand) = self.owned_captured(value, ty) {
                        operand
                    } else {
                        self.owned_locals.truncate(scope_start);
                        return None;
                    };
                    slots[index] = Some(operand);
                }
                let result = self.emit(
                    expr.span,
                    InstructionKind::StructNew {
                        ty: id,
                        fields: slots
                            .into_iter()
                            .map(|slot| slot.expect("checked complete struct literal"))
                            .collect(),
                    },
                    Some(Type::Struct(id)),
                );
                self.end_owned_locals(scope_start, expr.span);
                self.owned_locals.truncate(scope_start);
                result
            }
            ExprKind::Block(block) => {
                // A fresh tail value must reach its destination before
                // lexical cleanup. Only fresh results need a new slot:
                // a discarded block ending in an outer local never moves it.
                if Self::has_fresh_tail(expr) {
                    if let Some(ty) = self.ty(expr).filter(|ty| self.owns_storage(ty)) {
                        let owner = self.hidden_local("block result", ty.clone(), expr.span);
                        self.lower_branch_into(expr, &(owner, ty))?;
                        self.owned_locals.push(owner);
                        return Some(op(Source::Local(owner), expr.span));
                    }
                }
                self.lower_block(block)
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.lower_if(expr, condition, then_branch, else_branch.as_deref()),
            ExprKind::Match { scrutinee, arms } => self.lower_match(expr, scrutinee, arms),
        }
    }
    fn owns_storage(&self, ty: &Type) -> bool {
        matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || is_string_owner_aggregate_type(self.types, ty)
    }
    /// End a hidden owner local that no binding takes over. Cleanup is
    /// directed by the type and the active variant, so it releases exactly
    /// the owned parts the value holds.
    fn release_owned(&mut self, local: LocalId, ty: &Type, span: Span) {
        let end = match ty {
            Type::String => InstructionKind::EndStringLocal { local },
            Type::List(_) | Type::Box(_) => InstructionKind::EndListLocal { local },
            _ if self.owns_storage(ty) => InstructionKind::EndStructLocal { local },
            _ => return,
        };
        self.emit(span, end, None);
    }
    /// An enum variant construction. Payload arguments are evaluated and
    /// captured left to right, then handed to `EnumNew` in declaration order.
    fn lower_variant(&mut self, expr: &Expr, arguments: &[Expr]) -> Option<Operand> {
        let VariantUse {
            enum_id, variant, ..
        } = self.variants[&self.id(expr)];
        let Some(id) = enum_id else {
            return self.lower_partial_aggregate(arguments.iter());
        };
        self.construct_variant(expr.span, id, variant, arguments)
    }

    fn construct_variant(
        &mut self,
        span: Span,
        id: memobits_ir::TypeId,
        variant: u32,
        arguments: &[Expr],
    ) -> Option<Operand> {
        let types = self.types;
        let declared = &types[id.0 as usize].variants[variant as usize];
        let mut payload = Vec::with_capacity(arguments.len());
        for (index, (argument, ty)) in arguments.iter().zip(&declared.payload).enumerate() {
            let value = self.lower_expr(argument)?;
            let value = self.stage_fresh_call(value, ty, argument.span);
            // A later payload may leave this scope before EnumNew. A
            // consumed capture has no lexical cleanup on that path.
            if index + 1 < arguments.len() && self.owns_storage(ty) {
                let owned = self.owned_to(value, ty)?;
                let staged = self.hidden_local("enum payload", ty.clone(), argument.span);
                self.initialize_local(staged, owned, argument.span);
                payload.push(consume(op(Source::Local(staged), argument.span)));
                continue;
            }
            // String is the only Ok payload, so it can move at construction
            // without an intervening capture for argument evaluation order.
            let value = if ty == &Type::String
                && types[id.0 as usize].entry_outcome == Some(memobits_ir::EntryOutcome::Result)
                && variant == 0
            {
                self.owned_to(value, ty)?
            } else if self.is_string_tuple(ty) {
                let owned = self.owned_to(value, ty)?;
                let staged =
                    self.hidden_local("enum String tuple payload", ty.clone(), argument.span);
                self.initialize_local(staged, owned, argument.span);
                consume(op(Source::Local(staged), argument.span))
            } else if *ty != Type::String
                && self.owns_storage(ty)
                && !matches!(value.source, Source::Local(_))
            {
                // A freshly built owner (struct or record literal, nested
                // variant, array) is staged in a hidden local first, like an
                // owner element, so its construction has a direct binding.
                let owned = self.owned_to(value, ty)?;
                let staged = self.hidden_local("enum owner payload", ty.clone(), argument.span);
                self.initialize_local(staged, owned, argument.span);
                self.owned_captured(consume(op(Source::Local(staged), argument.span)), ty)?
            } else {
                self.owned_captured(value, ty)?
            };
            payload.push(value);
        }
        self.emit(
            span,
            InstructionKind::EnumNew {
                ty: id,
                variant,
                payload,
            },
            Some(Type::Enum(id)),
        )
    }
    /// Evaluate a branch expression so that its owner value ends up in the
    /// sink's hidden local. `None` when no value reaches the end.
    fn lower_branch_into(&mut self, expr: &Expr, sink: &(LocalId, Type)) -> Option<()> {
        match &expr.kind {
            ExprKind::If { .. } | ExprKind::Match { .. } => {
                self.value_sink = Some(sink.clone());
                let result = self.lower_expr(expr);
                self.value_sink = None;
                result.map(|_| ())
            }
            ExprKind::Block(block) => self.lower_block_with(block, Some(sink)).map(|_| ()),
            _ => {
                let value = self.lower_expr(expr)?;
                self.deliver_to_sink(sink, value, expr.span)
            }
        }
    }
    /// The value sink for an `if`/`match`: the one a caller installed, or, for
    /// an owner-typed result, a fresh hidden local that this expression owns
    /// (the second element). Each branch moves its value into the sink, so no
    /// heap value crosses the join.
    fn take_value_sink(&mut self, expr: &Expr) -> (Option<(LocalId, Type)>, Option<LocalId>) {
        if let Some(sink) = self.value_sink.take() {
            return (Some(sink), None);
        }
        let Some(ty) = self.ty(expr) else {
            return (None, None);
        };
        if !(matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || self.is_string_owner_struct(&ty))
        {
            return (None, None);
        }
        let local = self.hidden_local("branch value", ty.clone(), expr.span);
        (Some((local, ty)), Some(local))
    }
    /// Result of an `if`/`match` that delivered into a sink: the unit
    /// placeholder for a caller-owned sink, or the owned hidden local (now
    /// registered for cleanup) for a sink the expression created.
    fn finish_value_sink(
        &mut self,
        expr: &Expr,
        own_sink: Option<LocalId>,
        reaches: bool,
    ) -> Option<Operand> {
        if !reaches {
            return None;
        }
        match own_sink {
            Some(local) => {
                self.owned_locals.push(local);
                Some(consume(op(Source::Local(local), expr.span)))
            }
            None => self.unit(expr.span),
        }
    }
    /// Move one branch value into the hidden local of a value sink.
    fn deliver_to_sink(
        &mut self,
        sink: &(LocalId, Type),
        value: Operand,
        span: Span,
    ) -> Option<()> {
        let owned = self.owned_to(value, &sink.1)?;
        self.emit(
            span,
            InstructionKind::Assign {
                target: sink.0,
                value: consume(owned),
                initialize: true,
            },
            None,
        );
        Some(())
    }
    fn join(&mut self, target: BlockId, value: Operand, span: Span) {
        let Some(value) = self.owned(value) else {
            return;
        };
        self.goto(target, vec![value], span);
    }
    fn lower_if(
        &mut self,
        expr: &Expr,
        condition: &Expr,
        then_branch: &Block,
        else_branch: Option<&Expr>,
    ) -> Option<Operand> {
        let (sink, own_sink) = self.take_value_sink(expr);
        let condition_value = self.lower_expr(condition)?;
        let condition_value = self.scalar(condition_value)?;
        let then_id = self.new_block();
        let else_id = self.new_block();
        let join_id = self.new_block();
        let result_ty = self.ty(expr).filter(|_| sink.is_none());
        let parameter = result_ty.map(|ty| {
            let id = self.new_value(ty);
            self.function.blocks[join_id.0 as usize].parameters.push(id);
            id
        });
        let current = self.current.expect("condition completed");
        self.finish(
            current,
            TerminatorKind::Branch {
                condition: read(condition_value),
                then_edge: Edge {
                    target: then_id,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: else_id,
                    arguments: Vec::new(),
                },
            },
            Some(condition.span),
        );
        self.current = Some(then_id);
        let mut reaches = false;
        if let Some(sink) = &sink {
            // Branch values move into the sink inside each branch.
            if self.lower_block_with(then_branch, Some(sink)).is_some() {
                self.goto(join_id, Vec::new(), then_branch.span);
                reaches = true;
            }
            self.current = Some(else_id);
            let delivered =
                else_branch.is_some_and(|other| self.lower_branch_into(other, sink).is_some());
            if delivered {
                self.goto(join_id, Vec::new(), expr.span);
                reaches = true;
            }
        } else {
            if let Some(value) = self.lower_block(then_branch) {
                self.join(join_id, value, then_branch.span);
                reaches = true;
            }
            self.current = Some(else_id);
            let else_value = match else_branch {
                Some(other) => self.lower_expr(other),
                None => self.unit(expr.span),
            };
            if let Some(value) = else_value {
                self.join(join_id, value, expr.span);
                reaches = true;
            }
        }
        self.current = reaches.then_some(join_id);
        if sink.is_some() {
            return self.finish_value_sink(expr, own_sink, reaches);
        }
        parameter.map(|id| op(Source::Value(id), expr.span))
    }
    fn lower_short_circuit(
        &mut self,
        expr: &Expr,
        operator: BinaryOp,
        left: &Expr,
        right: &Expr,
    ) -> Option<Operand> {
        let lhs = self.lower_expr(left)?;
        let lhs = self.scalar(lhs)?;
        let rhs_id = self.new_block();
        let bypass_id = self.new_block();
        let join_id = self.new_block();
        let result = self.new_value(Type::Primitive(Primitive::Bool));
        self.function.blocks[join_id.0 as usize]
            .parameters
            .push(result);
        let current = self.current.expect("left operand completed");
        let (then_id, else_id) = if operator == BinaryOp::And {
            (rhs_id, bypass_id)
        } else {
            (bypass_id, rhs_id)
        };
        self.finish(
            current,
            TerminatorKind::Branch {
                condition: read(lhs),
                then_edge: Edge {
                    target: then_id,
                    arguments: Vec::new(),
                },
                else_edge: Edge {
                    target: else_id,
                    arguments: Vec::new(),
                },
            },
            Some(left.span),
        );
        self.current = Some(rhs_id);
        let rhs_scope = self.owned_locals.len();
        let rhs = self
            .lower_expr(right)
            .and_then(|operand| self.scalar(operand));
        if let Some(rhs) = rhs {
            // A logical operator produces an owned Bool, even when its RHS
            // reads a reference. Do not forward the read-only Load result
            // into the join as an owned value.
            let rhs = if matches!(self.ty(right), Some(Type::Reference { .. }))
                || matches!(right.kind, ExprKind::Index { .. } | ExprKind::Field { .. })
            {
                let neutral = self.constant(
                    right.span,
                    Constant::Bool(true),
                    Type::Primitive(Primitive::Bool),
                )?;
                self.emit(
                    right.span,
                    InstructionKind::Binary {
                        op: BinaryOp::Equal,
                        left: read(neutral),
                        right: read(rhs),
                    },
                    Some(Type::Primitive(Primitive::Bool)),
                )?
            } else {
                rhs
            };
            self.end_owned_locals(rhs_scope, right.span);
            self.owned_locals.truncate(rhs_scope);
            self.join(join_id, rhs, right.span);
        } else {
            self.owned_locals.truncate(rhs_scope);
        }
        self.current = Some(bypass_id);
        let bypass = self
            .constant(
                expr.span,
                Constant::Bool(operator == BinaryOp::Or),
                Type::Primitive(Primitive::Bool),
            )
            .expect("live bypass");
        self.join(join_id, bypass, expr.span);
        self.current = Some(join_id);
        Some(op(Source::Value(result), expr.span))
    }
}

/// Receiver of a List-mutating method.
enum ListPlace {
    Local(LocalId),
    Element(Operand, Vec<Projection>),
}

fn access_mode(access: Access) -> UseMode {
    match access {
        Access::Owned => UseMode::Consume,
        Access::Borrow => UseMode::Borrow,
        Access::Share => UseMode::Share,
    }
}

#[cfg(test)]
mod local_index_tests {
    use super::{index_local_ids, LocalId};

    #[test]
    fn duplicate_addresses_keep_first_binding() {
        let ids = index_local_ids([(0, LocalId(0)), (7, LocalId(1)), (0, LocalId(2))]);
        assert_eq!(ids[&0], LocalId(0));
        assert_eq!(ids[&7], LocalId(1));
    }
}
