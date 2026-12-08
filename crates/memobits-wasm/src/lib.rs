//! Experimental WebAssembly backend for the validated primitive IR subset.
//!
//! The current output ABI maps `Bool`, 8-bit, and 16-bit values to `i32`,
//! `i32`/`u32` to Wasm `i32`, 64-bit integers to Wasm `i64`, and floats to
//! their Wasm float type. `Unit` has no exported result and is represented by
//! an internal zero-valued `i32` when an IR value is needed. These choices are
//! experimental and do not define a stable Memobits ABI.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_entry_abi as entry_abi;
use memobits_ir::{
    ArrayInit, BinaryOp, BlockId, Constant, ErrorAncestry, Function, FunctionId, Instruction,
    InstructionKind, LocalId, Operand, Primitive, Program, Source, StringSearchMode,
    TerminatorKind, Type, TypeDef, TypeDefKind, UnaryOp, UseMode, ValueId,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, CustomSection, DataSection, ElementSection, Elements,
    EntityType, ExportKind, ExportSection, Function as WasmFunction, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Instruction as WasmInstruction, MemArg,
    MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection, ValType,
};

mod arrays;
mod box_cell;
mod float_format;
mod function_values;
mod interpolation;
mod layout;
mod list_descriptor;
mod memory;
mod numerics;
mod operations;
mod recursive;
mod string_descriptor;
mod string_heap;
mod utf8;
mod validation;
use arrays::{array_cell, array_cell_of, emit_array_copy};
/// One borrowed-String Option path: four frame offsets describing a payload.
type StringOptionPath = Vec<(u32, u32, u32, u32)>;

#[cfg(test)]
use layout::VariantLayout;
use layout::{
    aggregate_layout, struct_layouts, type_has_string_storage, type_layout, FieldStorage,
    StructLayout, STRUCT_LAYOUT_OVERFLOW,
};
use memory::{LayoutError, StaticLayout};
use operations::emit_numeric_cast;
use validation::{
    primitive_signature, supported_type, unsupported_instruction, validate_string_struct_borrows,
};

fn diagnostic(message: impl Into<String>, span: Option<Span>) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(
        DiagnosticCode::new(Category::StaticOperation, 900).expect("static LE code"),
        Severity::Error,
        message,
    );
    diagnostic.span = span;
    diagnostic
}

/// Compile a validated, ownership-safe primitive IR program to a Wasm module.
///
/// `exports` maps the external Wasm export spelling to a function ID in
/// `program`. The caller selects the application entry or library exports from
/// project metadata; this backend deliberately does not infer visibility or
/// package roots. Only exported functions and their transitive direct callees
/// are emitted, retaining their relative Program order. All source IR is
/// validated and checked before this artifact selection.
///
/// Internal direct calls support borrow/share references to non-Unit primitives,
/// to (nested) fixed arrays of them and to structs. Error references can be
/// passed to parameters of a nominal ancestor at the same address. Calls also
/// support owned array and struct parameters (copied into the callee's frame)
/// and array and struct results (written through a hidden pointer to
/// caller-allocated storage). Exported
/// signatures remain primitive-only; reference, array and struct ABIs are not
/// defined. Indirect calls, reference results and other
/// pointees are rejected.
/// Integer arithmetic and array indexing are checked in every profile. A failed
/// check records its reason and source location in the exported `__mb_trap`
/// global (see [`TrapReason`]) and then traps with Wasm `unreachable`, so the
/// host runtime can report a language-level runtime error.
pub fn compile(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> Result<Vec<u8>, Vec<Diagnostic>> {
    compile_with(program, exports, &CompileOptions::default())
}

/// Default stack size in bytes (1 MiB), matching `[build].stack_size`.
pub const DEFAULT_STACK_SIZE: u32 = 1024 * 1024;

/// Reserved low addresses: address zero stays unused and the stack begins at
/// this offset.
pub const RESERVED_BYTES: u32 = 16;

/// Backend settings. The experimental ABI is not stable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompileOptions {
    /// Stack size in bytes; a non-zero multiple of 16 that fits a 32-bit memory.
    pub stack_size: u32,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            stack_size: DEFAULT_STACK_SIZE,
        }
    }
}

/// First address after the stack. An outcome entry places its return cell
/// here. `None` when the layout does not fit 32-bit memory.
pub fn static_data_start(stack_size: u32) -> Option<u32> {
    align_up(RESERVED_BYTES.checked_add(stack_size)?, 16)
}

/// Like [`compile`], with explicit backend settings.
pub fn compile_with(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &CompileOptions,
) -> Result<Vec<u8>, Vec<Diagnostic>> {
    compile_traced(program, exports, options).map(|compiled| compiled.bytes)
}

/// A compiled module together with the source spans of its trap sites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compiled {
    pub bytes: Vec<u8>,
    /// `trap_sites[i]` is the span of location id `i + 1` as stored in the
    /// `__mb_trap` global. The caller owns source text, so it maps spans to
    /// file, line and column and may embed the result in a custom section named
    /// [`TRAP_SECTION`].
    pub trap_sites: Vec<Span>,
}

/// Like [`compile_with`], also returning the trap-site spans.
pub fn compile_traced(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_target(program, exports, options, false, false, false)
}

/// Compile a core Wasm package library. Owned heap values expose private
/// memory and allocator hooks for the package runtime bridge.
pub fn compile_package_traced(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_target(program, exports, options, false, false, true)
}

/// Compile an application that may call binary package exports. Private
/// allocator hooks are emitted only when a package signature needs them.
pub fn compile_package_application_traced(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    let exports = BTreeMap::from([(entry_abi::ENTRY_EXPORT.into(), entry)]);
    compile_target(program, &exports, options, true, false, true)
}

/// Compile a library artifact whose selected exports are adapted for the
/// Component Model. The private component helpers are emitted only when an
/// exported signature contains `String`.
pub fn compile_component_traced(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_target(program, exports, options, false, true, false)
}

/// Compile the project's application entry. A supported outcome result uses
/// the private versioned application runner adapter.
pub fn compile_application_traced(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    let exports = BTreeMap::from([(entry_abi::ENTRY_EXPORT.into(), entry)]);
    compile_target(program, &exports, options, true, false, false)
}

/// Compile an application artifact for Component Model export adaptation.
pub fn compile_component_application_traced(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    let exports = BTreeMap::from([(entry_abi::ENTRY_EXPORT.into(), entry)]);
    compile_target(program, &exports, options, true, true, false)
}

fn compile_target(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &CompileOptions,
    application: bool,
    component_abi: bool,
    package_abi: bool,
) -> Result<Compiled, Vec<Diagnostic>> {
    let stack_size = options.stack_size;
    let Some(mut static_layout) = StaticLayout::new(stack_size) else {
        return Err(vec![diagnostic(
            format!(
                "invalid stack size {stack_size}: it must be a non-zero multiple of 16 bytes that fits a 32-bit memory"
            ),
            None,
        )]);
    };
    if let Err(errors) = program.validate() {
        return Err(errors
            .into_iter()
            .map(|error| {
                let span = error
                    .function
                    .and_then(|id| program.functions.get(id.0 as usize))
                    .map(|function| function.span);
                diagnostic(format!("invalid IR: {}", error.message), span)
            })
            .collect());
    }
    let ownership = memobits_ownership::check_ownership(program);
    if !ownership.is_empty() {
        return Err(ownership);
    }
    let mut function_value_errors = Vec::new();
    for id in exports.values() {
        if let Some(function) = program.functions.get(id.0 as usize) {
            if function_values::signature_has_function(program, &function.signature) {
                function_value_errors.push(diagnostic(
                    "Wasm exported signatures cannot use function values; the external function ABI is not defined",
                    Some(function.span),
                ));
            }
        }
    }
    if !function_value_errors.is_empty() {
        return Err(function_value_errors);
    }
    // Function values become plain `u64` scalars from here on.
    // Heap facts follow calls through function values, so they come from the
    // typed program; the erased copy only has plain scalars left.
    let heap_strings = program.heap_strings();
    let erased = function_values::erase(program);
    let calls = erased.calls;
    let program = &erased.program;
    let structs = match struct_layouts(&program.types) {
        Ok(structs) => structs,
        Err(message) => return Err(vec![diagnostic(message, None)]),
    };
    let mut errors = Vec::new();
    for (name, function) in exports {
        let Some(function_body) = program.functions.get(function.0 as usize) else {
            errors.push(diagnostic(
                format!(
                    "Wasm export '{name}' refers to missing function {:?}",
                    function
                ),
                None,
            ));
            continue;
        };
        if host_import(function_body).is_some() {
            errors.push(diagnostic(
                format!(
                    "host import function '{}' cannot be exported",
                    function_body.path.name
                ),
                Some(function_body.span),
            ));
        }
    }
    let mut entry = None;
    let mut library_adapters = Vec::new();
    for (alias, id) in exports {
        if let Some(function) = program.functions.get(id.0 as usize) {
            if !component_abi
                && (!package_abi || application)
                && (function
                    .signature
                    .parameters
                    .iter()
                    .any(|p| p.ty == Type::String)
                    || *function.signature.result == Type::String)
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot use String; the external String ABI is not defined",
                    Some(function.span),
                ));
                continue;
            }
            let has_list = function
                .signature
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.ty, Type::List(_)))
                || matches!(function.signature.result.as_ref(), Type::List(_));
            let unsupported_list =
                function.signature.parameters.iter().any(|parameter| {
                    matches!(parameter.ty, Type::List(_))
                        && (!(component_abi
                            || package_abi
                                && !application
                                && (parameter.access == memobits_ir::Access::Owned
                                    || package_reference_supported(program, &parameter.ty)))
                            || !component_list_supported(&parameter.ty))
                }) || matches!(function.signature.result.as_ref(), Type::List(_))
                    && (!(component_abi || package_abi && !application)
                        || !component_list_supported(&function.signature.result));
            if has_list && unsupported_list {
                errors.push(diagnostic(
                    if component_abi {
                        "Component list exports currently support only primitive or String elements"
                    } else {
                        "Wasm exported signatures cannot use List; the external List ABI is not defined"
                    },
                    Some(function.span),
                ));
                continue;
            }
            if function
                .signature
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.ty, Type::Box(_)))
                || matches!(function.signature.result.as_ref(), Type::Box(_))
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot use Box; the external Box ABI is not defined",
                    Some(function.span),
                ));
                continue;
            }
            match outcome_entry(program, function, &structs, static_layout, application) {
                Ok(Some(adapter)) => {
                    static_layout = adapter.static_layout;
                    if application {
                        entry = Some(adapter);
                    } else {
                        library_adapters.push(LibraryAdapter {
                            alias: alias.clone(),
                            function: *id,
                            adapter,
                        });
                    }
                    continue;
                }
                Ok(None) => {}
                Err(message) => {
                    errors.push(diagnostic(message, Some(function.span)));
                    continue;
                }
            }
            if !component_abi
                && !(package_abi
                    && !application
                    && function.signature.parameters.iter().all(|p| {
                        !matches!(p.ty, Type::Struct(_))
                            || package_reference_supported(program, &p.ty)
                    }))
                && function.signature.parameters.iter().any(|parameter| {
                    matches!(parameter.ty, Type::Struct(_))
                        && !is_empty_struct(program, &parameter.ty)
                })
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot take structs or struct references; the external struct ABI is not defined",
                    Some(function.span),
                ));
            } else if (!component_abi
                || !function.signature.parameters.iter().all(|parameter| {
                    !matches!(parameter.ty, Type::Enum(_))
                        || component_enum_supported(program, &parameter.ty)
                }))
                && !(package_abi
                    && !application
                    && function.signature.parameters.iter().all(|parameter| {
                        !matches!(parameter.ty, Type::Enum(_))
                            || package_reference_supported(program, &parameter.ty)
                    }))
                && function
                    .signature
                    .parameters
                    .iter()
                    .any(|p| matches!(p.ty, Type::Enum(_)))
            {
                errors.push(diagnostic(
                    if component_abi {
                        "Component enum exports currently support unit cases and one primitive, String, supported List, or record payload per case"
                    } else {
                        "Wasm exported signatures cannot take enums or enum references; the external enum ABI is not defined"
                    },
                    Some(function.span),
                ));
            } else if (!component_abi
                || !component_enum_supported(program, &function.signature.result))
                && !(package_abi
                    && !application
                    && (package_enum_supported(program, &function.signature.result)
                        || function.signature.borrowed_result_source.is_some()))
                && matches!(function.signature.result.as_ref(), Type::Enum(_))
            {
                errors.push(diagnostic(
                    if component_abi {
                        "Component enum exports currently support unit cases and one primitive, String, supported List, or record payload per case"
                    } else {
                        "Wasm exported signatures cannot return enums; the external enum ABI is not defined"
                    },
                    Some(function.span),
                ));
            } else if !component_abi
                && !(package_abi
                    && !application
                    && package_record_supported(program, &function.signature.result))
                && matches!(function.signature.result.as_ref(), Type::Struct(_))
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot return structs; the external struct ABI is not defined",
                    Some(function.span),
                ));
            } else if !component_abi
                && !(package_abi
                    && !application
                    && function.signature.parameters.iter().all(|parameter| {
                        !matches!(parameter.ty, Type::Array { .. })
                            || package_reference_supported(program, &parameter.ty)
                    }))
                && function
                    .signature
                    .parameters
                    .iter()
                    .any(|p| matches!(p.ty, Type::Array { .. }))
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot take arrays or array references; the external array ABI is not defined",
                    Some(function.span),
                ));
            } else if !component_abi
                && !(package_abi
                    && !application
                    && package_array_supported(program, &function.signature.result))
                && matches!(function.signature.result.as_ref(), Type::Array { .. })
            {
                errors.push(diagnostic(
                    "Wasm exported signatures cannot return arrays; the external array ABI is not defined",
                    Some(function.span),
                ));
            } else if component_abi
                && (function.signature.parameters.iter().any(|p| {
                    matches!(p.ty, Type::Array { .. }) && !component_array_supported(program, &p.ty)
                }) || matches!(function.signature.result.as_ref(), Type::Array { .. })
                    && !component_array_supported(program, &function.signature.result))
            {
                errors.push(diagnostic(
                    "Component fixed arrays currently support non-empty primitive, String, supported List, unit, primitive-, String-, supported List- or supported record-payload enum, supported record, and nested fixed array elements",
                    Some(function.span),
                ));
            } else if !function
                .signature
                .parameters
                .iter()
                .enumerate()
                .all(|(index, p)| {
                    (p.access == memobits_ir::Access::Owned
                        && (matches!(p.ty, Type::Primitive(_))
                            || is_empty_struct(program, &p.ty)
                            || package_abi && !application && p.ty == Type::String
                            || package_abi && !application && component_list_supported(&p.ty)
                            || package_abi
                                && !application
                                && matches!(p.ty, Type::Struct(_))
                                && package_record_supported(program, &p.ty)
                            || package_abi
                                && !application
                                && matches!(p.ty, Type::Enum(_))
                                && package_enum_supported(program, &p.ty)
                            || package_abi
                                && !application
                                && matches!(p.ty, Type::Array { .. })
                                && package_array_supported(program, &p.ty)
                            || component_abi
                                && (p.ty == Type::String
                                    || component_list_supported(&p.ty)
                                    || component_array_supported(program, &p.ty)
                                    || matches!(p.ty, Type::Struct(_))
                                    || matches!(p.ty, Type::Enum(_))
                                        && component_enum_supported(program, &p.ty))))
                        || component_abi
                            && function.signature.borrowed_result_source == Some(index)
                            && p.access != memobits_ir::Access::Owned
                            && p.ty == Type::String
                        || package_abi
                            && !application
                            && p.access != memobits_ir::Access::Owned
                            && package_reference_supported(program, &p.ty)
                })
                || !matches!(function.signature.result.as_ref(), Type::Primitive(_))
                    && !(package_abi
                        && !application
                        && (*function.signature.result == Type::String
                            || component_list_supported(&function.signature.result)
                            || package_record_supported(program, &function.signature.result)
                            || package_enum_supported(program, &function.signature.result)
                            || function.signature.borrowed_result_source.is_some()
                            || package_array_supported(program, &function.signature.result)))
                    && !(component_abi
                        && (*function.signature.result == Type::String
                            || component_list_supported(&function.signature.result)
                            || component_array_supported(program, &function.signature.result)
                            || matches!(function.signature.result.as_ref(), Type::Struct(_))
                            || matches!(function.signature.result.as_ref(), Type::Enum(_))
                                && component_enum_supported(program, &function.signature.result)))
            {
                errors.push(diagnostic(
                    "Wasm exported reference signatures have no defined external ABI",
                    Some(function.span),
                ));
            }
        }
    }
    if !library_adapters.is_empty() {
        if let Some(id) = exports.get(entry_abi::MEMORY_EXPORT) {
            errors.push(diagnostic(
                format!(
                    "export name '{}' is reserved for outcome memory",
                    entry_abi::MEMORY_EXPORT
                ),
                program
                    .functions
                    .get(id.0 as usize)
                    .map(|function| function.span),
            ));
        }
    }
    for function in &program.functions {
        if let Some((module, name)) = host_import(function) {
            let parameters = &function.signature.parameters;
            let owned = |index: usize, ty: Type| {
                parameters.get(index).is_some_and(|parameter| {
                    parameter.access == memobits_ir::Access::Owned && parameter.ty == ty
                })
            };
            let matches_capability = module == "memobits:console"
                && match name {
                    "write_i32" => {
                        parameters.len() == 1
                            && owned(0, Type::Primitive(Primitive::I32))
                            && function.signature.result.as_ref()
                                == &Type::Primitive(Primitive::Unit)
                    }
                    "read_scalar" => {
                        parameters.is_empty()
                            && function.signature.result.as_ref()
                                == &Type::Primitive(Primitive::U32)
                    }
                    "write_scalar" => {
                        parameters.len() == 1
                            && owned(0, Type::Primitive(Primitive::U32))
                            && function.signature.result.as_ref()
                                == &Type::Primitive(Primitive::Unit)
                    }
                    "write_str" => {
                        parameters.len() == 1
                            && parameters[0].ty == Type::String
                            && matches!(
                                parameters[0].access,
                                memobits_ir::Access::Owned | memobits_ir::Access::Borrow
                            )
                            && function.signature.result.as_ref()
                                == &Type::Primitive(Primitive::Unit)
                    }
                    "read_into" | "read_line_into" => {
                        let result = if name == "read_into" {
                            Primitive::U32
                        } else {
                            Primitive::I32
                        };
                        parameters.len() == 1
                            && parameters[0].access == memobits_ir::Access::Share
                            && matches!(&parameters[0].ty, Type::Array { element, .. }
                                if **element == Type::Primitive(Primitive::U8))
                            && function.signature.result.as_ref() == &Type::Primitive(result)
                    }
                    "read_line" => {
                        parameters.is_empty()
                            && matches!(function.signature.result.as_ref(),
                                Type::Enum(id) if program.types.get(id.0 as usize)
                                    .is_some_and(|definition| definition.is_string_option()))
                    }
                    _ => false,
                };
            let matches_binary_package = module.starts_with("memobits:package:")
                && module.len() > "memobits:package:".len()
                && parameters.iter().all(|parameter| {
                    (parameter.access == memobits_ir::Access::Owned
                        && (parameter.ty == Type::String
                            || component_list_supported(&parameter.ty)
                            || package_record_supported(program, &parameter.ty)
                            || package_enum_supported(program, &parameter.ty)
                            || package_array_supported(program, &parameter.ty)
                            || matches!(parameter.ty, Type::Primitive(primitive) if primitive != Primitive::Unit)
                            || is_empty_struct(program, &parameter.ty)))
                        || (parameter.access != memobits_ir::Access::Owned
                            && package_reference_supported(program, &parameter.ty))
                })
                && (function.signature.result.as_ref() == &Type::Primitive(Primitive::Unit)
                    || function.signature.result.as_ref() == &Type::String
                    || component_list_supported(&function.signature.result)
                    || package_record_supported(program, &function.signature.result)
                    || package_enum_supported(program, &function.signature.result)
                    || function.signature.borrowed_result_source.is_some()
                    || package_array_supported(program, &function.signature.result)
                    || matches!(function.signature.result.as_ref(), Type::Primitive(primitive) if *primitive != Primitive::Unit));
            if !matches_capability && !matches_binary_package {
                errors.push(diagnostic(
                    "unsupported typed host import; expected a declared Memobits package function or a supported memobits:console capability",
                    Some(function.span),
                ));
            }
        }
        let uses = value_use_counts(function);
        validate_string_struct_borrows(program, function, &structs, &uses, &mut errors);
        if let Err(error) =
            FrameLayout::for_function_in(&program.types, &structs, function, stack_size)
        {
            errors.push(diagnostic(error.message, error.span));
        }
        let aliases = construction_aliases(function, &uses);
        let swapped_places: HashSet<memobits_ir::ValueId> = function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match &instruction.kind {
                InstructionKind::SwapPlaces { left, right } => Some([left, right]),
                _ => None,
            })
            .flatten()
            .filter_map(|operand| match operand.source {
                Source::Value(value) => Some(value),
                _ => None,
            })
            .collect();
        for block in &function.blocks {
            // Literal descriptors have zero allocation provenance.
            let mut string_literals = HashSet::new();
            for instruction in &block.instructions {
                match &instruction.kind {
                    InstructionKind::Constant(Constant::String(_)) => {
                        string_literals.extend(instruction.output);
                    }
                    InstructionKind::StructNew { ty, fields }
                        if structs[ty.0 as usize].has_string_fields() =>
                    {
                        let TypeDefKind::Struct { fields: declared } =
                            &program.types[ty.0 as usize].kind
                        else {
                            unreachable!("validated StructNew type");
                        };
                        for (field, operand) in declared.iter().zip(fields) {
                            if field.ty != Type::String {
                                continue;
                            }
                            let message = match operand.source {
                                Source::Value(id) if string_literals.contains(&id) => continue,
                                // An owned String local holds either a static
                                // literal descriptor (zero allocation, released
                                // as a no-op) or heap text the facts track, so a
                                // move is sound whether or not it is a heap owner:
                                // owned parameters, literal bindings, and call
                                // results alike.
                                Source::Local(local)
                                    if function.locals[local.0 as usize].ty == Type::String
                                        && operand.mode == memobits_ir::UseMode::Consume =>
                                {
                                    if instruction
                                        .output
                                        .is_some_and(|id| aliases.contains_key(&id.0))
                                    {
                                        continue;
                                    }
                                    "a struct initialized from a String move or call requires a direct new local binding"
                                }
                                _ => {
                                    "a String struct field requires a String literal, a move of a named String, concat, or a direct internal String-returning call"
                                }
                            };
                            errors.push(diagnostic(message, operand.span.or(instruction.span)));
                        }
                    }
                    InstructionKind::FieldAddr { access, base, .. }
                        if matches!(instruction.output.map(|id| &function.values[id.0 as usize]),
                            Some(Type::Reference { inner, .. }) if **inner == Type::String)
                            && !instruction
                                .output
                                .is_some_and(|id| swapped_places.contains(&id))
                            && (*access != memobits_ir::Access::Borrow
                                || !field_addr_rooted_at_local(function, base.source)) =>
                    {
                        errors.push(diagnostic(
                            "a String struct field can only be read through a borrow of a named local field or replaced directly on a mutable local using a named String, literal, concat, or direct internal String call",
                            instruction.span,
                        ));
                    }
                    _ => {}
                }
                if let Some(message) = unsupported_instruction(instruction) {
                    errors.push(diagnostic(message, instruction.span));
                }
            }
        }
        if !primitive_signature(
            function.signature.parameters.iter(),
            &function.signature.result,
        ) {
            errors.push(diagnostic(
                "Wasm backend supports primitive or array results and primitive, array or borrow/share parameters only",
                Some(function.span),
            ));
        }
        if function
            .locals
            .iter()
            .any(|local| !supported_type(&local.ty))
            || function.values.iter().any(|ty| !supported_type(ty))
        {
            errors.push(diagnostic(
                "Wasm backend supports primitive and borrow/share primitive locals and values only",
                Some(function.span),
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    encode(
        program,
        exports,
        stack_size,
        entry,
        library_adapters,
        &calls,
        &heap_strings,
        component_abi,
        package_abi,
    )
    .map(|(bytes, trap_sites)| Compiled { bytes, trap_sites })
    .map_err(|message| vec![diagnostic(message, None)])
}

fn host_import(function: &Function) -> Option<(&str, &str)> {
    let module = function.path.module.as_slice();
    if module.len() == 2 && module[0] == memobits_ir::HOST_IMPORT_MODULE {
        Some((module[1].as_str(), function.path.name.as_str()))
    } else {
        None
    }
}

/// String field reads are restricted to addresses reached through a named
/// local owner. Nested tuple projections produce SSA values between the owner
/// and the String field, so checking only for a direct local base rejects
/// `record.values.0` despite the projection still being rooted in `record`.
fn field_addr_rooted_at_local(function: &Function, source: Source) -> bool {
    fn rooted(
        function: &Function,
        source: Source,
        producers: &HashMap<memobits_ir::ValueId, &Instruction>,
        visited: &mut HashSet<memobits_ir::ValueId>,
    ) -> bool {
        match source {
            Source::Local(local) => function.locals.get(local.0 as usize).is_some(),
            Source::Value(value) if visited.insert(value) => {
                let result = producers.get(&value).is_some_and(|instruction| {
                    let (InstructionKind::FieldAddr {
                        base,
                        access: memobits_ir::Access::Borrow,
                        ..
                    }
                    | InstructionKind::ElementAddr {
                        base,
                        access: memobits_ir::Access::Borrow,
                        ..
                    }
                    | InstructionKind::VariantAddr {
                        base,
                        access: memobits_ir::Access::Borrow,
                        ..
                    }) = &instruction.kind
                    else {
                        return false;
                    };
                    rooted(function, base.source, producers, visited)
                });
                visited.remove(&value);
                result
            }
            _ => false,
        }
    }

    let producers: HashMap<_, _> = function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| instruction.output.map(|output| (output, instruction)))
        .collect();
    rooted(function, source, &producers, &mut HashSet::new())
}

/// Identity of an array cell owner within one function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Local(u32),
    Value(u32),
}

/// Inline storage for an array-typed local or value. Nested arrays are laid
/// out contiguously row by row, so a cell is just an offset and a byte size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ArrayCell {
    offset: u32,
    size: u32,
}

/// Address-taken primitive owners have one authoritative cell per activation.
/// Reference locals and values carry the cell address rather than own a cell.
#[derive(Clone, Debug, PartialEq, Eq)]
struct FrameLayout {
    slots: BTreeMap<u32, FrameSlot>,
    /// Every array- or struct-typed local and value owns one inline cell.
    arrays: BTreeMap<Slot, ArrayCell>,
    /// Layout of each struct type, indexed by `TypeId`.
    structs: Vec<StructLayout>,
    /// Environment record of each closure value (by output value): one 32-bit
    /// capture address per capture.
    closures: BTreeMap<u32, u32>,
    /// Clipped String descriptors owned by individual StringView sites.
    views: BTreeMap<u32, u32>,
    /// Borrowed result descriptors owned by individual call results.
    returned_views: BTreeMap<u32, u32>,
    size: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FrameSlot {
    local: LocalId,
    offset: u32,
    size: u32,
    align: u32,
    ty: Primitive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FrameLayoutError {
    message: String,
    span: Option<Span>,
}

impl FrameLayout {
    /// Layout for a function that uses no struct types.
    #[cfg(test)]
    fn for_function(function: &Function) -> Result<Self, FrameLayoutError> {
        Self::for_function_in(&[], &[], function, DEFAULT_STACK_SIZE)
    }

    /// Lay out one activation frame. A frame larger than `stack_size` can never
    /// run, so it is a compile-time diagnostic; source-supplied array lengths
    /// therefore cannot request memory beyond the configured stack.
    fn for_function_in(
        types: &[TypeDef],
        structs: &[StructLayout],
        function: &Function,
        stack_size: u32,
    ) -> Result<Self, FrameLayoutError> {
        let mut owners = BTreeSet::new();
        for block in &function.blocks {
            for instruction in &block.instructions {
                let InstructionKind::Borrow { owner, .. } = &instruction.kind else {
                    continue;
                };
                let error = |message: String| FrameLayoutError {
                    message,
                    span: owner.span.or(instruction.span),
                };
                let ty = match owner.source {
                    Source::Local(local) => {
                        &function
                            .locals
                            .get(local.0 as usize)
                            .ok_or_else(|| {
                                error(format!("borrow owner local {:?} is out of range", local))
                            })?
                            .ty
                    }
                    Source::Value(value) => {
                        function.values.get(value.0 as usize).ok_or_else(|| {
                            error(format!("borrow owner value {:?} is out of range", value))
                        })?
                    }
                    Source::Function(_) => {
                        return Err(error(
                            "borrowing a function is not supported by frame layout".into(),
                        ));
                    }
                };
                match ty {
                    Type::Primitive(primitive) => {
                        let Source::Local(local) = owner.source else {
                            return Err(error("borrowing a primitive temporary is not supported by frame layout".into()));
                        };
                        storage_layout(*primitive).map_err(error)?;
                        owners.insert(local.0);
                    }
                    Type::Reference { access: memobits_ir::Access::Borrow | memobits_ir::Access::Share, inner } => {
                        match inner.as_ref() {
                            Type::Primitive(primitive) => {
                                storage_layout(*primitive).map_err(error)?;
                            }
                            Type::String | Type::List(_) | Type::Box(_) | Type::Array { .. } | Type::Struct(_) | Type::Enum(_) => {}
                            _ => return Err(error("nested or non-primitive references are not supported by frame layout".into())),
                        }
                        // A reference already carries its owner's address. Reborrowing
                        // it must never create a second authoritative owner cell.
                    }
                    // An array owner already has its cell (one per array local or value).
                    Type::String | Type::List(_) | Type::Box(_) | Type::Array { .. } | Type::Struct(_) | Type::Enum(_) => {}
                    _ => return Err(error("Owned references and non-primitive owners are not supported by frame layout".into())),
                }
            }
        }

        let mut slots = BTreeMap::new();
        let mut offset = 0u32;
        for local_index in owners {
            let local_id = LocalId(local_index);
            let local = &function.locals[local_index as usize];
            let Type::Primitive(ty) = local.ty else {
                unreachable!("owner type was checked above")
            };
            let (size, align) = storage_layout(ty).expect("type checked above");
            offset = align_up(offset, align).ok_or_else(|| FrameLayoutError {
                message: "owner frame layout exceeds the 32-bit address space".into(),
                span: Some(local.span),
            })?;
            let end = offset.checked_add(size).ok_or_else(|| FrameLayoutError {
                message: "owner frame layout exceeds the 32-bit address space".into(),
                span: Some(local.span),
            })?;
            slots.insert(
                local_index,
                FrameSlot {
                    local: local_id,
                    offset,
                    size,
                    align,
                    ty,
                },
            );
            offset = end;
        }
        let array_types = function
            .locals
            .iter()
            .enumerate()
            .map(|(index, local)| (Slot::Local(index as u32), &local.ty, Some(local.span)))
            .chain(
                function
                    .values
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| (Slot::Value(index as u32), ty, None)),
            );
        let aliases = construction_aliases(function, &value_use_counts(function));
        let mut arrays = BTreeMap::new();
        for (slot, ty, span) in array_types {
            if !is_aggregate(ty) {
                continue;
            }
            if matches!(slot, Slot::Value(value) if aliases.contains_key(&value)) {
                continue;
            }
            let error = |message: &str| FrameLayoutError {
                message: message.into(),
                span: span.or(Some(function.span)),
            };
            let what = if *ty == Type::String {
                "String"
            } else if matches!(ty, Type::List(_)) {
                "List"
            } else if matches!(ty, Type::Box(_)) {
                "Box"
            } else if matches!(ty, Type::Struct(_)) {
                "struct"
            } else if matches!(ty, Type::Enum(_)) {
                "enum"
            } else {
                "array"
            };
            let too_large = |size: Option<u64>| {
                error(&stack_exceeded(
                    what,
                    size.map_or("more than 4 GiB".into(), |s| format!("{s} bytes")),
                    stack_size,
                ))
            };
            let (bytes, align) = aggregate_layout(structs, ty).map_err(|m| {
                if m == LAYOUT_OVERFLOW {
                    too_large(None)
                } else {
                    error(&m)
                }
            })?;
            offset = align_up(offset, align).ok_or_else(|| too_large(None))?;
            let end = offset.checked_add(bytes).ok_or_else(|| too_large(None))?;
            if end > stack_size {
                return Err(too_large(Some(u64::from(end))));
            }
            arrays.insert(
                slot,
                ArrayCell {
                    offset,
                    size: bytes,
                },
            );
            offset = end;
        }
        for (value, local) in aliases {
            if let Some(cell) = arrays.get(&Slot::Local(local)).copied() {
                arrays.insert(Slot::Value(value), cell);
            }
        }
        let mut closures = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::ClosureNew { captures, .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            offset = align_up(offset, 4).ok_or_else(|| FrameLayoutError {
                message: stack_exceeded(
                    "closure environment",
                    "more than 4 GiB".into(),
                    stack_size,
                ),
                span: Some(function.span),
            })?;
            closures.insert(output.0, offset);
            offset = offset
                .checked_add(4 * captures.len() as u32)
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "closure environment",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: Some(function.span),
                })?;
        }
        let mut views = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::StringView { .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            offset =
                align_up(offset, string_descriptor::ALIGN).ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
            views.insert(output.0, offset);
            offset =
                offset
                    .checked_add(string_descriptor::SIZE)
                    .ok_or_else(|| FrameLayoutError {
                        message: stack_exceeded(
                            "String view descriptor",
                            "more than 4 GiB".into(),
                            stack_size,
                        ),
                        span: instruction.span,
                    })?;
        }
        let mut returned_views = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::Call { .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            if !matches!(
                function.values.get(output.0 as usize),
                Some(Type::Enum(_) | Type::Struct(_) | Type::Array { .. })
            ) {
                continue;
            }
            offset =
                align_up(offset, string_descriptor::ALIGN).ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "returned String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
            returned_views.insert(output.0, offset);
            let descriptor_count = function
                .values
                .get(output.0 as usize)
                .map_or(1, |ty| borrowed_string_option_count(types, ty).max(1));
            offset = offset
                .checked_add(
                    string_descriptor::SIZE
                        .checked_mul(descriptor_count)
                        .ok_or_else(|| FrameLayoutError {
                            message: stack_exceeded(
                                "returned String view descriptors",
                                "more than 4 GiB".into(),
                                stack_size,
                            ),
                            span: instruction.span,
                        })?,
                )
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "returned String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
        }
        let size = if slots.is_empty()
            && arrays.is_empty()
            && closures.is_empty()
            && views.is_empty()
            && returned_views.is_empty()
        {
            0
        } else {
            align_up(offset, 16)
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded("owner", "more than 4 GiB".into(), stack_size),
                    span: Some(function.span),
                })?
                .max(16)
        };
        if size > stack_size {
            return Err(FrameLayoutError {
                message: stack_exceeded("activation", format!("{size} bytes"), stack_size),
                span: Some(function.span),
            });
        }
        Ok(Self {
            slots,
            arrays,
            structs: structs.to_vec(),
            closures,
            views,
            returned_views,
            size,
        })
    }
}

fn stack_exceeded(what: &str, size: String, stack_size: u32) -> String {
    format!(
        "{what} frame layout of {size} exceeds the configured stack size of {stack_size} bytes; raise [build].stack_size"
    )
}

fn value_use_counts(function: &Function) -> Vec<u32> {
    let mut uses = vec![0u32; function.values.len()];
    let mut count = |operand: &Operand| {
        if let Source::Value(value) = operand.source {
            if let Some(slot) = uses.get_mut(value.0 as usize) {
                *slot += 1;
            }
        }
    };
    let count_edge = |edge: &memobits_ir::Edge, count: &mut dyn FnMut(&Operand)| {
        edge.arguments.iter().for_each(&mut *count);
    };
    for block in &function.blocks {
        for instruction in &block.instructions {
            match &instruction.kind {
                InstructionKind::ListPush { value, .. } => count(value),
                InstructionKind::ListRemove { index, .. } => count(index),
                InstructionKind::ListInsert { index, value, .. } => {
                    count(index);
                    count(value);
                }
                InstructionKind::AppendString { owner, suffix } => {
                    count(owner);
                    count(suffix);
                }
                InstructionKind::ListClear { .. } | InstructionKind::ListPop { .. } => {}
                InstructionKind::EndListLocal { .. }
                | InstructionKind::DropLocal { .. }
                | InstructionKind::EmptyList
                | InstructionKind::Constant(_)
                | InstructionKind::EndStructLocal { .. }
                | InstructionKind::EndStringLocal { .. } => {}
                InstructionKind::Capture(operand)
                | InstructionKind::Assert { condition: operand }
                | InstructionKind::Copy { source: operand }
                | InstructionKind::ListLen { source: operand }
                | InstructionKind::StringLen { source: operand }
                | InstructionKind::Borrow { owner: operand, .. }
                | InstructionKind::Load { reference: operand }
                | InstructionKind::Unary { operand, .. }
                | InstructionKind::Cast { value: operand, .. }
                | InstructionKind::CharFromU32 { value: operand }
                | InstructionKind::Assign { value: operand, .. }
                | InstructionKind::ReplaceStringField { value: operand, .. } => count(operand),
                InstructionKind::ListGet {
                    source,
                    index: offset,
                }
                | InstructionKind::ListRead {
                    source,
                    index: offset,
                }
                | InstructionKind::CollectionSearch {
                    source,
                    value: offset,
                    ..
                }
                | InstructionKind::ValidateUtf8 {
                    source,
                    length: offset,
                    ..
                }
                | InstructionKind::StringIsCharBoundary { source, offset }
                | InstructionKind::StringByteAt { source, offset }
                | InstructionKind::StringScalarAt { source, offset }
                | InstructionKind::StringNextScalar { source, offset }
                | InstructionKind::StringScalarRead { source, offset, .. } => {
                    count(source);
                    count(offset);
                }
                InstructionKind::StringSearch {
                    source,
                    needle,
                    start,
                    ..
                } => {
                    count(source);
                    count(needle);
                    if let Some(start) = start {
                        count(start);
                    }
                }
                InstructionKind::StringSlice { source, start, end }
                | InstructionKind::StringView {
                    source, start, end, ..
                } => {
                    count(source);
                    count(start);
                    count(end);
                }
                InstructionKind::ArrayNew { init } => {
                    if let ArrayInit::Elements(elements) = init {
                        elements.iter().for_each(&mut count);
                    }
                }
                InstructionKind::ElementAddr { base, index, .. } => {
                    count(base);
                    count(index);
                }
                InstructionKind::FieldAddr { base, .. }
                | InstructionKind::VariantAddr { base, .. }
                | InstructionKind::Extract { base, .. }
                | InstructionKind::EnumTag { base }
                | InstructionKind::VariantExtract { base, .. } => count(base),
                InstructionKind::StructNew { fields, .. } => fields.iter().for_each(&mut count),
                InstructionKind::EnumNew { payload, .. } => payload.iter().for_each(&mut count),
                InstructionKind::InitConcatString { strings, .. }
                | InstructionKind::StringEquals { strings } => strings.iter().for_each(&mut count),
                InstructionKind::InitInterpolatedString { parts, .. } => {
                    for part in parts {
                        if let memobits_ir::InterpolationPart::Value(operand)
                        | memobits_ir::InterpolationPart::FormattedValue(operand, _) = part
                        {
                            count(operand);
                        }
                    }
                }
                InstructionKind::Store { reference, value } => {
                    count(reference);
                    count(value);
                }
                InstructionKind::SwapPlaces { left, right } => {
                    count(left);
                    count(right);
                }
                InstructionKind::Binary { left, right, .. } => {
                    count(left);
                    count(right);
                }
                InstructionKind::Call { callee, arguments } => {
                    count(callee);
                    arguments.iter().for_each(&mut count);
                }
                InstructionKind::ClosureNew { captures, .. } => {
                    captures.iter().for_each(&mut count)
                }
                InstructionKind::ClosureOwned { env, .. } => count(env),
            }
        }
        match &block.terminator.kind {
            TerminatorKind::Goto(edge) => count_edge(edge, &mut count),
            TerminatorKind::Branch {
                condition,
                then_edge,
                else_edge,
            } => {
                count(condition);
                count_edge(then_edge, &mut count);
                count_edge(else_edge, &mut count);
            }
            TerminatorKind::Switch {
                tag,
                targets,
                default,
                ..
            } => {
                count(tag);
                for edge in targets.iter().map(|(_, edge)| edge).chain(default) {
                    count_edge(edge, &mut count);
                }
            }
            TerminatorKind::Return(value) => value.iter().for_each(&mut count),
            TerminatorKind::Unreachable => {}
        }
    }
    uses
}

/// Array values built and immediately assigned to a local share that local's
/// cell, so the array is constructed in place instead of occupying a second
/// cell and being copied. The pattern is an `ArrayNew` or array `Capture`
/// whose output is consumed only by the very next instruction, an `Assign` to
/// a distinct array local. Element operands are scalars, so constructing into
/// the destination cannot read the cell being written.
fn construction_aliases(function: &Function, uses: &[u32]) -> BTreeMap<u32, u32> {
    let mut aliases = BTreeMap::new();
    for block in &function.blocks {
        for (position, producer) in block.instructions.iter().enumerate() {
            let mut after = block.instructions[position + 1..].iter();
            let has_staged_string = matches!(&producer.kind, InstructionKind::StructNew { fields, .. }
                if fields.iter().any(|operand| matches!(operand.source, Source::Local(id)
                    if matches!(function.locals[id.0 as usize].ty,
                        Type::String | Type::List(_) | Type::Box(_) | Type::Struct(_) | Type::Enum(_) | Type::Array { .. }))));
            let consumer = if has_staged_string {
                // Initializer slots end after the constructor has moved from them.
                after.find(|inst| {
                    !matches!(
                        inst.kind,
                        InstructionKind::EndStringLocal { .. }
                            | InstructionKind::EndListLocal { .. }
                            | InstructionKind::EndStructLocal { .. }
                    )
                })
            } else {
                after.next()
            };
            let Some(consumer) = consumer else { continue };
            let Some(output) = producer.output else {
                continue;
            };
            let InstructionKind::Assign {
                target,
                value:
                    Operand {
                        source: Source::Value(assigned),
                        mode,
                        ..
                    },
                initialize,
            } = &consumer.kind
            else {
                continue;
            };
            if has_staged_string && (!initialize || *mode != memobits_ir::UseMode::Consume) {
                continue;
            }
            if !initialize && matches!(producer.kind, InstructionKind::EmptyList) {
                // The previous List descriptor must survive until the replacement.
                continue;
            }
            let source_is_target = matches!(
                &producer.kind,
                InstructionKind::Capture(Operand { source: Source::Local(local), .. }) if local == target
            );
            let array = |ty: Option<&Type>| {
                matches!(
                    ty,
                    Some(
                        Type::String
                            | Type::List(_)
                            | Type::Box(_)
                            | Type::Array { .. }
                            | Type::Struct(_)
                            | Type::Enum(_)
                    )
                )
            };
            if *assigned == output
                && uses[output.0 as usize] == 1
                && matches!(
                    producer.kind,
                    InstructionKind::EmptyList
                        | InstructionKind::ArrayNew { .. }
                        | InstructionKind::StructNew { .. }
                        | InstructionKind::EnumNew { .. }
                        | InstructionKind::Capture(_)
                )
                && array(function.values.get(output.0 as usize))
                && function.values.get(output.0 as usize)
                    == function.locals.get(target.0 as usize).map(|l| &l.ty)
                && !source_is_target
            {
                aliases.insert(output.0, target.0);
            }
        }
    }
    aliases
}

fn storage_layout(ty: Primitive) -> Result<(u32, u32), String> {
    let width = match ty {
        Primitive::Unit => return Err("Unit references are not supported by frame layout".into()),
        Primitive::Bool | Primitive::I8 | Primitive::U8 => 1,
        Primitive::I16 | Primitive::U16 => 2,
        Primitive::I32 | Primitive::U32 | Primitive::Char | Primitive::F32 => 4,
        Primitive::I64 | Primitive::U64 | Primitive::F64 => 8,
    };
    Ok((width, width))
}

const LAYOUT_OVERFLOW: &str = "array layout overflows the 32-bit address space";

/// Byte size of the pointee of an aggregate operand type (array or struct,
/// owner or reference).
fn aggregate_bytes(structs: &[StructLayout], ty: &Type) -> Result<u32, String> {
    match ty {
        Type::String
        | Type::List(_)
        | Type::Box(_)
        | Type::Array { .. }
        | Type::Struct(_)
        | Type::Enum(_) => aggregate_layout(structs, ty).map(|(size, _)| size),
        Type::Reference { inner, .. } => aggregate_bytes(structs, inner),
        _ => Err("expected an array or struct type".into()),
    }
}

/// Aggregate values (arrays and structs) live in frame cells and are passed
/// and returned by address.
/// The length of the byte array a `StringView` source borrows, or `None` when
/// the source is a String (or reference to one).
fn byte_buffer_length(function: &Function, source: &Operand) -> Option<u32> {
    match value_type(function, source).ok()? {
        Type::Reference { inner, .. } => match *inner {
            Type::Array { element, len } if *element == Type::Primitive(Primitive::U8) => Some(len),
            _ => None,
        },
        _ => None,
    }
}

fn is_aggregate(ty: &Type) -> bool {
    matches!(
        ty,
        Type::String
            | Type::List(_)
            | Type::Box(_)
            | Type::Array { .. }
            | Type::Struct(_)
            | Type::Enum(_)
    )
}

fn is_empty_struct(program: &Program, ty: &Type) -> bool {
    let Type::Struct(id) = ty else {
        return false;
    };
    matches!(
        program.types.get(id.0 as usize).map(|definition| &definition.kind),
        Some(memobits_ir::TypeDefKind::Struct { fields }) if fields.is_empty()
    )
}

fn component_list_supported(ty: &Type) -> bool {
    const MAX_COMPONENT_LIST_DEPTH: usize = 16;
    fn primitive(ty: &Type) -> bool {
        matches!(
            ty,
            Type::Primitive(
                Primitive::Bool
                    | Primitive::Char
                    | Primitive::I8
                    | Primitive::I16
                    | Primitive::I32
                    | Primitive::I64
                    | Primitive::U8
                    | Primitive::U16
                    | Primitive::U32
                    | Primitive::U64
                    | Primitive::F32
                    | Primitive::F64
            )
        )
    }
    fn supported_element(ty: &Type) -> bool {
        *ty == Type::String
            || primitive(ty)
            || matches!(ty, Type::List(inner) if supported_element(inner))
    }
    fn depth(ty: &Type) -> usize {
        let mut depth = 0;
        let mut current = ty;
        while let Type::List(element) = current {
            depth += 1;
            current = element;
        }
        depth
    }
    matches!(ty, Type::List(element) if supported_element(element)
        && depth(ty) <= MAX_COMPONENT_LIST_DEPTH
        && (depth(ty) <= 3
            || primitive(component_list_leaf(ty))
            || *component_list_leaf(ty) == Type::String))
}

fn component_list_leaf(ty: &Type) -> &Type {
    let mut current = ty;
    while let Type::List(element) = current {
        current = element;
    }
    current
}

fn component_array_supported(program: &Program, ty: &Type) -> bool {
    match ty {
        Type::Array { element, len } if *len > 0 => match element.as_ref() {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(element),
            Type::Struct(_) => component_record_supported(program, element),
            Type::Enum(_) if borrowed_string_option_depth(program, element).is_some() => true,
            Type::Enum(_) => component_array_enum_supported(program, element),
            Type::Array { .. } => component_array_supported(program, element),
            _ => false,
        },
        _ => false,
    }
}

fn component_array_enum_supported(program: &Program, ty: &Type) -> bool {
    if component_unit_enum_supported(program, ty) {
        return true;
    }
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(TypeDefKind::Enum { variants }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    component_enum_supported(program, ty)
        && variants.iter().all(|variant| {
            variant.payload.first().is_none_or(|payload| {
                matches!(payload, Type::Primitive(primitive) if *primitive != Primitive::Unit)
                    || *payload == Type::String
                    || matches!(payload, Type::List(_) if component_list_supported(payload))
                    || matches!(payload, Type::Struct(_) if component_record_supported(program, payload))
            })
        })
}

fn component_unit_enum_supported(program: &Program, ty: &Type) -> bool {
    let Type::Enum(id) = ty else {
        return false;
    };
    matches!(
        program.types.get(id.0 as usize).map(|definition| &definition.kind),
        Some(TypeDefKind::Enum { variants }) if !variants.is_empty()
            && variants.iter().all(|variant| variant.payload.is_empty())
    )
}

fn component_enum_supported(program: &Program, ty: &Type) -> bool {
    if borrowed_string_option_depth(program, ty).is_some() {
        return true;
    }
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(TypeDefKind::Enum { variants }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    if variants.is_empty() || variants.iter().any(|variant| variant.payload.len() > 1) {
        return false;
    }
    let mut flat_type = None;
    let mut payload_shape: Option<u8> = None;
    let mut list_payload_type: Option<&Type> = None;
    let mut record_payload_type: Option<&Type> = None;
    variants
        .iter()
        .all(|variant| match variant.payload.first() {
            None => true,
            Some(Type::String) => {
                if payload_shape.is_some_and(|previous| previous != 1) {
                    return false;
                }
                payload_shape = Some(1);
                true
            }
            Some(Type::Primitive(primitive)) if *primitive != Primitive::Unit => {
                if payload_shape.is_some_and(|previous| previous != 3) {
                    return false;
                }
                payload_shape = Some(3);
                let ty = match primitive {
                    Primitive::Bool
                    | Primitive::Char
                    | Primitive::I8
                    | Primitive::I16
                    | Primitive::I32
                    | Primitive::U8
                    | Primitive::U16
                    | Primitive::U32 => ValType::I32,
                    Primitive::I64 | Primitive::U64 => ValType::I64,
                    Primitive::F32 => ValType::F32,
                    Primitive::F64 => ValType::F64,
                    Primitive::Unit => unreachable!(),
                };
                if flat_type.is_some_and(|previous| previous != ty) {
                    return false;
                }
                flat_type = Some(ty);
                true
            }
            Some(list_ty @ Type::List(_)) => {
                if !component_list_supported(list_ty)
                    || payload_shape.is_some_and(|previous| previous != 2)
                    || list_payload_type.is_some_and(|previous| previous != list_ty)
                {
                    return false;
                }
                payload_shape = Some(2);
                list_payload_type = Some(list_ty);
                if flat_type.is_some_and(|previous| previous != ValType::I32) {
                    return false;
                }
                flat_type = Some(ValType::I32);
                true
            }
            Some(borrow_ty @ Type::Enum(_))
                if borrowed_string_option_depth(program, borrow_ty).is_some() =>
            {
                if payload_shape.is_some_and(|previous| previous != 5) {
                    return false;
                }
                payload_shape = Some(5);
                true
            }
            Some(record_ty @ Type::Struct(_)) => {
                if payload_shape.is_some_and(|previous| previous != 4)
                    || record_payload_type.is_some_and(|previous| previous != record_ty)
                    || !component_record_supported(program, record_ty)
                {
                    return false;
                }
                payload_shape = Some(4);
                record_payload_type = Some(record_ty);
                true
            }
            Some(_) => false,
        })
}

fn borrowed_string_option_depth(program: &Program, ty: &Type) -> Option<u32> {
    borrowed_string_option_depth_in(&program.types, ty)
}

fn borrowed_string_option_depth_in(types: &[TypeDef], ty: &Type) -> Option<u32> {
    let Type::Enum(id) = ty else { return None };
    let definition = types.get(id.0 as usize)?;
    if !definition.path.name.ends_with('?')
        || definition.error_ancestry.is_some()
        || !matches!(
            definition.entry_outcome,
            None | Some(memobits_ir::EntryOutcome::Option)
        )
    {
        return None;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return None;
    };
    let [some, none] = variants.as_slice() else {
        return None;
    };
    if some.name != "Some" || none.name != "None" || !none.payload.is_empty() {
        return None;
    }
    let [payload] = some.payload.as_slice() else {
        return None;
    };
    match payload {
        Type::Reference {
            access: memobits_ir::Access::Borrow,
            inner,
        } if **inner == Type::String => Some(1),
        Type::Enum(_) => borrowed_string_option_depth_in(types, payload).map(|depth| depth + 1),
        _ => None,
    }
}

fn borrowed_string_option_count(types: &[TypeDef], ty: &Type) -> u32 {
    fn count(types: &[TypeDef], ty: &Type, active: &mut HashSet<u32>) -> u32 {
        if borrowed_string_option_depth_in(types, ty).is_some() {
            return 1;
        }
        match ty {
            Type::Array { element, len } => count(types, element, active).saturating_mul(*len),
            Type::Struct(id) => {
                if !active.insert(id.0) {
                    return 0;
                }
                let total = types
                    .get(id.0 as usize)
                    .and_then(|definition| match &definition.kind {
                        TypeDefKind::Struct { fields } => Some(fields),
                        _ => None,
                    })
                    .map_or(0, |fields| {
                        fields.iter().fold(0u32, |total, field| {
                            total.saturating_add(count(types, &field.ty, active))
                        })
                    });
                active.remove(&id.0);
                total
            }
            _ => 0,
        }
    }

    count(types, ty, &mut HashSet::new())
}

fn component_record_supported(program: &Program, ty: &Type) -> bool {
    let Type::Struct(id) = ty else { return false };
    let Some(TypeDefKind::Struct { fields }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    !fields.is_empty()
        && fields.iter().all(|field| match &field.ty {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(&field.ty),
            Type::Struct(_) => component_record_supported(program, &field.ty),
            _ => false,
        })
}

fn package_record_supported(program: &Program, ty: &Type) -> bool {
    package_record_supported_inner(program, ty, &mut HashSet::new(), &mut HashSet::new())
}

fn package_record_supported_inner(
    program: &Program,
    ty: &Type,
    active_records: &mut HashSet<memobits_ir::TypeId>,
    active_enums: &mut HashSet<memobits_ir::TypeId>,
) -> bool {
    let Type::Struct(id) = ty else { return false };
    if !active_records.insert(*id) {
        return false;
    }
    let Some(definition) = program.types.get(id.0 as usize) else {
        active_records.remove(id);
        return false;
    };
    if definition
        .path
        .module
        .iter()
        .any(|part| part.starts_with('\0'))
    {
        active_records.remove(id);
        return false;
    }
    let TypeDefKind::Struct { fields } = &definition.kind else {
        active_records.remove(id);
        return false;
    };
    let supported = !fields.is_empty()
        && fields.iter().all(|field| match &field.ty {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(&field.ty),
            Type::Array { .. } => {
                package_array_supported_inner(program, &field.ty, active_records, active_enums)
            }
            Type::Struct(_) => {
                package_record_supported_inner(program, &field.ty, active_records, active_enums)
            }
            Type::Enum(_) if borrowed_string_option_depth(program, &field.ty).is_some() => true,
            Type::Enum(_) => {
                package_enum_supported_inner(program, &field.ty, active_records, active_enums)
            }
            _ => false,
        });
    active_records.remove(id);
    supported
}

fn package_enum_supported(program: &Program, ty: &Type) -> bool {
    package_enum_supported_inner(program, ty, &mut HashSet::new(), &mut HashSet::new())
}

fn package_enum_supported_inner(
    program: &Program,
    ty: &Type,
    active_records: &mut HashSet<memobits_ir::TypeId>,
    active_enums: &mut HashSet<memobits_ir::TypeId>,
) -> bool {
    let Type::Enum(id) = ty else { return false };
    if !active_enums.insert(*id) {
        return false;
    }
    let Some(definition) = program.types.get(id.0 as usize) else {
        active_enums.remove(id);
        return false;
    };
    let mut name_chars = definition.path.name.chars();
    if !matches!(name_chars.next(), Some(ch) if ch.is_ascii_alphabetic() || ch == '_')
        || !name_chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    {
        active_enums.remove(id);
        return false;
    }
    if definition
        .path
        .module
        .iter()
        .any(|part| part.starts_with('\0'))
    {
        active_enums.remove(id);
        return false;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        active_enums.remove(id);
        return false;
    };
    let supported = !variants.is_empty()
        && variants.iter().all(|variant| {
            variant.payload.iter().all(|field| match field {
                Type::Primitive(primitive) => *primitive != Primitive::Unit,
                Type::String => true,
                Type::List(_) => component_list_supported(field),
                Type::Array { .. } => {
                    package_array_supported_inner(program, field, active_records, active_enums)
                }
                Type::Struct(_) => {
                    package_record_supported_inner(program, field, active_records, active_enums)
                }
                Type::Enum(_) => {
                    package_enum_supported_inner(program, field, active_records, active_enums)
                }
                _ => false,
            })
        });
    active_enums.remove(id);
    supported
}

fn package_array_supported(program: &Program, ty: &Type) -> bool {
    package_array_supported_inner(program, ty, &mut HashSet::new(), &mut HashSet::new())
}

fn package_array_supported_inner(
    program: &Program,
    ty: &Type,
    active_records: &mut HashSet<memobits_ir::TypeId>,
    active_enums: &mut HashSet<memobits_ir::TypeId>,
) -> bool {
    match ty {
        Type::Array { element, len } if *len > 0 => match element.as_ref() {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(element),
            Type::Struct(_) => {
                package_record_supported_inner(program, element, active_records, active_enums)
            }
            Type::Enum(_) if borrowed_string_option_depth(program, element).is_some() => true,
            Type::Enum(_) => {
                package_enum_supported_inner(program, element, active_records, active_enums)
            }
            Type::Array { .. } => {
                package_array_supported_inner(program, element, active_records, active_enums)
            }
            _ => false,
        },
        _ => false,
    }
}

fn package_reference_supported(program: &Program, ty: &Type) -> bool {
    match ty {
        Type::Primitive(primitive) => *primitive != Primitive::Unit,
        Type::String => true,
        Type::List(_) => component_list_supported(ty),
        Type::Struct(_) => package_record_supported(program, ty),
        Type::Enum(_) => package_enum_supported(program, ty),
        Type::Array { .. } => package_array_supported(program, ty),
        _ => false,
    }
}

fn scalar_option_offsets(
    layout: &FrameLayout,
    function: &Function,
    value: ValueId,
) -> Result<(u32, u32), String> {
    let cell = array_cell_of(layout, Slot::Value(value.0))?;
    let Type::Enum(type_id) = function.values[value.0 as usize] else {
        return Err("expected an Option output".into());
    };
    let payload = layout
        .structs
        .get(type_id.0 as usize)
        .and_then(|ty| ty.enum_layout.as_ref())
        .and_then(|ty| ty.variants.first())
        .and_then(|some| some.offsets.first())
        .ok_or("missing Option payload layout")?;
    Ok((
        cell.offset,
        cell.offset
            .checked_add(*payload)
            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
    ))
}

fn borrowed_string_option_paths(
    types: &[TypeDef],
    layout: &FrameLayout,
    ty: &Type,
) -> Result<Vec<StringOptionPath>, String> {
    fn visit(
        types: &[TypeDef],
        layout: &FrameLayout,
        ty: &Type,
        base: u32,
        active: &mut HashSet<u32>,
    ) -> Result<Vec<StringOptionPath>, String> {
        if let Type::Array { element, len } = ty {
            let (stride, _) = layout::aggregate_layout(&layout.structs, element)?;
            let mut paths = Vec::new();
            for index in 0..*len {
                let offset = index.checked_mul(stride).ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                paths.extend(visit(
                    types,
                    layout,
                    element,
                    base.checked_add(offset).ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    active,
                )?);
            }
            return Ok(paths);
        }
        if let Type::Enum(type_id) = ty {
            if borrowed_string_option_depth_in(types, ty).is_none() {
                if !active.insert(type_id.0) {
                    return Err("borrowed result enum is recursive".into());
                }
                let definition = types
                    .get(type_id.0 as usize)
                    .ok_or("borrowed result enum type is out of range")?;
                let TypeDefKind::Enum { variants } = &definition.kind else {
                    return Err("borrowed result enum is not an enum".into());
                };
                let enum_layout = layout
                    .structs
                    .get(type_id.0 as usize)
                    .and_then(|ty| ty.enum_layout.as_ref())
                    .ok_or("borrowed result enum has no layout")?;
                let mut paths = Vec::new();
                for (variant_index, variant) in variants.iter().enumerate() {
                    let variant_layout = enum_layout
                        .variants
                        .get(variant_index)
                        .ok_or("borrowed result enum variant has no layout")?;
                    for (field_index, field_ty) in variant.payload.iter().enumerate() {
                        let mut field_paths = visit(
                            types,
                            layout,
                            field_ty,
                            base.checked_add(
                                *variant_layout
                                    .offsets
                                    .get(field_index)
                                    .ok_or("borrowed result enum field has no offset")?,
                            )
                            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                            &mut active.clone(),
                        )?;
                        for path in &mut field_paths {
                            path.insert(0, (base, enum_layout.tag_size, variant_index as u32, 0));
                        }
                        paths.extend(field_paths);
                    }
                }
                active.remove(&type_id.0);
                return Ok(paths);
            }
        }
        if let Type::Struct(type_id) = ty {
            if !active.insert(type_id.0) {
                return Err("borrowed result aggregate is recursive".into());
            }
            let definition = types
                .get(type_id.0 as usize)
                .ok_or("borrowed result struct type is out of range")?;
            let TypeDefKind::Struct { fields } = &definition.kind else {
                return Err("borrowed result struct is not a record".into());
            };
            let record_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("borrowed result struct has no layout")?;
            let mut paths = Vec::new();
            for (index, field) in fields.iter().enumerate() {
                let mut candidate_active = active.clone();
                paths.extend(visit(
                    types,
                    layout,
                    &field.ty,
                    base.checked_add(
                        *record_layout
                            .offsets
                            .get(index)
                            .ok_or("borrowed result struct field has no offset")?,
                    )
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    &mut candidate_active,
                )?);
            }
            active.remove(&type_id.0);
            return Ok(paths);
        }
        let Some(depth) = borrowed_string_option_depth_in(types, ty) else {
            return Ok(Vec::new());
        };
        let Type::Enum(type_id) = ty else {
            unreachable!()
        };
        if !active.insert(type_id.0) {
            return Err("borrowed result Option chain is recursive".into());
        }
        let definition = types
            .get(type_id.0 as usize)
            .ok_or("borrowed result Option type is out of range")?;
        let TypeDefKind::Enum { variants } = &definition.kind else {
            return Err("borrowed result Option is not an enum".into());
        };
        let [some, _none] = variants.as_slice() else {
            return Err("borrowed result Option must have Some and None variants".into());
        };
        let [payload] = some.payload.as_slice() else {
            return Err("borrowed result Some must have one payload".into());
        };
        let enum_layout = layout
            .structs
            .get(type_id.0 as usize)
            .and_then(|ty| ty.enum_layout.as_ref())
            .ok_or("borrowed result Option has no enum layout")?;
        let payload_offset = *enum_layout.variants[0]
            .offsets
            .first()
            .ok_or("borrowed result Option has no payload layout")?;
        let mut paths = if depth == 1 {
            vec![Vec::new()]
        } else {
            visit(
                types,
                layout,
                payload,
                base.checked_add(payload_offset)
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                active,
            )?
        };
        active.remove(&type_id.0);
        for path in &mut paths {
            path.insert(0, (base, enum_layout.tag_size, 0, payload_offset));
        }
        Ok(paths)
    }

    let paths = visit(types, layout, ty, 0, &mut HashSet::new())?;
    if paths.is_empty() {
        return Err("borrowed result aggregate has no borrowed Option".into());
    }
    Ok(paths)
}

fn emit_string_boundary_test(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    output: u32,
    layout: &FrameLayout,
    frame: FrameState,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, Some(frame))?;
    string_descriptor::load_length(body);
    body.instruction(&WasmInstruction::LocalSet(output));
    emit_operand(body, function, param_count, offset, layout, Some(frame))?;
    body.instruction(&WasmInstruction::LocalGet(output));
    body.instruction(&WasmInstruction::I32LeU);
    body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
    emit_operand(body, function, param_count, offset, layout, Some(frame))?;
    body.instruction(&WasmInstruction::LocalGet(output));
    body.instruction(&WasmInstruction::I32Eq);
    body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
    body.instruction(&WasmInstruction::I32Const(1));
    body.instruction(&WasmInstruction::Else);
    emit_string_byte(
        body,
        function,
        param_count,
        source,
        offset,
        layout,
        Some(frame),
    )?;
    body.instruction(&WasmInstruction::I32Const(0xc0));
    body.instruction(&WasmInstruction::I32And);
    body.instruction(&WasmInstruction::I32Const(0x80));
    body.instruction(&WasmInstruction::I32Ne);
    body.instruction(&WasmInstruction::End);
    body.instruction(&WasmInstruction::Else);
    body.instruction(&WasmInstruction::I32Const(0));
    body.instruction(&WasmInstruction::End);
    Ok(())
}

fn emit_string_range_test(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    start: &Operand,
    end: &Operand,
    output: u32,
    layout: &FrameLayout,
    frame: FrameState,
) -> Result<(), String> {
    emit_operand(body, function, param_count, start, layout, Some(frame))?;
    emit_operand(body, function, param_count, end, layout, Some(frame))?;
    body.instruction(&WasmInstruction::I32LeU);
    emit_operand(body, function, param_count, end, layout, Some(frame))?;
    emit_operand(body, function, param_count, source, layout, Some(frame))?;
    string_descriptor::load_length(body);
    body.instruction(&WasmInstruction::I32LeU);
    body.instruction(&WasmInstruction::I32And);
    emit_string_boundary_test(
        body,
        function,
        param_count,
        source,
        start,
        output,
        layout,
        frame,
    )?;
    body.instruction(&WasmInstruction::I32And);
    emit_string_boundary_test(
        body,
        function,
        param_count,
        source,
        end,
        output,
        layout,
        frame,
    )?;
    body.instruction(&WasmInstruction::I32And);
    Ok(())
}

fn align_up(value: u32, align: u32) -> Option<u32> {
    debug_assert!(align.is_power_of_two());
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
}

fn wasm_type(ty: &Type) -> ValType {
    match ty {
        Type::Primitive(
            Primitive::Unit
            | Primitive::Bool
            | Primitive::I8
            | Primitive::I16
            | Primitive::I32
            | Primitive::Char
            | Primitive::U8
            | Primitive::U16
            | Primitive::U32,
        ) => ValType::I32,
        Type::Primitive(Primitive::I64 | Primitive::U64) => ValType::I64,
        Type::Primitive(Primitive::F32) => ValType::F32,
        Type::Primitive(Primitive::F64) => ValType::F64,
        Type::Function(_) => unreachable!("unsupported function type checked before encoding"),
        Type::Reference { .. } => ValType::I32,
        // Array slots keep an unused Wasm local; their authoritative storage is
        // a frame cell and operands push the cell address.
        Type::String
        | Type::List(_)
        | Type::Box(_)
        | Type::Array { .. }
        | Type::Struct(_)
        | Type::Enum(_) => ValType::I32,
    }
}

// Experimental private stack. Memory starts with reserved low addresses,
// then the stack of `stack_size` bytes, then the optional entry return cell
// (see `static_data_start`). Frames grow upward, aligned to 16 bytes. Traps do not
// unwind active caller frames. Global 0 is the stack pointer; global 1 is set
// to 1 before the trap raised by stack exhaustion so a host can tell it from
// other traps.
const FRAME_START: u32 = RESERVED_BYTES;
const OVERFLOW_FLAG_GLOBAL: u32 = 1;
/// Trap record global when frames exist (global 2); otherwise it is global 0.
const TRAP_GLOBAL: u32 = 2;
/// Name of the exported stack-exhaustion flag global.
pub const STACK_OVERFLOW_EXPORT: &str = "__mb_stack_overflow";

/// Name of the exported trap record global.
pub const TRAP_EXPORT: &str = "__mb_trap";
/// Name of the Wasm custom section a driver may add with the location table.
pub const TRAP_SECTION: &str = "memobits.traps";

/// Why a checked operation trapped. The code is the low byte of the
/// `__mb_trap` global; the remaining 24 bits hold the location id (0: unknown).
///
/// `Division` and `Remainder` are recorded before a native Wasm division, which
/// traps by itself; the host refines them by the native trap kind (divide by
/// zero, or signed overflow for division). They are meaningless after an
/// `unreachable` trap and must then be ignored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TrapReason {
    Add = 1,
    Subtract = 2,
    Multiply = 3,
    Negate = 4,
    Division = 5,
    Remainder = 6,
    DivisionOverflow = 7,
    IndexOutOfBounds = 8,
    ArgumentRange = 9,
    HeapAllocation = 10,
    ShiftCount = 11,
    AssertionFailed = 12,
    /// A function value that is not a slot of the function table.
    InvalidFunction = 13,
}

impl TrapReason {
    pub const fn code(self) -> u8 {
        self as u8
    }
}

/// Where a check records its trap: the global to store to and a location id.
#[derive(Clone, Copy)]
struct Site {
    global: u32,
    location: u32,
}

impl Site {
    fn record(self, body: &mut WasmFunction, reason: TrapReason) {
        let packed = (self.location << 8) | u32::from(reason.code());
        body.instruction(&WasmInstruction::I32Const(packed as i32));
        body.instruction(&WasmInstruction::GlobalSet(self.global));
    }
}

/// Collects trap sites across functions while code is generated.
struct Traps {
    global: u32,
    spans: Vec<Span>,
}

impl Traps {
    /// Largest location id that fits beside the reason in an `i32`.
    const MAX_LOCATION: usize = (1 << 23) - 1;

    fn site(&mut self, span: Option<Span>) -> Site {
        let location = match span {
            Some(span) if self.spans.len() < Self::MAX_LOCATION => {
                self.spans.push(span);
                self.spans.len() as u32
            }
            _ => 0,
        };
        Site {
            global: self.global,
            location,
        }
    }
}

#[derive(Clone, Copy)]
struct FrameState {
    base: u32,
    size: u32,
    /// First address past the stack.
    limit: u32,
}

impl FrameState {
    fn enter(self, body: &mut WasmFunction) {
        body.instruction(&WasmInstruction::GlobalGet(0));
        body.instruction(&WasmInstruction::LocalSet(self.base));
        // Check available space before addition, so neither wrapping nor a
        // failed allocation can mutate the shared stack pointer.
        body.instruction(&WasmInstruction::I32Const(self.size as i32));
        body.instruction(&WasmInstruction::I32Const(self.limit as i32));
        body.instruction(&WasmInstruction::LocalGet(self.base));
        body.instruction(&WasmInstruction::I32Sub);
        body.instruction(&WasmInstruction::I32GtU);
        body.instruction(&WasmInstruction::If(BlockType::Empty));
        body.instruction(&WasmInstruction::I32Const(1));
        body.instruction(&WasmInstruction::GlobalSet(OVERFLOW_FLAG_GLOBAL));
        body.instruction(&WasmInstruction::Unreachable);
        body.instruction(&WasmInstruction::End);
        body.instruction(&WasmInstruction::LocalGet(self.base));
        body.instruction(&WasmInstruction::I32Const(self.size as i32));
        body.instruction(&WasmInstruction::I32Add);
        body.instruction(&WasmInstruction::GlobalSet(0));
    }

    fn restore(self, body: &mut WasmFunction) {
        body.instruction(&WasmInstruction::LocalGet(self.base));
        body.instruction(&WasmInstruction::GlobalSet(0));
    }
}

struct EntryAdapter {
    address: u32,
    size: u32,
    metadata: Vec<u8>,
    static_layout: StaticLayout,
}

fn component_outcome_has_string_error(program: &Program, ty: &Type) -> bool {
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(definition) = program.types.get(id.0 as usize) else {
        return false;
    };
    if definition.entry_outcome != Some(memobits_ir::EntryOutcome::Result) {
        return false;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return false;
    };
    let Some(error_ty) = variants.get(1).and_then(|variant| variant.payload.first()) else {
        return false;
    };
    let Type::Struct(error_id) = error_ty else {
        return false;
    };
    matches!(
        program.types.get(error_id.0 as usize).map(|definition| &definition.kind),
        Some(TypeDefKind::Struct { fields })
            if fields
                .iter()
                .any(|field| type_has_string_storage(&program.types, &field.ty))
    )
}

fn outcome_field_scalar(types: &[TypeDef], ty: &Type) -> Option<entry_abi::Scalar> {
    use entry_abi::Scalar;
    if let Type::List(element) = ty {
        return outcome_field_scalar(types, element)?.as_list();
    }
    if let Type::Enum(id) = ty {
        let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
            return None;
        };
        if variants.is_empty() {
            return None;
        }
        let has_payload = variants.iter().any(|variant| !variant.payload.is_empty());
        if has_payload && outcome_enum_cases(types, ty).is_none() {
            return None;
        }
        return Some(match (has_payload, variants.len()) {
            (false, 0..=256) => Scalar::Enum8,
            (false, 257..=65_536) => Scalar::Enum16,
            (false, _) => Scalar::Enum32,
            (true, 0..=256) => Scalar::Variant8,
            (true, 257..=65_536) => Scalar::Variant16,
            (true, _) => Scalar::Variant32,
        });
    }
    let Type::Primitive(primitive) = ty else {
        return (*ty == Type::String).then_some(Scalar::String);
    };
    Some(match primitive {
        Primitive::Bool => Scalar::Bool,
        Primitive::Char => Scalar::Char,
        Primitive::I8 => Scalar::I8,
        Primitive::I16 => Scalar::I16,
        Primitive::I32 => Scalar::I32,
        Primitive::I64 => Scalar::I64,
        Primitive::U8 => Scalar::U8,
        Primitive::U16 => Scalar::U16,
        Primitive::U32 => Scalar::U32,
        Primitive::U64 => Scalar::U64,
        Primitive::F32 => Scalar::F32,
        Primitive::F64 => Scalar::F64,
        Primitive::Unit => return None,
    })
}

fn outcome_enum_cases(types: &[TypeDef], ty: &Type) -> Option<String> {
    let Type::Enum(id) = ty else { return None };
    let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
        return None;
    };
    if variants.is_empty() {
        return None;
    }
    let mut shared_payload = None;
    let mut has_payload = false;
    let mut cases = Vec::with_capacity(variants.len());
    for variant in variants {
        let descriptor = match variant.payload.as_slice() {
            [] => variant.name.clone(),
            [Type::Primitive(primitive)] if *primitive != Primitive::Unit => {
                let scalar = primitive_outcome_scalar(*primitive)?;
                if shared_payload.is_some_and(|known| known != scalar) {
                    return None;
                }
                shared_payload = Some(scalar);
                has_payload = true;
                format!("{}:{}", variant.name, scalar as u8)
            }
            _ => return None,
        };
        cases.push(descriptor);
    }
    has_payload.then(|| cases.join("|")).or_else(|| {
        Some(
            cases
                .iter()
                .map(|case| case.split(':').next().unwrap())
                .collect::<Vec<_>>()
                .join("|"),
        )
    })
}

fn primitive_outcome_scalar(primitive: Primitive) -> Option<entry_abi::Scalar> {
    use entry_abi::Scalar;
    Some(match primitive {
        Primitive::Bool => Scalar::Bool,
        Primitive::Char => Scalar::Char,
        Primitive::I8 => Scalar::I8,
        Primitive::I16 => Scalar::I16,
        Primitive::I32 => Scalar::I32,
        Primitive::I64 => Scalar::I64,
        Primitive::U8 => Scalar::U8,
        Primitive::U16 => Scalar::U16,
        Primitive::U32 => Scalar::U32,
        Primitive::U64 => Scalar::U64,
        Primitive::F32 => Scalar::F32,
        Primitive::F64 => Scalar::F64,
        Primitive::Unit => return None,
    })
}

fn canonical_outcome_field_layout(types: &[TypeDef], ty: &Type) -> Result<(u32, u32), String> {
    match ty {
        Type::String => Ok((8, 4)),
        Type::List(element) if outcome_field_scalar(types, element).is_some() => Ok((8, 4)),
        Type::Enum(_) if outcome_field_scalar(types, ty).is_some() => {
            let scalar = outcome_field_scalar(types, ty).unwrap();
            if scalar.is_payload_enum() {
                let cases =
                    outcome_enum_cases(types, ty).ok_or("invalid payload enum Error field")?;
                let variant = scalar
                    .variant_layout(&cases)
                    .ok_or("invalid payload enum Error layout")?;
                Ok((variant.canonical_size, variant.canonical_align))
            } else {
                Ok((scalar.width(), scalar.align()))
            }
        }
        Type::Primitive(primitive) if *primitive != Primitive::Unit => storage_layout(*primitive),
        Type::Struct(id) => {
            let TypeDefKind::Struct { fields } = &types
                .get(id.0 as usize)
                .ok_or("Error field type ID is out of range")?
                .kind
            else {
                return Err("nested Error record is not a struct".into());
            };
            let mut size = 0u32;
            let mut align = 1u32;
            for field in fields {
                let (field_size, field_align) = canonical_outcome_field_layout(types, &field.ty)?;
                size = align_up(size, field_align)
                    .and_then(|offset| offset.checked_add(field_size))
                    .ok_or("canonical Error record layout overflow")?;
                align = align.max(field_align);
            }
            Ok((
                align_up(size, align).ok_or("canonical Error record layout overflow")?,
                align,
            ))
        }
        Type::Array { element, len } if *len != 0 => {
            let (element_size, element_align) = canonical_outcome_field_layout(types, element)?;
            Ok((
                element_size
                    .checked_mul(*len)
                    .ok_or("canonical Error array layout overflow")?,
                element_align,
            ))
        }
        _ => Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        ),
    }
}

fn append_canonical_outcome_leaves(
    types: &[TypeDef],
    ty: &Type,
    base: u32,
    path: &str,
    output: &mut Vec<(String, entry_abi::Scalar, u32, Option<String>)>,
) -> Result<(u32, u32), String> {
    if let Some(scalar) = outcome_field_scalar(types, ty) {
        let cases = outcome_enum_cases(types, ty);
        output.push((path.to_owned(), scalar, base, cases.clone()));
        if scalar.is_payload_enum() {
            let layout = scalar
                .variant_layout(cases.as_deref().ok_or("missing payload enum Error cases")?)
                .ok_or("invalid payload enum Error layout")?;
            return Ok((layout.canonical_size, layout.canonical_align));
        }
        return Ok((scalar.canonical_width(), scalar.align()));
    }
    if let Type::Array { element, len } = ty {
        if *len == 0 {
            return Err("Error record arrays must have a non-zero length".into());
        }
        let (element_size, element_align) = canonical_outcome_field_layout(types, element)?;
        let total_size = element_size
            .checked_mul(*len)
            .ok_or("canonical Error array layout overflow")?;
        for index in 0..*len {
            let path = format!("{path}.{index}");
            append_canonical_outcome_leaves(
                types,
                element,
                base.checked_add(
                    index
                        .checked_mul(element_size)
                        .ok_or("canonical Error array offset overflow")?,
                )
                .ok_or("canonical Error array offset overflow")?,
                &path,
                output,
            )?;
        }
        return Ok((total_size, element_align));
    }
    let Type::Struct(id) = ty else {
        return Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        );
    };
    let TypeDefKind::Struct { fields } = &types
        .get(id.0 as usize)
        .ok_or("Error field type ID is out of range")?
        .kind
    else {
        return Err("nested Error record is not a struct".into());
    };
    let mut offset = 0u32;
    let mut align = 1u32;
    for field in fields {
        let (field_size, field_align) = canonical_outcome_field_layout(types, &field.ty)?;
        offset = align_up(offset, field_align).ok_or("canonical Error record layout overflow")?;
        let field_path = format!("{path}.{}", field.name);
        append_canonical_outcome_leaves(
            types,
            &field.ty,
            base.checked_add(offset)
                .ok_or("canonical Error field offset overflow")?,
            &field_path,
            output,
        )?;
        offset = offset
            .checked_add(field_size)
            .ok_or("canonical Error record layout overflow")?;
        align = align.max(field_align);
    }
    Ok((
        align_up(offset, align).ok_or("canonical Error record layout overflow")?,
        align,
    ))
}

fn append_source_outcome_leaves(
    types: &[TypeDef],
    layouts: &[StructLayout],
    ty: &Type,
    base: u32,
    path: &str,
    output: &mut Vec<(String, entry_abi::Scalar, u32, Option<String>)>,
) -> Result<(), String> {
    if let Some(scalar) = outcome_field_scalar(types, ty) {
        output.push((path.to_owned(), scalar, base, outcome_enum_cases(types, ty)));
        return Ok(());
    }
    if let Type::Array { element, len } = ty {
        if *len == 0 {
            return Err("Error record arrays must have a non-zero length".into());
        }
        let (element_size, _) = layout::aggregate_layout(layouts, element)?;
        for index in 0..*len {
            let path = format!("{path}.{index}");
            append_source_outcome_leaves(
                types,
                layouts,
                element,
                base.checked_add(
                    index
                        .checked_mul(element_size)
                        .ok_or("source Error array offset overflow")?,
                )
                .ok_or("source Error array offset overflow")?,
                &path,
                output,
            )?;
        }
        return Ok(());
    }
    let Type::Struct(id) = ty else {
        return Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        );
    };
    let TypeDefKind::Struct { fields } = &types
        .get(id.0 as usize)
        .ok_or("Error field type ID is out of range")?
        .kind
    else {
        return Err("nested Error record is not a struct".into());
    };
    let layout = layouts
        .get(id.0 as usize)
        .ok_or("nested Error record layout is missing")?;
    if fields.len() != layout.offsets.len() {
        return Err("nested Error record layout does not match its fields".into());
    }
    for (field, offset) in fields.iter().zip(&layout.offsets) {
        let field_path = format!("{path}.{}", field.name);
        append_source_outcome_leaves(
            types,
            layouts,
            &field.ty,
            base.checked_add(*offset)
                .ok_or("source Error field offset overflow")?,
            &field_path,
            output,
        )?;
    }
    Ok(())
}

struct LibraryAdapter {
    alias: String,
    function: FunctionId,
    adapter: EntryAdapter,
}

fn outcome_entry(
    program: &Program,
    function: &Function,
    layouts: &[StructLayout],
    mut static_layout: StaticLayout,
    application: bool,
) -> Result<Option<EntryAdapter>, String> {
    if function.signature.borrowed_result_source.is_some() {
        // The Component String adapter copies this view into caller-owned WIT
        // storage before returning, so the internal borrowed view is never
        // exposed across the ABI boundary.
        return Ok(None);
    }
    let Type::Enum(id) = function.signature.result.as_ref() else {
        return Ok(None);
    };
    let definition = &program.types[id.0 as usize];
    let Some(outcome) = definition.entry_outcome else {
        return Ok(None);
    };

    if application && !function.signature.parameters.is_empty() {
        return Err(
            "`T?`, `(i32?)?`, `T ! E` and `T ?! E` application entries must take no parameters"
                .into(),
        );
    }
    if function.signature.parameters.iter().any(|param| {
        param.access != memobits_ir::Access::Owned
            || !matches!(param.ty, Type::Primitive(primitive) if primitive != Primitive::Unit)
    }) {
        return Err("library outcome exports may take only owned scalar parameters".into());
    }
    let boundary = if application {
        "application entry"
    } else {
        "library export"
    };

    let TypeDefKind::Enum { variants } = &definition.kind else {
        unreachable!("validated outcome definition");
    };
    let scalar = |kind: &Primitive| match kind {
        Primitive::Bool => Some(entry_abi::Scalar::Bool),
        Primitive::I8 => Some(entry_abi::Scalar::I8),
        Primitive::I16 => Some(entry_abi::Scalar::I16),
        Primitive::I32 => Some(entry_abi::Scalar::I32),
        Primitive::I64 => Some(entry_abi::Scalar::I64),
        Primitive::U8 => Some(entry_abi::Scalar::U8),
        Primitive::U16 => Some(entry_abi::Scalar::U16),
        Primitive::U32 => Some(entry_abi::Scalar::U32),
        Primitive::U64 => Some(entry_abi::Scalar::U64),
        Primitive::F32 => Some(entry_abi::Scalar::F32),
        Primitive::F64 => Some(entry_abi::Scalar::F64),
        Primitive::Char => Some(entry_abi::Scalar::Char),
        Primitive::Unit => Some(entry_abi::Scalar::Unit),
    };
    if outcome == memobits_ir::EntryOutcome::Option {
        let layout = &layouts[id.0 as usize];
        let payload_offset =
            layout.enum_layout.as_ref().expect("laid out enum").variants[0].offsets[0];
        let size = layout.size;
        let (success, family, inner_offset) = match variants[0].payload.as_slice() {
            [Type::Primitive(kind)] => (
                scalar(kind).ok_or_else(|| format!("{boundary} option requires a primitive payload (bool, char, integer, or float)"))?,
                entry_abi::Family::Option,
                0,
            ),
            [Type::Enum(_)] if !application => {
                return Err("nested options are not supported in library exports".into());
            }
            [Type::Enum(inner)] => {
                let mut current = *inner;
                let mut depth = 2u32;
                let mut leaf_offset = payload_offset;
                let inner_scalar = loop {
                    let definition = &program.types[current.0 as usize];
                    let TypeDefKind::Enum {
                        variants: option_variants,
                    } = &definition.kind
                    else {
                        return Err("nested application entry options require scalar payloads".into());
                    };
                    let [some, none] = option_variants.as_slice() else {
                        return Err("nested application entry options require standard Some/None variants".into());
                    };
                    if definition.entry_outcome != Some(memobits_ir::EntryOutcome::Option)
                        || definition.error_ancestry.is_some()
                        || some.name != "Some"
                        || none.name != "None"
                        || !none.payload.is_empty()
                    {
                        return Err("nested application entry options require standard scalar options".into());
                    }
                    leaf_offset += layouts[current.0 as usize]
                        .enum_layout
                        .as_ref()
                        .expect("laid out nested option")
                        .variants[0]
                        .offsets[0];
                    match some.payload.as_slice() {
                        [Type::Primitive(kind)] if *kind != Primitive::Unit => {
                            break scalar(kind).expect("non-Unit primitive has a scalar ABI");
                        }
                        [Type::Enum(next)] if depth < entry_abi::MAX_NESTED_OPTION_DEPTH => {
                            current = *next;
                            depth += 1;
                        }
                        [Type::Enum(_)] => {
                            return Err(format!(
                                "nested application options support at most {} levels",
                                entry_abi::MAX_NESTED_OPTION_DEPTH
                            ));
                        }
                        _ => {
                            return Err("nested application entry options require scalar payloads".into());
                        }
                    }
                };
                if !application {
                    return Err("nested options are not supported in library exports".into());
                }
                (
                    inner_scalar,
                    entry_abi::Family::NestedOption,
                    leaf_offset - payload_offset,
                )
            }
            _ => {
                let extra = if application { " or exactly `(T?)?` for a scalar `T`" } else { "" };
                return Err(format!("{boundary} option requires a primitive payload{extra}"));
            }
        };
        let metadata = entry_abi::Metadata {
            family,
            success,
            payload_offset: payload_offset
                .try_into()
                .map_err(|_| "invalid entry payload offset")?,
            inner_offset: inner_offset
                .try_into()
                .map_err(|_| "invalid nested entry option payload offset")?,
            size,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .ok_or_else(|| format!("{boundary} option does not fit the metadata format"))?;
        let address = static_layout
            .reserve_aligned(size, entry_abi::RESULT_ALIGNMENT)
            .map_err(|error| match error {
                LayoutError::AddressOverflow => {
                    format!("{boundary} result exceeds the 32-bit memory")
                }
                LayoutError::PageLimit => {
                    format!("{boundary} result exceeds the supported memory size")
                }
            })?;
        return Ok(Some(EntryAdapter {
            address,
            size,
            metadata,
            static_layout,
        }));
    }
    // `T ! E` carries a primitive; `T ?! E` carries an optional primitive.
    let (success, inner_offset, family) = match variants[0].payload.as_slice() {
        [] => (Some(entry_abi::Scalar::Unit), 0, entry_abi::Family::Result),
        [Type::Struct(unit)] if matches!(&program.types[unit.0 as usize].kind, TypeDefKind::Struct { fields } if fields.is_empty()) => {
            (Some(entry_abi::Scalar::Unit), 0, entry_abi::Family::Result)
        }
        [Type::Primitive(kind)] => (scalar(kind), 0, entry_abi::Family::Result),
        [Type::Enum(option)] => {
            let definition = &program.types[option.0 as usize];
            let optional = match &definition.kind {
                TypeDefKind::Enum { variants } => match variants.as_slice() {
                    [some, none]
                        if definition.entry_outcome == Some(memobits_ir::EntryOutcome::Option)
                            && some.name == "Some"
                            && none.name == "None"
                            && none.payload.is_empty()
                            && definition.error_ancestry.is_none() =>
                    {
                        match some.payload.as_slice() {
                            [Type::Primitive(kind)] => scalar(kind),
                            _ => None,
                        }
                    }
                    _ => None,
                },
                TypeDefKind::Struct { .. } => None,
            };
            let option_layout = layouts[option.0 as usize]
                .enum_layout
                .as_ref()
                .expect("laid out enum");
            (
                optional,
                option_layout.variants[0]
                    .offsets
                    .first()
                    .copied()
                    .unwrap_or(0),
                entry_abi::Family::OptionalResult,
            )
        }
        _ => (None, 0, entry_abi::Family::Result),
    };
    let success = success.ok_or_else(|| {
        format!("{boundary} outcomes require a Unit or primitive success payload (bool, char, integer, or float), or an optional primitive for `T ?! E`")
    })?;
    let failure_variant = outcome.variants().len() - 1;
    let [Type::Struct(error)] = variants[failure_variant].payload.as_slice() else {
        unreachable!("validated outcome error payload");
    };
    let error_def = &program.types[error.0 as usize];
    let error_layout = &layouts[error.0 as usize];
    let TypeDefKind::Struct {
        fields: error_fields,
    } = &error_def.kind
    else {
        unreachable!("validated error struct");
    };
    let path = &error_def.path;
    let error_name = if error_def.error_ancestry == Some(ErrorAncestry::Root) {
        path.name.clone()
    } else {
        format!(
            "{}::{}::{}",
            path.package,
            path.module.join("::"),
            path.name
        )
    };

    let layout = &layouts[id.0 as usize];
    let variants = &layout.enum_layout.as_ref().expect("laid out enum").variants;
    let payload_offset = variants[0]
        .offsets
        .first()
        .copied()
        .unwrap_or(variants[failure_variant].offsets[0]);
    if success != entry_abi::Scalar::Unit {
        debug_assert_eq!(payload_offset, variants[failure_variant].offsets[0]);
    }
    debug_assert_eq!(error_layout.offsets[0], entry_abi::ERROR_ID_BYTES);
    let mut size = layout.size;
    let mut source_leaves = Vec::new();
    let mut canonical_leaves = Vec::new();
    let mut canonical_field_offset = 0u32;
    for (field, source_offset) in error_fields.iter().zip(&error_layout.offsets) {
        append_source_outcome_leaves(
            &program.types,
            layouts,
            &field.ty,
            *source_offset,
            &field.name,
            &mut source_leaves,
        )?;
        let (field_size, align) = canonical_outcome_field_layout(&program.types, &field.ty)?;
        canonical_field_offset = canonical_field_offset
            .checked_add(align - 1)
            .ok_or("error field layout overflow")?
            / align
            * align;
        append_canonical_outcome_leaves(
            &program.types,
            &field.ty,
            canonical_field_offset,
            &field.name,
            &mut canonical_leaves,
        )?;
        canonical_field_offset = canonical_field_offset
            .checked_add(field_size)
            .ok_or("error field layout overflow")?;
    }
    if source_leaves.len() != canonical_leaves.len()
        || source_leaves
            .iter()
            .zip(&canonical_leaves)
            .any(|(source, canonical)| {
                source.0 != canonical.0 || source.1 != canonical.1 || source.3 != canonical.3
            })
    {
        return Err("source and canonical Error field shapes do not match".into());
    }
    let error_field_schema = source_leaves
        .iter()
        .zip(&canonical_leaves)
        .map(|(source, canonical)| {
            format!(
                "{},{},{},{}{}",
                source.0,
                source.1 as u8,
                source.2,
                canonical.2,
                source
                    .3
                    .as_ref()
                    .map(|cases| format!(",{}", cases.replace(',', "")))
                    .unwrap_or_default()
            )
        })
        .collect::<Vec<_>>()
        .join(";");
    if !error_field_schema.is_empty() {
        let fields = entry_abi::parse_error_fields(&error_field_schema)
            .ok_or("invalid generated Error field metadata")?;
        let error_align = fields
            .iter()
            .map(|field| field.source_align())
            .fold(success.align(), u32::max);
        let canonical_error_size = fields
            .iter()
            .map(|field| field.canonical_offset + field.canonical_width())
            .max()
            .unwrap_or(0);
        let canonical_result_size = align_up(
            payload_offset
                .checked_add(canonical_error_size.max(success.width()))
                .ok_or("canonical outcome layout overflow")?,
            error_align,
        )
        .ok_or("canonical outcome layout overflow")?;
        let cleanup_base = size.max(canonical_result_size);
        let string_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar == entry_abi::Scalar::String)
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let list_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar.list_element().is_some())
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let list_string_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar == entry_abi::Scalar::ListString)
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let recursive_list_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar.list_depth() > 1)
            .count() as u32)
            .checked_mul(8)
            .ok_or("outcome cleanup layout overflow")?;
        size = align_up(
            cleanup_base
                .checked_add(string_cleanup_bytes)
                .and_then(|size| size.checked_add(list_cleanup_bytes))
                .and_then(|size| size.checked_add(list_string_cleanup_bytes))
                .and_then(|size| size.checked_add(recursive_list_cleanup_bytes))
                .ok_or("outcome cleanup layout overflow")?,
            error_align,
        )
        .ok_or("outcome cleanup layout overflow")?;
    }
    let metadata = entry_abi::Metadata {
        family,
        success,
        payload_offset: payload_offset
            .try_into()
            .map_err(|_| "invalid entry payload offset")?,
        inner_offset: inner_offset
            .try_into()
            .map_err(|_| "invalid entry optional payload offset")?,
        size,
        error_id: error_layout.error_identity.expect("laid out Error"),
        error_name: &error_name,
        error_fields: &error_field_schema,
    }
    .encode()
    .ok_or_else(|| format!("{boundary} outcome does not fit the metadata format"))?;
    // Keep the return cell outside the guest stack so the configured stack
    // budget still belongs entirely to guest calls.
    let address = static_layout
        .reserve_aligned(size, entry_abi::RESULT_ALIGNMENT)
        .map_err(|error| match error {
            LayoutError::AddressOverflow => format!("{boundary} result exceeds the 32-bit memory"),
            LayoutError::PageLimit => {
                format!("{boundary} result exceeds the supported memory size")
            }
        })?;
    Ok(Some(EntryAdapter {
        address,
        size,
        metadata,
        static_layout,
    }))
}

fn encode(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    stack_size: u32,
    entry: Option<EntryAdapter>,
    library_adapters: Vec<LibraryAdapter>,
    calls: &[HashMap<u32, memobits_ir::Signature>],
    heap_strings: &[memobits_ir::HeapStrings],
    component_abi: bool,
    package_abi: bool,
) -> Result<(Vec<u8>, Vec<Span>), String> {
    let structs = struct_layouts(&program.types)?;
    let sizes = program
        .functions
        .iter()
        .map(|function| {
            FrameLayout::for_function_in(&program.types, &structs, function, stack_size)
                .map(|layout| layout.size)
                .map_err(|error| error.message)
        })
        .collect::<Result<Vec<_>, _>>()?;
    encode_frames_traced(
        program,
        exports,
        &sizes,
        false,
        component_abi,
        stack_size,
        entry,
        library_adapters,
        calls,
        heap_strings,
        package_abi,
    )
}

// Tests may override frame sizes to exercise allocation and restoration
// independently of owner layout.
#[cfg(test)]
fn encode_with_frame_sizes(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    sizes: &[u32],
    stack_size: u32,
) -> Result<Vec<u8>, String> {
    encode_frames(program, exports, sizes, true, stack_size)
}

#[cfg(test)]
fn encode_frames(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    sizes: &[u32],
    observe: bool,
    stack_size: u32,
) -> Result<Vec<u8>, String> {
    encode_frames_traced(
        program,
        exports,
        sizes,
        observe,
        false,
        stack_size,
        None,
        Vec::new(),
        &[],
        &program.heap_strings(),
        false,
    )
    .map(|(bytes, _)| bytes)
}

/// A private literal table. Each entry is a String descriptor with static
/// provenance, followed by the UTF-8 bytes. Guest code copies only
/// the descriptor into its frame; no language operation can write the bytes.
struct StringData<'a> {
    start: Option<u32>,
    offsets: BTreeMap<&'a str, u32>,
    bytes: Vec<u8>,
}

impl<'a> StringData<'a> {
    fn collect(functions: &[&'a Function], layout: &mut StaticLayout) -> Result<Self, String> {
        let mut data = Self {
            start: None,
            offsets: BTreeMap::new(),
            bytes: Vec::new(),
        };
        for function in functions {
            for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
                let texts: Vec<&'a String> = match &instruction.kind {
                    InstructionKind::Constant(Constant::String(text)) => vec![text],
                    InstructionKind::InitInterpolatedString { parts, .. } => parts
                        .iter()
                        .filter_map(|part| match part {
                            memobits_ir::InterpolationPart::Text(text) => Some(text),
                            memobits_ir::InterpolationPart::Value(_)
                            | memobits_ir::InterpolationPart::FormattedValue(_, _) => None,
                        })
                        .collect(),
                    _ => continue,
                };
                for text in texts {
                    if data.offsets.contains_key(text.as_str()) {
                        continue;
                    }
                    let layout_error = "String literals exceed the supported Wasm memory size";
                    let len = u32::try_from(text.len()).map_err(|_| layout_error)?;
                    let size = string_descriptor::SIZE
                        .checked_add(len)
                        .ok_or(layout_error)?;
                    let descriptor = layout.reserve(size).map_err(|_| layout_error)?;
                    let address = descriptor + string_descriptor::SIZE;
                    data.start.get_or_insert(descriptor);
                    data.offsets.insert(text.as_str(), descriptor);
                    data.bytes.extend(string_descriptor::encode(address, len));
                    data.bytes.extend(text.as_bytes());
                }
            }
        }
        Ok(data)
    }
}

fn encode_frames_traced(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    sizes: &[u32],
    observe: bool,
    component_abi: bool,
    stack_size: u32,
    entry: Option<EntryAdapter>,
    library_adapters: Vec<LibraryAdapter>,
    calls: &[HashMap<u32, memobits_ir::Signature>],
    heap_strings: &[memobits_ir::HeapStrings],
    package_abi: bool,
) -> Result<(Vec<u8>, Vec<Span>), String> {
    let mut reachable = BTreeSet::new();
    let mut pending = exports.values().copied().collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        if !reachable.insert(id.0) {
            continue;
        }
        for block in &program.functions[id.0 as usize].blocks {
            for instruction in &block.instructions {
                if let InstructionKind::Call {
                    callee:
                        Operand {
                            source: Source::Function(target),
                            ..
                        },
                    ..
                } = &instruction.kind
                {
                    pending.push(*target);
                }
                // A function used as a value stays reachable through its slot.
                if let InstructionKind::Constant(Constant::Function(target)) = &instruction.kind {
                    pending.push(*target);
                }
                if let InstructionKind::ClosureNew {
                    function: target, ..
                } = &instruction.kind
                {
                    pending.push(*target);
                }
                if let InstructionKind::ClosureOwned {
                    function: target, ..
                } = &instruction.kind
                {
                    pending.push(*target);
                }
            }
        }
    }
    let slots = function_values::function_slots(program, &reachable);
    let value_captures = function_values::function_captures(program, &reachable);
    let owned_environments = function_values::owned_environments(program, &reachable);
    let selected = reachable
        .iter()
        .map(|id| &program.functions[*id as usize])
        .collect::<Vec<_>>();
    // `read_line` becomes two raw imports (length, then copy) behind one wrapper.
    let is_read_line =
        |function: &Function| host_import(function) == Some(("memobits:console", "read_line"));
    // `read_into` / `read_line_into`: the wrapper passes the array address and
    // its declared byte length to a `(ptr, len) -> i32` import.
    let is_sized_read = |function: &Function| {
        matches!(
            host_import(function),
            Some(("memobits:console", "read_into" | "read_line_into"))
        )
    };
    let read_line_imports = selected
        .iter()
        .filter(|function| is_read_line(function))
        .count() as u32;
    let import_count = selected
        .iter()
        .filter(|function| host_import(function).is_some())
        .count() as u32
        + read_line_imports;
    let mut next_import = 0u32;
    let mut next_definition = import_count;
    let mut indices = reachable
        .iter()
        .map(|id| {
            let function = &program.functions[*id as usize];
            let index = if host_import(function).is_some() {
                let index = next_import;
                next_import += if is_read_line(function) { 2 } else { 1 };
                index
            } else {
                let index = next_definition;
                next_definition += 1;
                index
            };
            (*id, index)
        })
        .collect::<BTreeMap<_, _>>();
    let layout = library_adapters
        .last()
        .map(|item| &item.adapter)
        .or(entry.as_ref());
    let mut static_layout = match layout {
        Some(adapter) => adapter.static_layout,
        None => {
            StaticLayout::new(stack_size).ok_or("stack size does not fit the Wasm address space")?
        }
    };
    let strings = StringData::collect(&selected, &mut static_layout)?;
    let mut signatures = Vec::new();
    let function_types = selected
        .iter()
        .map(|function| {
            let signature = function.signature.clone();
            if let Some(index) = signatures.iter().position(|known| known == &signature) {
                index as u32
            } else {
                let index = signatures.len() as u32;
                signatures.push(signature);
                index
            }
        })
        .collect::<Vec<_>>();
    // Signatures of indirect calls get a Wasm type too (often shared).
    let mut call_types: Vec<HashMap<u32, u32>> = vec![HashMap::new(); program.functions.len()];
    for id in &reachable {
        for (value, signature) in calls.get(*id as usize).into_iter().flatten() {
            let signature = function_values::with_environment(signature);
            let index = signatures
                .iter()
                .position(|known| known == &signature)
                .unwrap_or_else(|| {
                    signatures.push(signature.clone());
                    signatures.len() - 1
                });
            call_types[*id as usize].insert(*value, index as u32);
        }
    }
    // Every table entry is a thunk of the indirect-call type of its value.
    let mut thunk_types: BTreeMap<u32, u32> = BTreeMap::new();
    for (target, captures) in &value_captures {
        let signature = function_values::with_environment(&function_values::value_signature(
            &program.functions[*target as usize],
            *captures,
        ));
        let index = signatures
            .iter()
            .position(|known| known == &signature)
            .unwrap_or_else(|| {
                signatures.push(signature.clone());
                signatures.len() - 1
            });
        thunk_types.insert(*target, index as u32);
    }
    let mut types = TypeSection::new();
    for signature in &signatures {
        // Aggregate results and returned String view descriptors are written
        // through caller-owned hidden pointer parameters.
        let hidden_result = is_aggregate(signature.result.as_ref()).then_some(ValType::I32);
        let hidden_view = signature
            .borrowed_result_source
            .is_some()
            .then_some(ValType::I32);
        let params = signature
            .parameters
            .iter()
            .map(|p| {
                if p.access == memobits_ir::Access::Owned {
                    wasm_type(&p.ty)
                } else {
                    ValType::I32
                }
            })
            .chain(hidden_result)
            .chain(hidden_view)
            .collect::<Vec<_>>();
        let results = if matches!(signature.result.as_ref(), Type::Primitive(Primitive::Unit))
            || is_aggregate(signature.result.as_ref())
        {
            Vec::new()
        } else {
            vec![wasm_type(&signature.result)]
        };
        types.ty().function(params, results);
    }
    let mut functions = FunctionSection::new();
    for (function, type_index) in selected.iter().zip(&function_types) {
        if host_import(function).is_none() {
            functions.function(*type_index);
        }
    }
    let adapter_indices: BTreeMap<_, _> = library_adapters
        .iter()
        .enumerate()
        .map(|(index, item)| {
            (
                &item.alias,
                selected.len() as u32 + read_line_imports + index as u32,
            )
        })
        .collect();
    let mut export_section = ExportSection::new();
    for (name, function) in exports {
        let index = if let Some(&index) = adapter_indices.get(name) {
            index
        } else if entry.is_some() && name == entry_abi::ENTRY_EXPORT {
            selected.len() as u32 + read_line_imports
        } else {
            indices[&function.0]
        };
        export_section.export(name, ExportKind::Func, index);
    }
    if entry.is_some() {
        types.ty().function([], [ValType::I32, ValType::I32]);
        functions.function(signatures.len() as u32);
    }
    let adapter_type_start = signatures.len() as u32 + u32::from(entry.is_some());
    for (index, adapter) in library_adapters.iter().enumerate() {
        let function = &program.functions[adapter.function.0 as usize];
        let params = function
            .signature
            .parameters
            .iter()
            .map(|parameter| wasm_type(&parameter.ty))
            .collect::<Vec<_>>();
        types.ty().function(params, [ValType::I32, ValType::I32]);
        functions.function(adapter_type_start + index as u32);
    }
    let component_owned_values = component_abi
        && exports.values().any(|id| {
            let signature = &program.functions[id.0 as usize].signature;
            signature.parameters.iter().any(|parameter| {
                parameter.ty == Type::String
                    || component_list_supported(&parameter.ty)
                    || component_array_supported(program, &parameter.ty)
                    || matches!(parameter.ty, Type::Struct(_))
                    || matches!(parameter.ty, Type::Enum(_))
                        && component_enum_supported(program, &parameter.ty)
            }) || *signature.result == Type::String
                || component_list_supported(&signature.result)
                || component_array_supported(program, &signature.result)
                || matches!(signature.result.as_ref(), Type::Struct(_))
                || matches!(signature.result.as_ref(), Type::Enum(_))
                    && component_enum_supported(program, &signature.result)
                || component_outcome_has_string_error(program, &signature.result)
        });
    const PACKAGE_MEMORY_EXPORT: &str = "__memobits_package_memory_v1";
    const PACKAGE_RELEASE_EXPORT: &str = "__memobits_package_release_v1";
    const PACKAGE_RESERVE_EXPORT: &str = "__memobits_package_reserve_v1";
    let package_owned_values = package_abi
        && (exports.values().any(|id| {
            let signature = &program.functions[id.0 as usize].signature;
            signature.parameters.iter().any(|parameter| {
                parameter.ty == Type::String
                    || parameter.access != memobits_ir::Access::Owned
                    || component_list_supported(&parameter.ty)
                    || package_record_supported(program, &parameter.ty)
                    || package_enum_supported(program, &parameter.ty)
                    || package_array_supported(program, &parameter.ty)
            }) || *signature.result == Type::String
                || component_list_supported(&signature.result)
                || package_record_supported(program, &signature.result)
                || package_enum_supported(program, &signature.result)
                || package_array_supported(program, &signature.result)
        }) || program.functions.iter().any(|function| {
            host_import(function).is_some_and(|(module, _)| module.starts_with("memobits:package:"))
                && (function.signature.parameters.iter().any(|parameter| {
                    parameter.ty == Type::String
                        || parameter.access != memobits_ir::Access::Owned
                        || component_list_supported(&parameter.ty)
                        || package_record_supported(program, &parameter.ty)
                        || package_enum_supported(program, &parameter.ty)
                        || package_array_supported(program, &parameter.ty)
                }) || *function.signature.result == Type::String
                    || component_list_supported(&function.signature.result)
                    || package_record_supported(program, &function.signature.result)
                    || package_enum_supported(program, &function.signature.result)
                    || package_array_supported(program, &function.signature.result))
        }));
    if package_owned_values {
        for reserved in [
            PACKAGE_MEMORY_EXPORT,
            PACKAGE_RELEASE_EXPORT,
            PACKAGE_RESERVE_EXPORT,
        ] {
            if exports.contains_key(reserved) {
                return Err(format!(
                    "export name '{reserved}' is reserved for package ABI adaptation"
                ));
            }
        }
    }
    let console_write_str = selected
        .iter()
        .any(|function| host_import(function) == Some(("memobits:console", "write_str")));
    let console_read_line = selected.iter().any(|function| is_read_line(function));
    let console_sized_read = selected.iter().any(|function| is_sized_read(function));
    if entry.is_some()
        || !library_adapters.is_empty()
        || component_owned_values
        || package_owned_values
        || console_write_str
        || console_read_line
        || console_sized_read
    {
        export_section.export(entry_abi::MEMORY_EXPORT, ExportKind::Memory, 0);
    }
    let adapter_count = u32::from(entry.is_some()) + library_adapters.len() as u32;
    let has_list_push = reachable.iter().any(|id| {
        program.functions[*id as usize]
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|inst| {
                matches!(
                    inst.kind,
                    InstructionKind::ListPush { .. } | InstructionKind::ListInsert { .. }
                )
            })
    });
    let has_string_append = reachable.iter().any(|id| {
        program.functions[*id as usize]
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|inst| matches!(inst.kind, InstructionKind::AppendString { .. }))
    });
    let has_interpolation = reachable.iter().any(|id| {
        program.functions[*id as usize]
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|inst| matches!(inst.kind, InstructionKind::InitInterpolatedString { .. }))
    });
    let use_heap = component_owned_values
        || package_owned_values
        || console_read_line
        || has_list_push
        || has_string_append
        || has_interpolation
        || reachable.iter().any(|id| {
            program.functions[*id as usize]
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .any(|inst| matches!(inst.kind, InstructionKind::StringSlice { .. }))
        })
        || reachable.iter().any(|id| {
            let facts = &heap_strings[*id as usize];
            !facts.locals.is_empty() || facts.returns_heap_ok
        });
    let heap_copy_index = use_heap.then(|| {
        // The helper's function index follows all selected functions and
        // adapters. Its type index follows deduplicated signatures instead.
        let first_type = signatures.len() as u32 + adapter_count;
        types.ty().function([ValType::I32; 5], [ValType::I32]); // String copy
        types.ty().function([ValType::I32], []); // block release
        types.ty().function([ValType::I32], [ValType::I32]); // block reservation
        for offset in 0..3 {
            functions.function(first_type + offset);
        }
        if has_list_push {
            types.ty().function([ValType::I32; 2], [ValType::I32]);
            functions.function(first_type + 3);
        }
        if has_string_append {
            types.ty().function([ValType::I32; 2], [ValType::I32]);
            functions.function(first_type + 3 + u32::from(has_list_push));
        }
        selected.len() as u32 + read_line_imports + adapter_count
    });
    if package_owned_values {
        let heap = heap_copy_index.expect("package String signatures require the guest allocator");
        export_section.export(PACKAGE_MEMORY_EXPORT, ExportKind::Memory, 0);
        export_section.export(PACKAGE_RELEASE_EXPORT, ExportKind::Func, heap + 1);
        export_section.export(PACKAGE_RESERVE_EXPORT, ExportKind::Func, heap + 2);
    }
    if component_owned_values {
        let heap =
            heap_copy_index.expect("component String signatures require the guest allocator");
        for name in [
            "__memobits_component_release",
            "__memobits_component_reserve",
        ] {
            if exports.contains_key(name) {
                return Err(format!(
                    "export name '{name}' is reserved for Component Model String adaptation"
                ));
            }
        }
        export_section.export("__memobits_component_release", ExportKind::Func, heap + 1);
        export_section.export("__memobits_component_reserve", ExportKind::Func, heap + 2);
    }
    let utf8 = reachable
        .iter()
        .any(|id| {
            let function = &program.functions[*id as usize];
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .any(|inst| match &inst.kind {
                    InstructionKind::ValidateUtf8 { .. } => true,
                    InstructionKind::StringView { source, .. } => {
                        byte_buffer_length(function, source).is_some()
                    }
                    _ => false,
                })
        })
        .then(|| {
            let prior = adapter_count
                + if use_heap {
                    3 + u32::from(has_list_push) + u32::from(has_string_append)
                } else {
                    0
                };
            types.ty().function([ValType::I32; 3], [ValType::I64]);
            functions.function(signatures.len() as u32 + prior);
            (selected.len() as u32 + read_line_imports + prior, program)
        });
    let has_float = reachable.iter().any(|id| {
        let function = &program.functions[*id as usize];
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|inst| match &inst.kind {
                InstructionKind::InitInterpolatedString { parts, .. } => parts.iter().any(|part| {
                    matches!(
                        part,
                        memobits_ir::InterpolationPart::Value(operand)
                        | memobits_ir::InterpolationPart::FormattedValue(operand, _)
                            if matches!(
                                value_type(function, operand),
                                Ok(Type::Primitive(Primitive::F32 | Primitive::F64))
                            )
                    )
                }),
                _ => false,
            })
    });
    // Size-class table of the guest allocator (bitmap and class heads), zeroed
    // by fresh memory.
    let heap_table = if use_heap {
        static_layout
            .reserve(string_heap::TABLE_BYTES)
            .map_err(|_| "allocator table exceeds the supported memory size")?
    } else {
        0
    };
    let float_scratch = if has_float {
        Some(
            static_layout
                .reserve(float_format::SCRATCH_BYTES)
                .map_err(|_| "float formatting scratch exceeds the supported memory size")?,
        )
    } else {
        None
    };
    let fmt = has_interpolation.then(|| {
        let prior = adapter_count
            + if use_heap {
                3 + u32::from(has_list_push) + u32::from(has_string_append)
            } else {
                0
            }
            + u32::from(utf8.is_some());
        types.ty().function(
            [ValType::I64, ValType::I32, ValType::I32, ValType::I32],
            [ValType::I32],
        ); // int_len
        types.ty().function(
            [
                ValType::I32,
                ValType::I64,
                ValType::I32,
                ValType::I32,
                ValType::I32,
                ValType::I32,
                ValType::I32,
            ],
            [ValType::I32],
        ); // int_write
        types
            .ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]); // char_write
        types.ty().function([ValType::I32; 3], []); // fill_write
        for offset in 0..interpolation::HELPER_COUNT {
            functions.function(signatures.len() as u32 + prior + offset);
        }
        if has_float {
            for (offset, (params, results)) in float_format::signatures().into_iter().enumerate() {
                types.ty().function(params, results);
                functions.function(
                    signatures.len() as u32 + prior + interpolation::HELPER_COUNT + offset as u32,
                );
            }
        }
        selected.len() as u32 + read_line_imports + prior
    });
    let has_frames = heap_copy_index.is_some()
        || reachable.iter().any(|id| {
            host_import(&program.functions[*id as usize]).is_none() && sizes[*id as usize] != 0
        });
    if observe && has_frames {
        export_section.export("__test_memory", ExportKind::Memory, 0);
        export_section.export("__test_sp", ExportKind::Global, 0);
    }
    if has_frames {
        export_section.export(
            STACK_OVERFLOW_EXPORT,
            ExportKind::Global,
            OVERFLOW_FLAG_GLOBAL,
        );
    }
    let structs = struct_layouts(&program.types)?;
    // Thunks come last in the function index space (after every helper).
    let mut thunk_indices: BTreeMap<u32, u32> = BTreeMap::new();
    for (target, type_index) in &thunk_types {
        thunk_indices.insert(*target, import_count + functions.len());
        functions.function(*type_index);
    }
    // Recursive owner types are released by functions of their own.
    let recursive_ids = if heap_copy_index.is_some() {
        recursive::recursive_types(&program.types)
    } else {
        Vec::new()
    };
    let recursive_base = import_count + functions.len();
    if !recursive_ids.is_empty() {
        let type_index = types.len();
        types.ty().function([ValType::I32], []);
        for _ in &recursive_ids {
            functions.function(type_index);
        }
        // The shared drain function takes nothing.
        functions.function(types.len());
        types.ty().function([], []);
    }
    let _recursive_table = recursive::install(recursive_ids.clone(), recursive_base);
    // `memobits:console.write_str` imports `(ptr: i32, len: i32) -> ()` so the
    // host ABI does not expose Memobits's internal String descriptor layout.
    // Guest callers (direct and indirect) invoke a tiny wrapper that unpacks
    // `(address, length)` from the descriptor and releases owned heap storage
    // after the host call when the allocator is present.
    let write_str_import_type = console_write_str.then(|| {
        let index = types.len();
        types.ty().function([ValType::I32, ValType::I32], []);
        index
    });
    let mut import_section = ImportSection::new();
    // Wrapper bodies must follow the order of their function-section entries:
    // `WriteStr(raw import, owned)` or `ReadLine(length import, copy import,
    // payload offset)`.
    enum HostWrapper {
        WriteStr(u32, bool),
        ReadLine(u32, u32, u32),
        SizedRead(u32, u32),
    }
    let sized_read_type = console_sized_read.then(|| {
        let index = types.len();
        types
            .ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]);
        index
    });
    let mut host_wrappers: Vec<HostWrapper> = Vec::new();
    let read_line_types = console_read_line.then(|| {
        let length = types.len();
        types.ty().function([], [ValType::I32]);
        let copy = types.len();
        types.ty().function([ValType::I32, ValType::I32], []);
        (length, copy)
    });
    for ((id, function), type_index) in reachable.iter().zip(&selected).zip(&function_types) {
        if let Some((module, name)) = host_import(function) {
            if is_sized_read(function) {
                let Some(Type::Array { len, .. }) = function
                    .signature
                    .parameters
                    .first()
                    .map(|parameter| &parameter.ty)
                else {
                    return Err("sized read import needs an array parameter".into());
                };
                let raw_import = indices[id];
                import_section.import(module, name, EntityType::Function(sized_read_type.unwrap()));
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                host_wrappers.push(HostWrapper::SizedRead(raw_import, *len));
            } else if is_read_line(function) {
                let (length_type, copy_type) = read_line_types.unwrap();
                let raw_length = indices[id];
                import_section.import(module, "read_line_len", EntityType::Function(length_type));
                import_section.import(module, "read_line_copy", EntityType::Function(copy_type));
                let Type::Enum(option) = function.signature.result.as_ref() else {
                    return Err("read_line must return string?".into());
                };
                let payload = structs
                    .get(option.0 as usize)
                    .and_then(|layout| layout.enum_layout.as_ref())
                    .and_then(|layout| layout.variants.first())
                    .and_then(|some| some.offsets.first())
                    .copied()
                    .ok_or("missing string? payload layout")?;
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                host_wrappers.push(HostWrapper::ReadLine(raw_length, raw_length + 1, payload));
            } else if module == "memobits:console" && name == "write_str" {
                let raw_import = indices[id];
                import_section.import(
                    module,
                    name,
                    EntityType::Function(write_str_import_type.unwrap()),
                );
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                let owned_param = function
                    .signature
                    .parameters
                    .first()
                    .is_some_and(|parameter| parameter.access == memobits_ir::Access::Owned);
                host_wrappers.push(HostWrapper::WriteStr(raw_import, owned_param));
            } else {
                import_section.import(module, name, EntityType::Function(*type_index));
            }
        }
    }
    let mut code = CodeSection::new();
    let mut traps = Traps {
        global: if has_frames { TRAP_GLOBAL } else { 0 },
        spans: Vec::new(),
    };
    for id in &reachable {
        if host_import(&program.functions[*id as usize]).is_some() {
            continue;
        }
        let function = &program.functions[*id as usize];
        let indirect_calls = calls.get(*id as usize).cloned().unwrap_or_default();
        let borrowed_result_calls = borrowed_result_calls(program, function, &indirect_calls);
        code.function(&compile_function(
            program,
            function,
            &indices,
            &FunctionValues {
                slots: &slots,
                calls: &call_types[*id as usize],
                borrowed_result_calls: &borrowed_result_calls,
            },
            sizes[*id as usize],
            observe,
            &structs,
            stack_size,
            &strings.offsets,
            &heap_strings[*id as usize].locals,
            heap_copy_index,
            heap_copy_index
                .filter(|_| has_string_append)
                .map(|copy| copy + 3 + u32::from(has_list_push)),
            utf8,
            fmt,
            &mut traps,
        )?);
    }
    if let Some(adapter) = &entry {
        let mut wrapper = WasmFunction::new([]);
        wrapper.instruction(&WasmInstruction::I32Const(adapter.address as i32));
        wrapper.instruction(&WasmInstruction::Call(
            indices[&exports[entry_abi::ENTRY_EXPORT].0],
        ));
        wrapper.instruction(&WasmInstruction::I32Const(adapter.address as i32));
        wrapper.instruction(&WasmInstruction::I32Const(adapter.size as i32));
        wrapper.instruction(&WasmInstruction::End);
        code.function(&wrapper);
    }
    for adapter in &library_adapters {
        let function = &program.functions[adapter.function.0 as usize];
        let mut wrapper = WasmFunction::new([]);
        for index in 0..function.signature.parameters.len() {
            wrapper.instruction(&WasmInstruction::LocalGet(index as u32));
        }
        wrapper.instruction(&WasmInstruction::I32Const(adapter.adapter.address as i32));
        wrapper.instruction(&WasmInstruction::Call(indices[&adapter.function.0]));
        wrapper.instruction(&WasmInstruction::I32Const(adapter.adapter.address as i32));
        wrapper.instruction(&WasmInstruction::I32Const(adapter.adapter.size as i32));
        wrapper.instruction(&WasmInstruction::End);
        code.function(&wrapper);
    }
    if let Some(copy) = heap_copy_index {
        code.function(&string_heap::copy_ranges(copy + 2));
        code.function(&string_heap::releaser(heap_table));
        code.function(&string_heap::reserve(heap_table));
        if has_list_push {
            code.function(&list_descriptor::append(copy + 2, copy + 1));
        }
        if has_string_append {
            code.function(&string_heap::append(copy + 2, copy + 1));
        }
    }
    if utf8.is_some() {
        code.function(&utf8::validator());
    }
    if fmt.is_some() {
        code.function(&interpolation::int_len());
        code.function(&interpolation::int_write());
        code.function(&interpolation::char_write());
        code.function(&interpolation::fill_write());
        if let Some(scratch) = float_scratch {
            let first = fmt.ok_or("missing formatting helpers")? + interpolation::HELPER_COUNT;
            for function in float_format::functions(first, scratch) {
                code.function(&function);
            }
        }
    }
    for (target, captures) in &value_captures {
        let function = &program.functions[*target as usize];
        let declared = function.signature.parameters.len() - captures;
        let hidden = is_aggregate(function.signature.result.as_ref());
        let hidden_view = function.signature.borrowed_result_source.is_some();
        let mut thunk = WasmFunction::new([]);
        for index in 0..declared as u32 {
            thunk.instruction(&WasmInstruction::LocalGet(index));
        }
        if let Some((enum_id, variant)) = owned_environments.get(target) {
            // An owned closure: the environment word points at the enum value
            // in the heap block; each capture is a field of its variant.
            let layout = structs[*enum_id as usize]
                .enum_layout
                .as_ref()
                .ok_or("owned closure environment is not an enum")?;
            for capture in 0..*captures {
                thunk.instruction(&WasmInstruction::LocalGet(declared as u32));
                thunk.instruction(&WasmInstruction::I32Const(
                    layout.variants[*variant as usize].offsets[capture] as i32,
                ));
                thunk.instruction(&WasmInstruction::I32Add);
            }
        } else {
            for capture in 0..*captures as u32 {
                thunk.instruction(&WasmInstruction::LocalGet(declared as u32));
                thunk.instruction(&WasmInstruction::I32Load(MemArg {
                    offset: u64::from(capture * 4),
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
            }
        }
        if hidden {
            thunk.instruction(&WasmInstruction::LocalGet(declared as u32 + 1));
        }
        if hidden_view {
            thunk.instruction(&WasmInstruction::LocalGet(
                declared as u32 + 1 + u32::from(hidden),
            ));
        }
        thunk.instruction(&WasmInstruction::Call(indices[target]));
        thunk.instruction(&WasmInstruction::End);
        code.function(&thunk);
    }
    for id in &recursive_ids {
        code.function(&recursive::body(
            &program.types,
            &structs,
            *id,
            heap_copy_index,
        )?);
    }
    if !recursive_ids.is_empty() {
        code.function(&recursive::drain(
            &program.types,
            &structs,
            heap_copy_index,
        )?);
    }
    for host_wrapper in host_wrappers {
        match host_wrapper {
            HostWrapper::ReadLine(raw_length, raw_copy, payload) => {
                // Local 0 is the caller's hidden result pointer; 1 the line length;
                // 2 the reserved block. `Some` is tag 0 and `None` is tag 1.
                let reserve = heap_copy_index.ok_or("read_line requires the guest allocator")? + 2;
                let mut wrapper = WasmFunction::new([(2, ValType::I32)]);
                let tag_arg = memory_arg(Primitive::U8);
                wrapper.instruction(&WasmInstruction::Call(raw_length));
                wrapper.instruction(&WasmInstruction::LocalTee(1));
                wrapper.instruction(&WasmInstruction::I32Const(0));
                wrapper.instruction(&WasmInstruction::I32LtS);
                wrapper.instruction(&WasmInstruction::If(BlockType::Empty));
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                wrapper.instruction(&WasmInstruction::I32Const(1));
                wrapper.instruction(&WasmInstruction::I32Store8(tag_arg));
                wrapper.instruction(&WasmInstruction::Else);
                wrapper.instruction(&WasmInstruction::LocalGet(1));
                wrapper.instruction(&WasmInstruction::Call(reserve));
                wrapper.instruction(&WasmInstruction::LocalTee(2));
                wrapper.instruction(&WasmInstruction::I32Eqz);
                wrapper.instruction(&WasmInstruction::If(BlockType::Empty));
                wrapper.instruction(&WasmInstruction::Unreachable);
                wrapper.instruction(&WasmInstruction::End);
                wrapper.instruction(&WasmInstruction::LocalGet(2));
                wrapper.instruction(&WasmInstruction::I32Const(string_heap::HEADER_BYTES));
                wrapper.instruction(&WasmInstruction::I32Add);
                wrapper.instruction(&WasmInstruction::LocalGet(1));
                wrapper.instruction(&WasmInstruction::Call(raw_copy));
                for (store, value) in [(0, 0u32), (1, 1), (2, 2)] {
                    // Descriptor fields: address, byte length, allocation (block header).
                    wrapper.instruction(&WasmInstruction::LocalGet(0));
                    wrapper.instruction(&WasmInstruction::I32Const(payload as i32));
                    wrapper.instruction(&WasmInstruction::I32Add);
                    match value {
                        0 => {
                            wrapper.instruction(&WasmInstruction::LocalGet(2));
                            wrapper
                                .instruction(&WasmInstruction::I32Const(string_heap::HEADER_BYTES));
                            wrapper.instruction(&WasmInstruction::I32Add);
                            string_descriptor::store_address(&mut wrapper);
                        }
                        1 => {
                            wrapper.instruction(&WasmInstruction::LocalGet(1));
                            string_descriptor::store_length(&mut wrapper);
                        }
                        _ => {
                            wrapper.instruction(&WasmInstruction::LocalGet(2));
                            string_descriptor::store_allocation(&mut wrapper);
                        }
                    }
                    let _ = store;
                }
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                wrapper.instruction(&WasmInstruction::I32Const(0));
                wrapper.instruction(&WasmInstruction::I32Store8(tag_arg));
                wrapper.instruction(&WasmInstruction::End);
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
            HostWrapper::SizedRead(raw_import, len) => {
                let mut wrapper = WasmFunction::new([]);
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                wrapper.instruction(&WasmInstruction::I32Const(len as i32));
                wrapper.instruction(&WasmInstruction::Call(raw_import));
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
            HostWrapper::WriteStr(raw_import, owned_param) => {
                let mut wrapper = WasmFunction::new([]);
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                string_descriptor::load_address(&mut wrapper);
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                string_descriptor::load_length(&mut wrapper);
                wrapper.instruction(&WasmInstruction::Call(raw_import));
                if owned_param {
                    if let Some(heap_copy) = heap_copy_index {
                        wrapper.instruction(&WasmInstruction::LocalGet(0));
                        string_descriptor::load_allocation(&mut wrapper);
                        wrapper.instruction(&WasmInstruction::Call(heap_copy + 1));
                    }
                }
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
        }
    }
    // Check sites may exist without any frame (pure arithmetic), so the trap
    // record needs a global of its own then.
    let has_traps = heap_copy_index.is_some() || !traps.spans.is_empty();
    if has_traps {
        export_section.export(TRAP_EXPORT, ExportKind::Global, traps.global);
    }
    let mut memories = MemorySection::new();
    let mut globals = GlobalSection::new();
    let has_memory = has_frames
        || entry.is_some()
        || !library_adapters.is_empty()
        || strings.start.is_some()
        || console_write_str
        || console_read_line;
    if has_memory {
        let pages = static_layout.pages();
        memories.memory(MemoryType {
            minimum: pages,
            maximum: Some(if heap_copy_index.is_some() {
                memory::MAX_PAGES
            } else {
                pages
            }),
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }
    if has_frames {
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(FRAME_START as i32),
        );
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
    }
    if has_traps {
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
    }
    if heap_copy_index.is_some() {
        // Concat always has a String frame cell and an allocation trap site.
        debug_assert!(has_frames && has_traps);
        let heap_start = align_up(static_layout.end(), string_heap::BLOCK_ALIGN)
            .ok_or("heap start exceeds Wasm32 address space")?;
        let heap_global = GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        };
        globals.global(heap_global, &ConstExpr::i32_const(heap_start as i32));
        globals.global(heap_global, &ConstExpr::i32_const(0));
        // One worklist head per deferred kind of recursive release.
        for _ in 0..recursive::head_count() {
            globals.global(heap_global, &ConstExpr::i32_const(0));
        }
    }
    let mut module = Module::new();
    module.section(&types);
    if !selected
        .iter()
        .all(|function| host_import(function).is_none())
    {
        module.section(&import_section);
    }
    module.section(&functions);
    if !slots.is_empty() {
        let mut tables = TableSection::new();
        tables.table(TableType {
            element_type: RefType::FUNCREF,
            table64: false,
            minimum: slots.len() as u64 + 1,
            maximum: Some(slots.len() as u64 + 1),
            shared: false,
        });
        module.section(&tables);
    }
    if has_memory {
        module.section(&memories);
    }
    if has_frames || has_traps {
        module.section(&globals);
    }
    module.section(&export_section);
    if !slots.is_empty() {
        // Slot 0 stays empty so a zero function value traps.
        let mut by_slot = slots.iter().collect::<Vec<_>>();
        by_slot.sort_by_key(|(_, slot)| **slot);
        let indices = by_slot
            .iter()
            .map(|(id, _)| thunk_indices[id])
            .collect::<Vec<_>>();
        let mut elements = ElementSection::new();
        elements.active(
            Some(0),
            &ConstExpr::i32_const(1),
            Elements::Functions(std::borrow::Cow::Borrowed(&indices)),
        );
        module.section(&elements);
    }
    module.section(&code);
    if let Some(start) = strings.start {
        let mut data = DataSection::new();
        data.active(0, &ConstExpr::i32_const(start as i32), strings.bytes);
        module.section(&data);
    }
    if let Some(adapter) = entry {
        module.section(&CustomSection {
            name: entry_abi::SECTION.into(),
            data: adapter.metadata.into(),
        });
    }
    if !library_adapters.is_empty() {
        let records = library_adapters
            .iter()
            .map(|adapter| {
                let outcome = entry_abi::Metadata::decode(&adapter.adapter.metadata)?;
                Some(entry_abi::LibraryMetadata {
                    alias: &adapter.alias,
                    outcome,
                })
            })
            .collect::<Option<Vec<_>>>()
            .ok_or("invalid library outcome metadata")?;
        let data = entry_abi::LibraryMetadata::encode_all(&records)
            .ok_or("library outcome metadata exceeds its wire format")?;
        module.section(&CustomSection {
            name: entry_abi::LIBRARY_SECTION.into(),
            data: data.into(),
        });
    }
    Ok((module.finish(), traps.spans))
}

#[allow(clippy::too_many_arguments)]
/// What a function body needs to create and call function values: the table
/// slot of each function used as a value, and the Wasm type of each indirect
/// call (by output value).
struct FunctionValues<'a> {
    slots: &'a BTreeMap<u32, u32>,
    calls: &'a HashMap<u32, u32>,
    borrowed_result_calls: &'a HashSet<u32>,
}

fn borrowed_result_calls(
    program: &Program,
    function: &Function,
    indirect: &HashMap<u32, memobits_ir::Signature>,
) -> HashSet<u32> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| {
            let (InstructionKind::Call { callee, .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                return None;
            };
            let returns_borrow = match callee.source {
                Source::Function(target) => program
                    .functions
                    .get(target.0 as usize)
                    .is_some_and(|target| target.signature.borrowed_result_source.is_some()),
                _ => indirect
                    .get(&output.0)
                    .is_some_and(|signature| signature.borrowed_result_source.is_some()),
            };
            returns_borrow.then_some(output.0)
        })
        .collect()
}

fn compile_function(
    program: &Program,
    function: &Function,
    indices: &BTreeMap<u32, u32>,
    values: &FunctionValues,
    frame_size: u32,
    observe: bool,
    structs: &[StructLayout],
    stack_size: u32,
    strings: &BTreeMap<&str, u32>,
    heap_locals: &HashSet<LocalId>,
    heap_copy_index: Option<u32>,
    string_append_index: Option<u32>,
    utf8: Option<(u32, &Program)>,
    fmt: Option<u32>,
    traps: &mut Traps,
) -> Result<WasmFunction, String> {
    let layout = FrameLayout::for_function_in(&program.types, structs, function, stack_size)
        .map_err(|error| error.message)?;
    let result_is_array = is_aggregate(function.signature.result.as_ref());
    let returns_borrowed_view = function.signature.borrowed_result_source.is_some();
    // Wasm parameters: source parameters plus hidden result and view storage.
    let param_count = function.signature.parameters.len() as u32
        + u32::from(result_is_array)
        + u32::from(returns_borrowed_view);
    let mut local_types = function
        .locals
        .iter()
        .map(|local| wasm_type(&local.ty))
        .collect::<Vec<_>>();
    local_types.extend(function.values.iter().map(wasm_type));
    let max_array_depth = function
        .locals
        .iter()
        .map(|local| max_string_array_depth(&program.types, &local.ty, &mut HashSet::new()))
        .chain(
            function
                .values
                .iter()
                .map(|ty| max_string_array_depth(&program.types, ty, &mut HashSet::new())),
        )
        .max()
        .unwrap_or(0);
    local_types.push(ValType::I32); // dispatcher program counter
    local_types.push(ValType::I64); // exact wide intermediate for <= 32-bit ints
    local_types.push(ValType::I32); // integer power exponent countdown
    let has_string_search = function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| matches!(instruction.kind, InstructionKind::StringSearch { .. }));
    if has_string_search {
        local_types.extend([ValType::I32, ValType::I32, ValType::I32]);
    }
    if frame_size != 0 {
        local_types.push(ValType::I32);
    } // activation frame base
    let cleanup_local_count = 1usize.saturating_add(max_array_depth.saturating_mul(2));
    local_types.extend(std::iter::repeat_n(ValType::I32, cleanup_local_count));
    let locals = local_types
        .into_iter()
        .map(|ty| (1, ty))
        .collect::<Vec<_>>();
    let pc = param_count + function.locals.len() as u32 + function.values.len() as u32;
    let scratch64 = pc + 1;
    let power_count = scratch64 + 1;
    let search_scratch = power_count + 1;
    let cleanup_base =
        power_count + 1 + if has_string_search { 3 } else { 0 } + u32::from(frame_size != 0);
    let mut wasm = WasmFunction::new(locals);
    let body = &mut wasm;
    let frame = (frame_size != 0).then_some(FrameState {
        base: power_count + 1 + if has_string_search { 3 } else { 0 },
        size: frame_size,
        limit: FRAME_START + stack_size,
    });
    if let Some(frame) = frame {
        frame.enter(body);
        if observe {
            // Test-only watermark in the allocated frame: its own base address.
            body.instruction(&WasmInstruction::LocalGet(frame.base));
            body.instruction(&WasmInstruction::LocalGet(frame.base));
            body.instruction(&WasmInstruction::I32Store(wasm_encoder::MemArg {
                offset: 0,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
        }
    }
    for (index, local) in function.parameter_locals.iter().enumerate() {
        let site = traps.site(Some(function.span));
        guard_parameter(
            body,
            site,
            index as u32,
            &function.locals[local.0 as usize].ty,
        )?;
        if let Some(slot) = layout.slots.get(&local.0) {
            emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
            body.instruction(&WasmInstruction::LocalGet(index as u32));
            emit_store(body, slot.ty);
            continue;
        }
        if let Some(cell) = layout.arrays.get(&Slot::Local(local.0)) {
            // An owned array arrives as a pointer to caller-side storage. The
            // callee copies it into its own cell, so mutating a `var` parameter
            // never reaches the caller and recursion keeps separate frames.
            emit_address(body, frame.ok_or("array cell requires frame")?, cell.offset);
            body.instruction(&WasmInstruction::LocalGet(index as u32));
            body.instruction(&WasmInstruction::I32Const(cell.size as i32));
            body.instruction(&WasmInstruction::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            });
            if matches!(function.locals[local.0 as usize].ty, Type::List(_)) {
                body.instructions().local_get(index as u32);
                list_descriptor::clear(body);
            } else if matches!(function.locals[local.0 as usize].ty, Type::Box(_)) {
                body.instructions().local_get(index as u32);
                box_cell::clear(body);
            } else if heap_locals.contains(local)
                && type_has_string_storage(&program.types, &function.locals[local.0 as usize].ty)
            {
                // The incoming pointer addresses the caller's moved aggregate.
                // Clear every descriptor at its typed location after copying;
                // a fixed offset would overwrite enum tags or payload fields.
                emit_string_storage_cleanup(
                    body,
                    &program.types,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    index as u32,
                    0,
                    cleanup_base,
                    0,
                    None,
                    false,
                )?;
            }
            continue;
        }
        body.instruction(&WasmInstruction::LocalGet(index as u32));
        body.instruction(&WasmInstruction::LocalSet(param_count + local.0));
    }
    body.instruction(&WasmInstruction::I32Const(function.entry.0 as i32));
    body.instruction(&WasmInstruction::LocalSet(pc));
    body.instruction(&WasmInstruction::Loop(BlockType::Empty));
    for (block_id, block) in function.blocks.iter().enumerate() {
        body.instruction(&WasmInstruction::LocalGet(pc));
        body.instruction(&WasmInstruction::I32Const(block_id as i32));
        body.instruction(&WasmInstruction::I32Eq);
        body.instruction(&WasmInstruction::If(BlockType::Empty));
        for instruction in &block.instructions {
            compile_instruction(
                body,
                instruction,
                function,
                param_count,
                scratch64,
                power_count,
                search_scratch,
                cleanup_base,
                indices,
                values,
                &layout,
                frame,
                strings,
                heap_locals,
                &program.types,
                heap_copy_index,
                string_append_index,
                utf8,
                fmt,
                traps,
            )?;
        }
        compile_terminator(
            body,
            &block.terminator.kind,
            function,
            pc,
            param_count,
            frame,
            &layout,
            &program.types,
        )?;
        body.instruction(&WasmInstruction::End);
    }
    body.instruction(&WasmInstruction::Unreachable);
    body.instruction(&WasmInstruction::End);
    body.instruction(&WasmInstruction::Unreachable);
    body.instruction(&WasmInstruction::End);
    Ok(wasm)
}

// Address-taken owners live exclusively in their frame cells. The arithmetic
// helpers use Wasm locals as instruction-scoped snapshots, refreshed on every
// operand use; assignments never update a second persistent owner copy.
fn emit_address(body: &mut WasmFunction, frame: FrameState, offset: u32) {
    body.instruction(&WasmInstruction::LocalGet(frame.base));
    body.instruction(&WasmInstruction::I32Const(offset as i32));
    body.instruction(&WasmInstruction::I32Add);
}

/// Unaligned-safe memory argument: the hint is the weakest, so any struct
/// offset validates.
fn swap_arg(offset: u32, _natural: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

fn memory_arg(kind: Primitive) -> MemArg {
    let (_, align) = storage_layout(kind).expect("validated reference primitive");
    MemArg {
        offset: 0,
        align: align.trailing_zeros(),
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

// Call only inside the branch where offset is below the descriptor length.
fn emit_string_byte(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_string_byte_address(body, function, param_count, source, offset, layout, frame)?;
    emit_load(body, Primitive::U8);
    Ok(())
}

fn emit_string_byte_at_local(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    base: u32,
    offset: u32,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, frame)?;
    string_descriptor::load_address(body);
    if base == u32::MAX {
        body.instruction(&WasmInstruction::I32Const(0));
    } else {
        body.instruction(&WasmInstruction::LocalGet(base));
    }
    body.instruction(&WasmInstruction::LocalGet(offset));
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::I32Add);
    emit_load(body, Primitive::U8);
    Ok(())
}

fn emit_string_byte_address(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, frame)?;
    string_descriptor::load_address(body);
    emit_operand(body, function, param_count, offset, layout, frame)?;
    body.instruction(&WasmInstruction::I32Add);
    Ok(())
}

// Called only after index < len. Return -1 for a continuation byte or a
// width that would run past the logical end.
#[allow(clippy::too_many_arguments)]
fn emit_string_scalar(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    lead: u32,
) -> Result<(), String> {
    emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
    body.instruction(&WasmInstruction::LocalSet(lead));
    // UTF-8 is already validated. Prefix ranges select the scalar width.
    // The 0x80..0xbf range is a continuation byte, never a scalar start.
    let prefixes = [
        (0x80, 1, 0x7f),
        (0xc0, 0, 0),
        (0xe0, 2, 0x1f),
        (0xf0, 3, 0x0f),
        (0xf5, 4, 0x07),
    ];
    for (limit, width, mask) in prefixes {
        body.instruction(&WasmInstruction::LocalGet(lead));
        body.instruction(&WasmInstruction::I32Const(limit));
        body.instruction(&WasmInstruction::I32LtU);
        body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
        match width {
            0 => {
                body.instruction(&WasmInstruction::I32Const(-1));
            }
            1 => {
                body.instruction(&WasmInstruction::LocalGet(lead));
            }
            _ => {
                // index < len ensures subtraction cannot wrap. Checking the
                // remaining width before any tail load bounds all byte offsets.
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
                emit_operand(body, function, param_count, offset, layout, frame)?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(width));
                body.instruction(&WasmInstruction::I32GeU);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                body.instruction(&WasmInstruction::LocalGet(lead));
                body.instruction(&WasmInstruction::I32Const(mask));
                body.instruction(&WasmInstruction::I32And);
                for delta in 1..width {
                    body.instruction(&WasmInstruction::I32Const(6));
                    body.instruction(&WasmInstruction::I32Shl);
                    emit_string_byte_address(
                        body,
                        function,
                        param_count,
                        source,
                        offset,
                        layout,
                        frame,
                    )?;
                    body.instruction(&WasmInstruction::I32Load8U(MemArg {
                        offset: delta as u64,
                        ..memory_arg(Primitive::U8)
                    }));
                    body.instruction(&WasmInstruction::I32Const(0x3f));
                    body.instruction(&WasmInstruction::I32And);
                    body.instruction(&WasmInstruction::I32Or);
                }
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::I32Const(-1));
                body.instruction(&WasmInstruction::End);
            }
        }
        body.instruction(&WasmInstruction::Else);
    }
    body.instruction(&WasmInstruction::I32Const(-1));
    for _ in prefixes {
        body.instruction(&WasmInstruction::End);
    }
    Ok(())
}

fn emit_load(body: &mut WasmFunction, kind: Primitive) {
    // References are created only from live owner cells and never cross the
    // export ABI. Private memory receives only validated typed stores, so Bool
    // cells remain 0/1 and reference addresses need no host-pointer checks.
    let arg = memory_arg(kind);
    body.instruction(&match kind {
        Primitive::Bool | Primitive::U8 => WasmInstruction::I32Load8U(arg),
        Primitive::I8 => WasmInstruction::I32Load8S(arg),
        Primitive::U16 => WasmInstruction::I32Load16U(arg),
        Primitive::I16 => WasmInstruction::I32Load16S(arg),
        Primitive::I32 | Primitive::U32 | Primitive::Char => WasmInstruction::I32Load(arg),
        Primitive::I64 | Primitive::U64 => WasmInstruction::I64Load(arg),
        Primitive::F32 => WasmInstruction::F32Load(arg),
        Primitive::F64 => WasmInstruction::F64Load(arg),
        Primitive::Unit => unreachable!("Unit references rejected"),
    });
}

fn emit_store(body: &mut WasmFunction, kind: Primitive) {
    let arg = memory_arg(kind);
    body.instruction(&match kind {
        Primitive::Bool | Primitive::U8 | Primitive::I8 => WasmInstruction::I32Store8(arg),
        Primitive::U16 | Primitive::I16 => WasmInstruction::I32Store16(arg),
        Primitive::I32 | Primitive::U32 | Primitive::Char => WasmInstruction::I32Store(arg),
        Primitive::I64 | Primitive::U64 => WasmInstruction::I64Store(arg),
        Primitive::F32 => WasmInstruction::F32Store(arg),
        Primitive::F64 => WasmInstruction::F64Store(arg),
        Primitive::Unit => unreachable!("Unit references rejected"),
    });
}

fn reference_primitive(function: &Function, operand: &Operand) -> Result<Primitive, String> {
    match value_type(function, operand)? {
        Type::Reference { inner, .. } => match *inner {
            Type::Primitive(kind) if kind != Primitive::Unit => Ok(kind),
            Type::Reference { .. } => Ok(Primitive::U32),
            _ => Err("unsupported reference pointee".into()),
        },
        _ => Err("expected primitive reference".into()),
    }
}

fn emit_operand(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    operand: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    if let Source::Local(local) = operand.source {
        if let Some(slot) = layout.slots.get(&local.0) {
            emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
            emit_load(body, slot.ty);
            return Ok(());
        }
    }
    if let Some(cell) = array_cell(layout, operand) {
        emit_address(body, frame.ok_or("array cell requires frame")?, cell.offset);
        return Ok(());
    }
    body.instruction(&WasmInstruction::LocalGet(operand_local(
        function,
        param_count,
        operand,
    )?));
    Ok(())
}

fn release_string_local(
    body: &mut WasmFunction,
    local: LocalId,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    heap_copy_index: Option<u32>,
) -> Result<(), String> {
    let cell = array_cell_of(layout, Slot::Local(local.0))?;
    release_string_at(
        body,
        frame.ok_or("String local requires a frame")?,
        cell.offset,
        heap_copy_index,
    )
}

fn release_string_at(
    body: &mut WasmFunction,
    frame: FrameState,
    offset: u32,
    heap_copy_index: Option<u32>,
) -> Result<(), String> {
    let releaser = heap_copy_index.ok_or("missing String release helper")? + 1;
    emit_address(body, frame, offset);
    string_descriptor::load_allocation(body);
    body.instruction(&WasmInstruction::Call(releaser));
    Ok(())
}

/// Release a List owner's elements (type-directed) and then its block.
fn release_list_cell(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    cell: ArrayCell,
    frame: Option<FrameState>,
    cleanup_base: u32,
    heap_copy_index: Option<u32>,
) -> Result<(), String> {
    emit_local_string_storage_cleanup(
        body,
        types,
        structs,
        ty,
        frame.ok_or("List requires a frame")?,
        cell.offset,
        cleanup_base,
        heap_copy_index,
        true,
    )
}

fn max_string_array_depth(types: &[TypeDef], ty: &Type, visited: &mut HashSet<u32>) -> usize {
    match ty {
        Type::Array { element, len } if *len != 0 => {
            1 + max_string_array_depth(types, element, visited)
        }
        Type::List(element) | Type::Box(element) => {
            1 + max_string_array_depth(types, element, visited)
        }
        // A `share List<T>` parameter's `clear` releases elements through it,
        // so the referent sizes the cleanup locals like an owned local does.
        Type::Reference { inner, .. } => max_string_array_depth(types, inner, visited),
        Type::Struct(id) | Type::Enum(id) if visited.insert(id.0) => {
            let depth = match types.get(id.0 as usize).map(|definition| &definition.kind) {
                Some(TypeDefKind::Struct { fields }) => fields
                    .iter()
                    .map(|field| max_string_array_depth(types, &field.ty, visited))
                    .max()
                    .unwrap_or(0),
                Some(TypeDefKind::Enum { variants }) => variants
                    .iter()
                    .flat_map(|variant| &variant.payload)
                    .map(|field| max_string_array_depth(types, field, visited))
                    .max()
                    .unwrap_or(0),
                None => 0,
            };
            visited.remove(&id.0);
            depth
        }
        _ => 0,
    }
}

fn emit_relative_address(body: &mut WasmFunction, base: u32, offset: u32) {
    body.instruction(&WasmInstruction::LocalGet(base));
    if offset != 0 {
        body.instruction(&WasmInstruction::I32Const(offset as i32));
        body.instruction(&WasmInstruction::I32Add);
    }
}

/// Release every initialized element of the List whose descriptor sits at
/// `base_local + offset`. The block itself is released by the caller.
#[allow(clippy::too_many_arguments)]
fn emit_list_elements_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    element: &Type,
    base_local: u32,
    offset: u32,
    scratch_base: u32,
    array_depth: usize,
    heap_copy_index: Option<u32>,
) -> Result<(), String> {
    if !type_has_string_storage(types, element) {
        return Ok(());
    }
    let (stride, _) = aggregate_layout(structs, element)?;
    let index_local = scratch_base + 1 + (array_depth as u32) * 2;
    let child_base = index_local + 1;
    body.instruction(&WasmInstruction::I32Const(0));
    body.instruction(&WasmInstruction::LocalSet(index_local));
    body.instruction(&WasmInstruction::Block(BlockType::Empty));
    body.instruction(&WasmInstruction::Loop(BlockType::Empty));
    body.instruction(&WasmInstruction::LocalGet(index_local));
    emit_relative_address(body, base_local, offset);
    list_descriptor::load_length(body);
    body.instruction(&WasmInstruction::I32GeU);
    body.instruction(&WasmInstruction::BrIf(1));
    emit_relative_address(body, base_local, offset);
    list_descriptor::load_address(body);
    body.instruction(&WasmInstruction::LocalGet(index_local));
    body.instruction(&WasmInstruction::I32Const(stride as i32));
    body.instruction(&WasmInstruction::I32Mul);
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::LocalSet(child_base));
    emit_string_storage_cleanup(
        body,
        types,
        structs,
        element,
        child_base,
        0,
        scratch_base,
        array_depth + 1,
        heap_copy_index,
        true,
    )?;
    body.instruction(&WasmInstruction::LocalGet(index_local));
    body.instruction(&WasmInstruction::I32Const(1));
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::LocalSet(index_local));
    body.instruction(&WasmInstruction::Br(0));
    body.instruction(&WasmInstruction::End);
    body.instruction(&WasmInstruction::End);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_string_storage_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    base_local: u32,
    offset: u32,
    scratch_base: u32,
    array_depth: usize,
    heap_copy_index: Option<u32>,
    release: bool,
) -> Result<(), String> {
    if !type_has_string_storage(types, ty) {
        return Ok(());
    }
    if release && !recursive::work_mode() {
        if let Some(id) = recursive::is_recursive(ty) {
            // A type that reaches itself is released by its own iterative
            // function; work-mode walks (inside that function) stay inline.
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::Call(
                recursive::function_index(id).expect("recursive function index"),
            ));
            return Ok(());
        }
    }
    match ty {
        Type::Box(element)
            if release && recursive::work_mode() && recursive::defers(types, element) =>
        {
            // Deferred: push the block on the worklist of its kind, linking
            // through the block header's free-list word (unused while the block
            // is allocated).
            let head = recursive::head_global(true, element);
            let block = scratch_base + 2 + (array_depth as u32) * 2;
            emit_relative_address(body, base_local, offset);
            box_cell::load_block(body);
            body.instruction(&WasmInstruction::LocalTee(block));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(block));
            body.instruction(&WasmInstruction::GlobalGet(head));
            body.instruction(&WasmInstruction::I32Store(string_heap::header_field(
                string_heap::NEXT_OFFSET,
            )));
            body.instruction(&WasmInstruction::LocalGet(block));
            body.instruction(&WasmInstruction::GlobalSet(head));
            body.instruction(&WasmInstruction::End);
        }
        Type::Box(element) => {
            if release {
                // Release the content, then the block; an empty (moved-out)
                // box owns nothing.
                let block = scratch_base + 2 + (array_depth as u32) * 2;
                emit_relative_address(body, base_local, offset);
                box_cell::load_block(body);
                body.instruction(&WasmInstruction::LocalTee(block));
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                if type_has_string_storage(types, element) {
                    body.instruction(&WasmInstruction::LocalGet(block));
                    body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::LocalSet(block));
                    emit_string_storage_cleanup(
                        body,
                        types,
                        structs,
                        element,
                        block,
                        0,
                        scratch_base,
                        array_depth + 1,
                        heap_copy_index,
                        true,
                    )?;
                    emit_relative_address(body, base_local, offset);
                    box_cell::load_block(body);
                } else {
                    body.instruction(&WasmInstruction::LocalGet(block));
                }
                if let Some(releaser) = heap_copy_index {
                    body.instruction(&WasmInstruction::Call(releaser + 1));
                } else {
                    body.instruction(&WasmInstruction::Drop);
                }
                body.instruction(&WasmInstruction::End);
            } else {
                // A moved-from cell must look empty to a later visit.
                emit_relative_address(body, base_local, offset);
                box_cell::clear(body);
            }
        }
        Type::List(element)
            if release && recursive::work_mode() && recursive::defers(types, element) =>
        {
            // Deferred: push the descriptor on the worklist of its kind.
            let head = recursive::head_global(false, element);
            emit_relative_address(body, base_local, offset);
            list_descriptor::load_allocation(body);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::GlobalGet(head));
            list_descriptor::store_address(body);
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::GlobalSet(head));
            body.instruction(&WasmInstruction::End);
        }
        Type::List(element) => {
            if release {
                emit_list_elements_cleanup(
                    body,
                    types,
                    structs,
                    element,
                    base_local,
                    offset,
                    scratch_base,
                    array_depth,
                    heap_copy_index,
                )?;
                if let Some(releaser) = heap_copy_index {
                    emit_relative_address(body, base_local, offset);
                    list_descriptor::load_allocation(body);
                    body.instruction(&WasmInstruction::Call(releaser + 1));
                }
            }
            if !release {
                // A moved-from descriptor must look empty to a later visit. A
                // released one is dead: its owner ends or is overwritten next.
                emit_relative_address(body, base_local, offset);
                list_descriptor::clear(body);
            }
        }
        Type::String => {
            if release {
                if let Some(releaser) = heap_copy_index {
                    emit_relative_address(body, base_local, offset);
                    string_descriptor::load_allocation(body);
                    body.instruction(&WasmInstruction::Call(releaser + 1));
                }
            }
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::I32Const(0));
            string_descriptor::store_allocation(body);
        }
        Type::Array { element, len } => {
            if *len == 0 {
                return Ok(());
            }
            let (stride, _) = type_layout(&|id| structs.get(id as usize), element)?;
            let index_local = scratch_base + 1 + (array_depth as u32) * 2;
            let child_base = index_local + 1;
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(index_local));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(*len as i32));
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(stride as i32));
            body.instruction(&WasmInstruction::I32Mul);
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(child_base));
            emit_string_storage_cleanup(
                body,
                types,
                structs,
                element,
                child_base,
                0,
                scratch_base,
                array_depth + 1,
                heap_copy_index,
                release,
            )?;
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(index_local));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
        }
        Type::Struct(id) => {
            let definition = types
                .get(id.0 as usize)
                .ok_or("struct type is out of range")?;
            let TypeDefKind::Struct { fields } = &definition.kind else {
                return Err("struct cleanup refers to an enum type".into());
            };
            let layout = structs
                .get(id.0 as usize)
                .ok_or("struct type is out of range")?;
            for (field, field_offset) in fields.iter().zip(&layout.offsets) {
                emit_string_storage_cleanup(
                    body,
                    types,
                    structs,
                    &field.ty,
                    base_local,
                    offset
                        .checked_add(*field_offset)
                        .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    scratch_base,
                    array_depth,
                    heap_copy_index,
                    release,
                )?;
            }
        }
        Type::Enum(id) => {
            let definition = types
                .get(id.0 as usize)
                .ok_or("enum type is out of range")?;
            let TypeDefKind::Enum { variants } = &definition.kind else {
                return Err("enum cleanup refers to a struct type".into());
            };
            let layout = structs
                .get(id.0 as usize)
                .ok_or("enum type is out of range")?;
            let enum_layout = layout.enum_layout.as_ref().ok_or("missing enum layout")?;
            for (variant_index, variant) in variants.iter().enumerate() {
                if !enum_layout
                    .string_variants
                    .get(variant_index)
                    .copied()
                    .unwrap_or(false)
                {
                    continue;
                }
                emit_relative_address(body, base_local, offset);
                match enum_layout.tag_size {
                    1 => emit_load(body, Primitive::U8),
                    2 => emit_load(body, Primitive::U16),
                    _ => emit_load(body, Primitive::U32),
                }
                body.instruction(&WasmInstruction::I32Const(variant_index as i32));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                let payload_layout = enum_layout
                    .variants
                    .get(variant_index)
                    .ok_or("missing enum variant layout")?;
                for (field, field_offset) in variant.payload.iter().zip(&payload_layout.offsets) {
                    emit_string_storage_cleanup(
                        body,
                        types,
                        structs,
                        field,
                        base_local,
                        offset
                            .checked_add(*field_offset)
                            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                        scratch_base,
                        array_depth,
                        heap_copy_index,
                        release,
                    )?;
                }
                body.instruction(&WasmInstruction::End);
            }
        }
        _ => {}
    }
    Ok(())
}

fn emit_local_string_storage_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    frame: FrameState,
    cell_offset: u32,
    cleanup_base: u32,
    heap_copy_index: Option<u32>,
    release: bool,
) -> Result<(), String> {
    emit_address(body, frame, cell_offset);
    body.instruction(&WasmInstruction::LocalSet(cleanup_base));
    emit_string_storage_cleanup(
        body,
        types,
        structs,
        ty,
        cleanup_base,
        0,
        cleanup_base,
        0,
        heap_copy_index,
        release,
    )
}

fn clear_moved_heap_source(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    operand: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    types: &[TypeDef],
    cleanup_base: u32,
    heap_locals: &HashSet<LocalId>,
) -> Result<(), String> {
    let owner = match operand.source {
        Source::Local(local) => Some((local, *operand)),
        Source::Value(value) => function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| instruction.output == Some(value))
            .and_then(|instruction| match &instruction.kind {
                InstructionKind::Capture(Operand {
                    source: Source::Local(local),
                    mode: UseMode::Consume,
                    ..
                }) => Some((
                    *local,
                    Operand {
                        source: Source::Local(*local),
                        mode: UseMode::Consume,
                        span: operand.span,
                    },
                )),
                _ => None,
            }),
        Source::Function(_) => None,
    };
    if let Some((source, owner_operand)) = owner {
        if matches!(function.locals[source.0 as usize].ty, Type::List(_)) {
            emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
            list_descriptor::clear(body);
        } else if matches!(function.locals[source.0 as usize].ty, Type::Box(_)) {
            emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
            box_cell::clear(body);
        } else if heap_locals.contains(&source) {
            if type_has_string_storage(types, &function.locals[source.0 as usize].ty) {
                let cell = array_cell_of(layout, Slot::Local(source.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    types,
                    &layout.structs,
                    &function.locals[source.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    None,
                    false,
                )?;
            } else {
                emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
                body.instructions().i32_const(0);
                string_descriptor::store_allocation(body);
            }
        }
    }
    Ok(())
}

fn refresh_operand(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    operand: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    if let Source::Local(local) = operand.source {
        if layout.slots.contains_key(&local.0) {
            emit_operand(body, function, param_count, operand, layout, frame)?;
            body.instruction(&WasmInstruction::LocalSet(param_count + local.0));
        }
    }
    Ok(())
}

fn value_local(function: &Function, param_count: u32, value: memobits_ir::ValueId) -> u32 {
    param_count + function.locals.len() as u32 + value.0
}

fn operand_local(function: &Function, param_count: u32, operand: &Operand) -> Result<u32, String> {
    match operand.source {
        Source::Local(local) => Ok(param_count + local.0),
        Source::Value(value) => Ok(value_local(function, param_count, value)),
        Source::Function(_) => {
            Err("function operands are only supported as direct call targets".into())
        }
    }
}

fn value_type(function: &Function, operand: &Operand) -> Result<Type, String> {
    match operand.source {
        Source::Local(local) => Ok(function.locals[local.0 as usize].ty.clone()),
        Source::Value(value) => Ok(function.values[value.0 as usize].clone()),
        Source::Function(_) => Err("function references have no scalar value type".into()),
    }
}

fn guard_parameter(
    body: &mut WasmFunction,
    site: Site,
    parameter: u32,
    ty: &Type,
) -> Result<(), String> {
    let Type::Primitive(kind) = ty else {
        if supported_type(ty) {
            return Ok(());
        }
        return Err("function-valued parameters are unsupported".into());
    };
    let get = |body: &mut WasmFunction| {
        body.instruction(&WasmInstruction::LocalGet(parameter));
    };
    match kind {
        Primitive::Unit | Primitive::Bool => {
            get(body);
            if *kind == Primitive::Unit {
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::I32Eqz);
            } else {
                body.instruction(&WasmInstruction::I32Const(1));
                body.instruction(&WasmInstruction::I32GtU);
            }
            trap_if(body, site, TrapReason::ArgumentRange);
        }
        Primitive::I8 | Primitive::I16 => {
            let (min, max) = if *kind == Primitive::I8 {
                (i8::MIN as i32, i8::MAX as i32)
            } else {
                (i16::MIN as i32, i16::MAX as i32)
            };
            get(body);
            body.instruction(&WasmInstruction::I32Const(min));
            body.instruction(&WasmInstruction::I32LtS);
            trap_if(body, site, TrapReason::ArgumentRange);
            get(body);
            body.instruction(&WasmInstruction::I32Const(max));
            body.instruction(&WasmInstruction::I32GtS);
            trap_if(body, site, TrapReason::ArgumentRange);
        }
        Primitive::U8 | Primitive::U16 => {
            let max = if *kind == Primitive::U8 {
                u8::MAX as i32
            } else {
                u16::MAX as i32
            };
            get(body);
            body.instruction(&WasmInstruction::I32Const(max));
            body.instruction(&WasmInstruction::I32GtU);
            trap_if(body, site, TrapReason::ArgumentRange);
        }
        _ => {}
    }
    Ok(())
}

fn arithmetic_reason(op: BinaryOp) -> TrapReason {
    match op {
        BinaryOp::Add => TrapReason::Add,
        BinaryOp::Subtract => TrapReason::Subtract,
        _ => TrapReason::Multiply,
    }
}

/// Trap when the condition on the stack is true, recording why and where.
fn trap_if(body: &mut WasmFunction, site: Site, reason: TrapReason) {
    body.instruction(&WasmInstruction::If(BlockType::Empty));
    site.record(body, reason);
    body.instruction(&WasmInstruction::Unreachable);
    body.instruction(&WasmInstruction::End);
}

fn emit_unary(
    body: &mut WasmFunction,
    op: UnaryOp,
    input: u32,
    ty: &Type,
    output: u32,
    site: Site,
) -> Result<(), String> {
    match (op, ty) {
        (UnaryOp::Plus, Type::Primitive(_)) => {
            body.instruction(&WasmInstruction::LocalGet(input));
        }
        (UnaryOp::Not, Type::Primitive(Primitive::Bool)) => {
            body.instruction(&WasmInstruction::LocalGet(input));
            body.instruction(&WasmInstruction::I32Eqz);
        }
        (UnaryOp::Complement, Type::Primitive(kind)) => {
            numerics::emit_complement(body, input, *kind)?;
        }
        (UnaryOp::Absolute, Type::Primitive(kind)) => {
            let (minimum, wide) = match kind {
                Primitive::I8 => (i8::MIN as i64, false),
                Primitive::I16 => (i16::MIN as i64, false),
                Primitive::I32 => (i32::MIN as i64, false),
                Primitive::I64 => (i64::MIN, true),
                _ => return Err("absolute value requires a signed integer".into()),
            };
            body.instruction(&WasmInstruction::LocalGet(input));
            if wide {
                body.instruction(&WasmInstruction::I64Const(minimum));
            } else {
                body.instruction(&WasmInstruction::I32Const(minimum as i32));
            }
            body.instruction(if wide {
                &WasmInstruction::I64Eq
            } else {
                &WasmInstruction::I32Eq
            });
            trap_if(body, site, TrapReason::Negate);
            body.instruction(&WasmInstruction::LocalGet(input));
            if wide {
                body.instruction(&WasmInstruction::I64Const(0));
            } else {
                body.instruction(&WasmInstruction::I32Const(0));
            }
            body.instruction(if wide {
                &WasmInstruction::I64LtS
            } else {
                &WasmInstruction::I32LtS
            });
            if wide {
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I64)));
            } else {
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            }
            if wide {
                body.instruction(&WasmInstruction::I64Const(0));
            } else {
                body.instruction(&WasmInstruction::I32Const(0));
            }
            body.instruction(&WasmInstruction::LocalGet(input));
            body.instruction(if wide {
                &WasmInstruction::I64Sub
            } else {
                &WasmInstruction::I32Sub
            });
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::LocalGet(input));
            body.instruction(&WasmInstruction::End);
        }
        (
            UnaryOp::CountOnes
            | UnaryOp::CountZeros
            | UnaryOp::LeadingZeros
            | UnaryOp::TrailingZeros
            | UnaryOp::LeadingOnes
            | UnaryOp::TrailingOnes,
            Type::Primitive(kind),
        ) => {
            emit_integer_bit_count(body, op, input, *kind)?;
        }
        (UnaryOp::Negate, Type::Primitive(Primitive::F32)) => {
            body.instruction(&WasmInstruction::LocalGet(input));
            body.instruction(&WasmInstruction::F32Neg);
        }
        (UnaryOp::Negate, Type::Primitive(Primitive::F64)) => {
            body.instruction(&WasmInstruction::LocalGet(input));
            body.instruction(&WasmInstruction::F64Neg);
        }
        (UnaryOp::Negate, Type::Primitive(kind)) => {
            let (min, is_i64) = match kind {
                Primitive::I8 => (i8::MIN as i64, false),
                Primitive::I16 => (i16::MIN as i64, false),
                Primitive::I32 => (i32::MIN as i64, false),
                Primitive::I64 => (i64::MIN, true),
                _ => return Err("integer negation requires a signed integer".into()),
            };
            body.instruction(&WasmInstruction::LocalGet(input));
            if is_i64 {
                body.instruction(&WasmInstruction::I64Const(min));
                body.instruction(&WasmInstruction::I64Eq);
            } else {
                body.instruction(&WasmInstruction::I32Const(min as i32));
                body.instruction(&WasmInstruction::I32Eq);
            }
            trap_if(body, site, TrapReason::Negate);
            if is_i64 {
                body.instruction(&WasmInstruction::I64Const(0));
                body.instruction(&WasmInstruction::LocalGet(input));
                body.instruction(&WasmInstruction::I64Sub);
            } else {
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::LocalGet(input));
                body.instruction(&WasmInstruction::I32Sub);
            }
        }
        _ => return Err("unary operation and primitive type are incompatible".into()),
    };
    body.instruction(&WasmInstruction::LocalSet(output));
    Ok(())
}

fn emit_bit_pattern(
    body: &mut WasmFunction,
    input: u32,
    kind: Primitive,
    invert: bool,
) -> Result<(), String> {
    let bits = integer_bit_width(kind)?;
    body.instruction(&WasmInstruction::LocalGet(input));
    if bits < 32 {
        let mask = (1u32 << bits) - 1;
        body.instruction(&WasmInstruction::I32Const(mask as i32));
        body.instruction(&WasmInstruction::I32And);
        if invert {
            body.instruction(&WasmInstruction::I32Const(mask as i32));
            body.instruction(&WasmInstruction::I32Xor);
        }
    } else if invert {
        if bits == 64 {
            body.instruction(&WasmInstruction::I64Const(-1));
            body.instruction(&WasmInstruction::I64Xor);
        } else {
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::I32Xor);
        }
    }
    Ok(())
}

fn emit_integer_bit_count(
    body: &mut WasmFunction,
    op: UnaryOp,
    input: u32,
    primitive: Primitive,
) -> Result<(), String> {
    let bits = integer_bit_width(primitive)?;
    let inverted = matches!(op, UnaryOp::LeadingOnes | UnaryOp::TrailingOnes);
    if op == UnaryOp::CountZeros {
        body.instruction(&WasmInstruction::I32Const(bits as i32));
        emit_bit_pattern(body, input, primitive, false)?;
        if bits == 64 {
            body.instruction(&WasmInstruction::I64Popcnt);
            body.instruction(&WasmInstruction::I32WrapI64);
        } else {
            body.instruction(&WasmInstruction::I32Popcnt);
        }
        body.instruction(&WasmInstruction::I32Sub);
    } else if op == UnaryOp::CountOnes {
        emit_bit_pattern(body, input, primitive, false)?;
        if bits == 64 {
            body.instruction(&WasmInstruction::I64Popcnt);
            body.instruction(&WasmInstruction::I32WrapI64);
        } else {
            body.instruction(&WasmInstruction::I32Popcnt);
        }
    } else if matches!(op, UnaryOp::LeadingZeros | UnaryOp::LeadingOnes) {
        emit_bit_pattern(body, input, primitive, inverted)?;
        if bits == 64 {
            body.instruction(&WasmInstruction::I64Clz);
            body.instruction(&WasmInstruction::I32WrapI64);
        } else {
            body.instruction(&WasmInstruction::I32Clz);
            if bits < 32 {
                body.instruction(&WasmInstruction::I32Const((32 - bits) as i32));
                body.instruction(&WasmInstruction::I32Sub);
            }
        }
    } else if bits < 32 {
        emit_bit_pattern(body, input, primitive, inverted)?;
        body.instruction(&WasmInstruction::I32Eqz);
        body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
        body.instruction(&WasmInstruction::I32Const(bits as i32));
        body.instruction(&WasmInstruction::Else);
        emit_bit_pattern(body, input, primitive, inverted)?;
        body.instruction(&WasmInstruction::I32Ctz);
        body.instruction(&WasmInstruction::End);
    } else {
        emit_bit_pattern(body, input, primitive, inverted)?;
        if bits == 64 {
            body.instruction(&WasmInstruction::I64Ctz);
            body.instruction(&WasmInstruction::I32WrapI64);
        } else {
            body.instruction(&WasmInstruction::I32Ctz);
        }
    }
    Ok(())
}

fn integer_bit_width(primitive: Primitive) -> Result<u32, String> {
    match primitive {
        Primitive::I8 | Primitive::U8 => Ok(8),
        Primitive::I16 | Primitive::U16 => Ok(16),
        Primitive::I32 | Primitive::U32 => Ok(32),
        Primitive::I64 | Primitive::U64 => Ok(64),
        _ => Err("bit counts require an integer type".into()),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_binary(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    ty: &Type,
    output: u32,
    scratch64: u32,
    power_count: u32,
    site: Site,
) -> Result<(), String> {
    if numerics::handles(op) {
        let Type::Primitive(kind) = ty else {
            return Err("integer operations require primitive operands".into());
        };
        return numerics::emit(
            body,
            op,
            left,
            right,
            *kind,
            output,
            scratch64,
            power_count,
            site,
        );
    }
    if matches!(
        op,
        BinaryOp::Equal
            | BinaryOp::NotEqual
            | BinaryOp::Less
            | BinaryOp::LessEqual
            | BinaryOp::Greater
            | BinaryOp::GreaterEqual
    ) {
        emit_compare(body, op, left, right, ty)?;
        body.instruction(&WasmInstruction::LocalSet(output));
        return Ok(());
    }
    let Type::Primitive(kind) = ty else {
        return Err("binary arithmetic requires primitive operands".into());
    };
    match kind {
        Primitive::Bool if matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) => {
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(&WasmInstruction::LocalGet(right));
            body.instruction(if op == BinaryOp::Equal {
                &WasmInstruction::I32Eq
            } else {
                &WasmInstruction::I32Ne
            });
        }
        Primitive::Char if matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) => {
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(&WasmInstruction::LocalGet(right));
            body.instruction(if op == BinaryOp::Equal {
                &WasmInstruction::I32Eq
            } else {
                &WasmInstruction::I32Ne
            });
        }
        Primitive::F32 | Primitive::F64 => {
            if op == BinaryOp::Remainder {
                return Err("floating-point remainder is unsupported".into());
            }
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(&WasmInstruction::LocalGet(right));
            let instruction = match (kind, op) {
                (Primitive::F32, BinaryOp::Add) => WasmInstruction::F32Add,
                (Primitive::F32, BinaryOp::Subtract) => WasmInstruction::F32Sub,
                (Primitive::F32, BinaryOp::Multiply) => WasmInstruction::F32Mul,
                (Primitive::F32, BinaryOp::Divide) => WasmInstruction::F32Div,
                (Primitive::F64, BinaryOp::Add) => WasmInstruction::F64Add,
                (Primitive::F64, BinaryOp::Subtract) => WasmInstruction::F64Sub,
                (Primitive::F64, BinaryOp::Multiply) => WasmInstruction::F64Mul,
                (Primitive::F64, BinaryOp::Divide) => WasmInstruction::F64Div,
                _ => return Err("unsupported floating-point operation".into()),
            };
            body.instruction(&instruction);
        }
        Primitive::I8
        | Primitive::I16
        | Primitive::I32
        | Primitive::U8
        | Primitive::U16
        | Primitive::U32 => {
            return emit_narrow_integer(body, op, left, right, *kind, output, scratch64, site);
        }
        Primitive::I64 | Primitive::U64 => {
            return emit_wide_integer(body, op, left, right, *kind, output, site);
        }
        Primitive::Unit => return Err("Unit does not support binary operations".into()),
        Primitive::Bool => return Err("Bool supports equality comparisons only".into()),
        Primitive::Char => return Err("Char supports equality comparisons only".into()),
    }
    body.instruction(&WasmInstruction::LocalSet(output));
    Ok(())
}

fn primitive_eq(kind: Primitive) -> WasmInstruction<'static> {
    match kind {
        Primitive::I64 | Primitive::U64 => WasmInstruction::I64Eq,
        Primitive::F32 => WasmInstruction::F32Eq,
        Primitive::F64 => WasmInstruction::F64Eq,
        _ => WasmInstruction::I32Eq,
    }
}

fn emit_compare(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    ty: &Type,
) -> Result<(), String> {
    let Type::Primitive(kind) = ty else {
        return Err("comparison requires primitive operands".into());
    };
    if *kind == Primitive::Char && !matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) {
        return Err("Char supports equality comparisons only".into());
    }
    body.instruction(&WasmInstruction::LocalGet(left));
    body.instruction(&WasmInstruction::LocalGet(right));
    let signed = matches!(
        kind,
        Primitive::I8 | Primitive::I16 | Primitive::I32 | Primitive::I64
    );
    let instruction = match (kind, op) {
        (Primitive::F32, BinaryOp::NotEqual) => WasmInstruction::F32Ne,
        (Primitive::F32, BinaryOp::Less) => WasmInstruction::F32Lt,
        (Primitive::F32, BinaryOp::LessEqual) => WasmInstruction::F32Le,
        (Primitive::F32, BinaryOp::Greater) => WasmInstruction::F32Gt,
        (Primitive::F32, BinaryOp::GreaterEqual) => WasmInstruction::F32Ge,
        (Primitive::F64, BinaryOp::NotEqual) => WasmInstruction::F64Ne,
        (Primitive::F64, BinaryOp::Less) => WasmInstruction::F64Lt,
        (Primitive::F64, BinaryOp::LessEqual) => WasmInstruction::F64Le,
        (Primitive::F64, BinaryOp::Greater) => WasmInstruction::F64Gt,
        (Primitive::F64, BinaryOp::GreaterEqual) => WasmInstruction::F64Ge,
        (Primitive::Bool | Primitive::Unit, BinaryOp::NotEqual) => WasmInstruction::I32Ne,
        (_, BinaryOp::Equal) => primitive_eq(*kind),
        (_, BinaryOp::NotEqual) => {
            if matches!(kind, Primitive::I64 | Primitive::U64) {
                WasmInstruction::I64Ne
            } else {
                WasmInstruction::I32Ne
            }
        }
        (_, BinaryOp::Less) => int_compare(
            *kind,
            signed,
            WasmInstruction::I32LtS,
            WasmInstruction::I32LtU,
            WasmInstruction::I64LtS,
            WasmInstruction::I64LtU,
        ),
        (_, BinaryOp::LessEqual) => int_compare(
            *kind,
            signed,
            WasmInstruction::I32LeS,
            WasmInstruction::I32LeU,
            WasmInstruction::I64LeS,
            WasmInstruction::I64LeU,
        ),
        (_, BinaryOp::Greater) => int_compare(
            *kind,
            signed,
            WasmInstruction::I32GtS,
            WasmInstruction::I32GtU,
            WasmInstruction::I64GtS,
            WasmInstruction::I64GtU,
        ),
        (_, BinaryOp::GreaterEqual) => int_compare(
            *kind,
            signed,
            WasmInstruction::I32GeS,
            WasmInstruction::I32GeU,
            WasmInstruction::I64GeS,
            WasmInstruction::I64GeU,
        ),
        _ => return Err("unsupported comparison".into()),
    };
    body.instruction(&instruction);
    Ok(())
}

fn int_compare(
    kind: Primitive,
    signed: bool,
    i32_signed: WasmInstruction<'static>,
    i32_unsigned: WasmInstruction<'static>,
    i64_signed: WasmInstruction<'static>,
    i64_unsigned: WasmInstruction<'static>,
) -> WasmInstruction<'static> {
    if matches!(kind, Primitive::I64 | Primitive::U64) {
        if signed {
            i64_signed
        } else {
            i64_unsigned
        }
    } else if signed {
        i32_signed
    } else {
        i32_unsigned
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_narrow_integer(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    kind: Primitive,
    output: u32,
    scratch: u32,
    site: Site,
) -> Result<(), String> {
    if matches!(op, BinaryOp::Divide | BinaryOp::Remainder) {
        if matches!(kind, Primitive::I8 | Primitive::I16) && op == BinaryOp::Divide {
            let min = if kind == Primitive::I8 {
                i8::MIN as i32
            } else {
                i16::MIN as i32
            };
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(&WasmInstruction::I32Const(min));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::LocalGet(right));
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::I32And);
            trap_if(body, site, TrapReason::DivisionOverflow);
        }
        site.record(
            body,
            if op == BinaryOp::Divide {
                TrapReason::Division
            } else {
                TrapReason::Remainder
            },
        );
        body.instruction(&WasmInstruction::LocalGet(left));
        body.instruction(&WasmInstruction::LocalGet(right));
        let unsigned = matches!(kind, Primitive::U8 | Primitive::U16 | Primitive::U32);
        body.instruction(match (op, unsigned) {
            (BinaryOp::Divide, true) => &WasmInstruction::I32DivU,
            (BinaryOp::Divide, false) => &WasmInstruction::I32DivS,
            (BinaryOp::Remainder, true) => &WasmInstruction::I32RemU,
            (BinaryOp::Remainder, false) => &WasmInstruction::I32RemS,
            _ => unreachable!(),
        });
        body.instruction(&WasmInstruction::LocalSet(output));
        return Ok(());
    }

    let signed = matches!(kind, Primitive::I8 | Primitive::I16 | Primitive::I32);
    body.instruction(&WasmInstruction::LocalGet(left));
    body.instruction(if signed {
        &WasmInstruction::I64ExtendI32S
    } else {
        &WasmInstruction::I64ExtendI32U
    });
    body.instruction(&WasmInstruction::LocalGet(right));
    body.instruction(if signed {
        &WasmInstruction::I64ExtendI32S
    } else {
        &WasmInstruction::I64ExtendI32U
    });
    body.instruction(match op {
        BinaryOp::Add => &WasmInstruction::I64Add,
        BinaryOp::Subtract => &WasmInstruction::I64Sub,
        BinaryOp::Multiply => &WasmInstruction::I64Mul,
        _ => return Err("unsupported narrow integer operation".into()),
    });
    body.instruction(&WasmInstruction::LocalSet(scratch));

    let (min, max) = match kind {
        Primitive::I8 => (Some(i8::MIN as i64), Some(i8::MAX as i64)),
        Primitive::I16 => (Some(i16::MIN as i64), Some(i16::MAX as i64)),
        Primitive::I32 => (Some(i32::MIN as i64), Some(i32::MAX as i64)),
        Primitive::U8 => (None, Some(u8::MAX as i64)),
        Primitive::U16 => (None, Some(u16::MAX as i64)),
        Primitive::U32 => (None, Some(u32::MAX as i64)),
        _ => return Err("non-narrow type reached narrow integer emission".into()),
    };
    if let Some(min) = min {
        body.instruction(&WasmInstruction::LocalGet(scratch));
        body.instruction(&WasmInstruction::I64Const(min));
        body.instruction(&WasmInstruction::I64LtS);
        trap_if(body, site, arithmetic_reason(op));
    }
    if let Some(max) = max {
        body.instruction(&WasmInstruction::LocalGet(scratch));
        body.instruction(&WasmInstruction::I64Const(max));
        body.instruction(if signed {
            &WasmInstruction::I64GtS
        } else {
            &WasmInstruction::I64GtU
        });
        trap_if(body, site, arithmetic_reason(op));
    }
    body.instruction(&WasmInstruction::LocalGet(scratch));
    body.instruction(&WasmInstruction::I32WrapI64);
    body.instruction(&WasmInstruction::LocalSet(output));
    Ok(())
}

fn emit_wide_integer(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    kind: Primitive,
    output: u32,
    site: Site,
) -> Result<(), String> {
    let signed = kind == Primitive::I64;
    if matches!(op, BinaryOp::Divide | BinaryOp::Remainder) {
        // The native division traps by itself; note why and where first.
        site.record(
            body,
            if op == BinaryOp::Divide {
                TrapReason::Division
            } else {
                TrapReason::Remainder
            },
        );
    }
    body.instruction(&WasmInstruction::LocalGet(left));
    body.instruction(&WasmInstruction::LocalGet(right));
    match op {
        BinaryOp::Add => {
            body.instruction(&WasmInstruction::I64Add);
            body.instruction(&WasmInstruction::LocalSet(output));
            if signed {
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I64Xor);
                body.instruction(&WasmInstruction::LocalGet(right));
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I64Xor);
                body.instruction(&WasmInstruction::I64And);
                body.instruction(&WasmInstruction::I64Const(0));
                body.instruction(&WasmInstruction::I64LtS);
            } else {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::I64LtU);
            }
            trap_if(body, site, TrapReason::Add);
        }
        BinaryOp::Subtract => {
            body.instruction(&WasmInstruction::I64Sub);
            body.instruction(&WasmInstruction::LocalSet(output));
            if signed {
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::LocalGet(right));
                body.instruction(&WasmInstruction::I64Xor);
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I64Xor);
                body.instruction(&WasmInstruction::I64And);
                body.instruction(&WasmInstruction::I64Const(0));
                body.instruction(&WasmInstruction::I64LtS);
            } else {
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::LocalGet(right));
                body.instruction(&WasmInstruction::I64LtU);
            }
            trap_if(body, site, TrapReason::Subtract);
        }
        BinaryOp::Multiply => {
            body.instruction(&WasmInstruction::I64Mul);
            body.instruction(&WasmInstruction::LocalSet(output));
            if signed {
                // The quotient check is safe after excluding the one pair that
                // could itself trap during the check (MIN * -1).
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::I64Const(i64::MIN));
                body.instruction(&WasmInstruction::I64Eq);
                body.instruction(&WasmInstruction::LocalGet(right));
                body.instruction(&WasmInstruction::I64Const(-1));
                body.instruction(&WasmInstruction::I64Eq);
                body.instruction(&WasmInstruction::I32And);
                body.instruction(&WasmInstruction::LocalGet(right));
                body.instruction(&WasmInstruction::I64Const(i64::MIN));
                body.instruction(&WasmInstruction::I64Eq);
                body.instruction(&WasmInstruction::LocalGet(left));
                body.instruction(&WasmInstruction::I64Const(-1));
                body.instruction(&WasmInstruction::I64Eq);
                body.instruction(&WasmInstruction::I32And);
                body.instruction(&WasmInstruction::I32Or);
                trap_if(body, site, TrapReason::Multiply);
            }
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(&WasmInstruction::I64Eqz);
            body.instruction(&WasmInstruction::I32Eqz);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::LocalGet(left));
            body.instruction(if signed {
                &WasmInstruction::I64DivS
            } else {
                &WasmInstruction::I64DivU
            });
            body.instruction(&WasmInstruction::LocalGet(right));
            body.instruction(&WasmInstruction::I64Ne);
            trap_if(body, site, TrapReason::Multiply);
            body.instruction(&WasmInstruction::End);
        }
        BinaryOp::Divide | BinaryOp::Remainder => {
            body.instruction(match (op, signed) {
                (BinaryOp::Divide, true) => &WasmInstruction::I64DivS,
                (BinaryOp::Divide, false) => &WasmInstruction::I64DivU,
                (BinaryOp::Remainder, true) => &WasmInstruction::I64RemS,
                (BinaryOp::Remainder, false) => &WasmInstruction::I64RemU,
                _ => unreachable!(),
            });
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        _ => return Err("unsupported wide integer operation".into()),
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compile_instruction(
    body: &mut wasm_encoder::Function,
    instruction: &Instruction,
    function: &Function,
    param_count: u32,
    scratch64: u32,
    power_count: u32,
    search_scratch: u32,
    cleanup_base: u32,
    indices: &BTreeMap<u32, u32>,
    values: &FunctionValues,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    strings: &BTreeMap<&str, u32>,
    heap_locals: &HashSet<LocalId>,
    type_definitions: &[TypeDef],
    heap_copy_index: Option<u32>,
    string_append_index: Option<u32>,
    utf8: Option<(u32, &Program)>,
    fmt: Option<u32>,
    traps: &mut Traps,
) -> Result<(), String> {
    let output = instruction
        .output
        .map(|id| value_local(function, param_count, id));
    match &instruction.kind {
        InstructionKind::Assert { condition } => {
            refresh_operand(body, function, param_count, condition, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(operand_local(
                function,
                param_count,
                condition,
            )?));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::AssertionFailed,
            );
        }
        InstructionKind::DropLocal { value } => {
            let Source::Local(local) = value.source else {
                return Err("drop requires a local".into());
            };
            if matches!(
                function.locals[local.0 as usize].ty,
                Type::List(_) | Type::Box(_)
            ) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                release_list_cell(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    cell,
                    frame,
                    cleanup_base,
                    heap_copy_index,
                )?;
            } else if heap_locals.contains(&local) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    heap_copy_index,
                    true,
                )?;
            }
            // Lexical cleanup and reassignment still visit the slot.
            clear_moved_heap_source(
                body,
                function,
                param_count,
                value,
                layout,
                frame,
                type_definitions,
                cleanup_base,
                heap_locals,
            )?;
        }
        InstructionKind::EndStructLocal { local } => {
            if heap_locals.contains(local) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    heap_copy_index,
                    true,
                )?;
            }
        }
        InstructionKind::EndStringLocal { local } => {
            if heap_locals.contains(local) {
                release_string_local(body, *local, layout, frame, heap_copy_index)?;
            }
        }
        InstructionKind::InitInterpolatedString { target, parts } => {
            interpolation::emit(
                body,
                instruction,
                function,
                param_count,
                scratch64,
                cleanup_base,
                layout,
                frame,
                strings,
                heap_copy_index,
                fmt,
                traps,
                *target,
                parts,
            )?;
        }
        InstructionKind::StringEquals { strings } => {
            // Equal lengths, then every byte in turn. The output local doubles
            // as the byte index; the block yields the final `bool`.
            let output = output.ok_or("string equality lacks an output")?;
            let [left, right] = strings;
            let load_length = |body: &mut WasmFunction, source: &Operand| {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
                Ok::<(), String>(())
            };
            let byte = |body: &mut WasmFunction, source: &Operand| {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_address(body);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Add);
                emit_load(body, Primitive::U8);
                Ok::<(), String>(())
            };
            body.instruction(&WasmInstruction::Block(BlockType::Result(ValType::I32)));
            body.instruction(&WasmInstruction::I32Const(0));
            load_length(body, left)?;
            load_length(body, right)?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::BrIf(0));
            body.instruction(&WasmInstruction::Drop);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(output));
            load_length(body, left)?;
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            byte(body, left)?;
            byte(body, right)?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::Br(3));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::InitConcatString { target, strings } => {
            for source in strings {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_address(body);
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
            }
            let cell = array_cell_of(layout, Slot::Local(target.0))?;
            emit_address(
                body,
                frame.ok_or("concat local requires a frame")?,
                cell.offset,
            );
            body.instruction(&WasmInstruction::Call(
                heap_copy_index.ok_or("missing String allocation helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::AppendString { owner, suffix } => {
            emit_operand(body, function, param_count, owner, layout, frame)?;
            emit_operand(body, function, param_count, suffix, layout, frame)?;
            body.instruction(&WasmInstruction::Call(
                string_append_index.ok_or("missing String append helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::Constant(Constant::String(text)) => {
            let value = instruction.output.ok_or("String literal lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("String literal requires a frame")?;
            let address = *strings
                .get(text.as_str())
                .ok_or("missing String literal data")?;
            emit_address(body, frame, cell.offset);
            body.instruction(&WasmInstruction::I32Const(address as i32));
            body.instruction(&WasmInstruction::I32Const(string_descriptor::SIZE as i32));
            body.instruction(&WasmInstruction::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            });
        }
        InstructionKind::Constant(Constant::Function(target)) => {
            let output = output.ok_or("function value lacks an output")?;
            let slot = values
                .slots
                .get(&target.0)
                .ok_or("function value has no table slot")?;
            // Low word: table slot. High word: environment (none).
            body.instruction(&WasmInstruction::I64Const(i64::from(*slot)));
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Constant(constant) => {
            let output = output.ok_or("constant lacks an output")?;
            emit_constant(
                body,
                constant,
                function.values[instruction.output.unwrap().0 as usize].clone(),
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Capture(operand) => {
            let output = output.ok_or("capture lacks an output")?;
            if let Ok(cell) = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0)) {
                emit_array_copy(body, function, param_count, cell, operand, layout, frame)?;
                // A validated heap capture stages the outgoing return value.
                // Lexical cleanup must see the original binding as moved.
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    operand,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
                return Ok(());
            }
            emit_operand(body, function, param_count, operand, layout, frame)?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::ValidateUtf8 {
            source,
            length,
            construct_string,
        } => {
            let (validator, program) = utf8.ok_or("missing UTF-8 validator")?;
            let frame = frame.ok_or("UTF-8 result requires a frame")?;
            let Type::Reference { inner, .. } = value_type(function, source)? else {
                return Err("UTF-8 input must be a reference".into());
            };
            let Type::Array { len, .. } = *inner else {
                return Err("UTF-8 input must refer to an array".into());
            };
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            emit_operand(body, function, param_count, length, layout, Some(frame))?;
            body.instructions()
                .i32_const(len as i32)
                .call(validator)
                .local_set(scratch64);
            let result = instruction
                .output
                .ok_or("UTF-8 validation lacks a result")?;
            let cell = array_cell_of(layout, Slot::Value(result.0))?;
            let success = if *construct_string {
                Type::String
            } else {
                Type::Primitive(Primitive::I32)
            };
            utf8::write_outcome(
                body,
                program,
                &layout.structs,
                (frame, cell.offset),
                (&function.values[result.0 as usize], &success),
                scratch64,
                |body, destination| {
                    if *construct_string {
                        // Validation accepted this exact prefix. The read loan
                        // keeps the same bytes live through both leaf helpers.
                        emit_operand(body, function, param_count, source, layout, Some(frame))?;
                        emit_operand(body, function, param_count, length, layout, Some(frame))?;
                        body.instructions().i32_const(0).i32_const(0);
                        emit_address(body, frame, destination);
                        body.instructions()
                            .call(heap_copy_index.ok_or("missing String allocation helper")?)
                            .i32_eqz();
                        trap_if(
                            body,
                            traps.site(instruction.span),
                            TrapReason::HeapAllocation,
                        );
                    } else {
                        utf8::emit_word(body, frame, destination, scratch64);
                    }
                    Ok(())
                },
            )?;
        }
        InstructionKind::EndListLocal { local } => {
            let cell = array_cell_of(layout, Slot::Local(local.0))?;
            release_list_cell(
                body,
                type_definitions,
                &layout.structs,
                &function.locals[local.0 as usize].ty,
                cell,
                frame,
                cleanup_base,
                heap_copy_index,
            )?;
        }
        InstructionKind::ListPush { target, value } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if let Type::Box(element) = list {
                // Fill an empty box: reserve its block, point the cell at it
                // and move the value in.
                let (width, _) = aggregate_layout(&layout.structs, element)?;
                let receiver = Operand {
                    source: Source::Local(*target),
                    mode: memobits_ir::UseMode::Read,
                    span: instruction.span,
                };
                body.instructions()
                    .i32_const(width as i32)
                    .call(heap_copy_index.ok_or("missing Box allocation helper")? + 2)
                    .local_tee(cleanup_base)
                    .i32_eqz();
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::HeapAllocation,
                );
                emit_operand(body, function, param_count, &receiver, layout, frame)?;
                body.instruction(&WasmInstruction::LocalGet(cleanup_base));
                box_cell::store_block(body);
                body.instruction(&WasmInstruction::LocalGet(cleanup_base));
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                emit_operand(body, function, param_count, value, layout, frame)?;
                match element.as_ref() {
                    Type::Primitive(kind) => emit_store(body, *kind),
                    _ => {
                        body.instruction(&WasmInstruction::I32Const(width as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                        if type_has_string_storage(type_definitions, element) {
                            clear_moved_heap_source(
                                body,
                                function,
                                param_count,
                                value,
                                layout,
                                frame,
                                type_definitions,
                                cleanup_base,
                                heap_locals,
                            )?;
                        }
                    }
                }
                return Ok(());
            }
            let Type::List(element) = list else {
                return Err("List push target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .call(heap_copy_index.ok_or("missing List allocation helper")? + 3)
                .local_tee(cleanup_base)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            // Bitwise move into the freshly reserved slot.
            body.instructions().local_get(cleanup_base);
            emit_operand(body, function, param_count, value, layout, frame)?;
            match element.as_ref() {
                Type::Primitive(kind) => emit_store(body, *kind),
                _ => {
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                    if type_has_string_storage(type_definitions, element) {
                        clear_moved_heap_source(
                            body,
                            function,
                            param_count,
                            value,
                            layout,
                            frame,
                            type_definitions,
                            cleanup_base,
                            heap_locals,
                        )?;
                    }
                }
            }
        }
        InstructionKind::EmptyList => {
            let value = instruction.output.ok_or("empty List lacks a value")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            emit_address(body, frame.ok_or("List requires a frame")?, cell.offset);
            if matches!(function.values[value.0 as usize], Type::Box(_)) {
                box_cell::clear(body);
            } else {
                list_descriptor::initialize_empty(body);
            }
        }
        InstructionKind::ListClear { target } => {
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List clear target is not a List".into());
            };
            if type_has_string_storage(type_definitions, element) {
                emit_operand(body, function, param_count, &receiver, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(cleanup_base));
                emit_list_elements_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    element,
                    cleanup_base,
                    0,
                    cleanup_base,
                    0,
                    heap_copy_index,
                )?;
            }
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions().i32_const(0);
            list_descriptor::store_length(body);
        }
        InstructionKind::ListPop { target } => {
            let frame = frame.ok_or("List pop requires a frame")?;
            let value = instruction.output.ok_or("List pop lacks an output")?;
            let scratch = output.ok_or("List pop lacks a scratch local")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            let owner = &function.locals[target.0 as usize].ty;
            let list = match owner {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if let Type::Box(element) = list {
                // Move the boxed value into the Option, release the block and
                // leave the cell empty.
                let (width, _) = aggregate_layout(&layout.structs, element)?;
                emit_address(body, frame, tag);
                emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                box_cell::load_block(body);
                body.instructions()
                    .local_tee(scratch)
                    .if_(BlockType::Result(ValType::I32));
                emit_address(body, frame, payload);
                body.instruction(&WasmInstruction::LocalGet(scratch));
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                match element.as_ref() {
                    Type::Primitive(kind) => {
                        emit_load(body, *kind);
                        emit_store(body, *kind);
                    }
                    _ => {
                        body.instruction(&WasmInstruction::I32Const(width as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
                body.instruction(&WasmInstruction::LocalGet(scratch));
                body.instruction(&WasmInstruction::Call(
                    heap_copy_index.ok_or("missing Box release helper")? + 1,
                ));
                emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                box_cell::clear(body);
                body.instructions().i32_const(0).else_().i32_const(1).end();
                emit_store(body, Primitive::U8);
                return Ok(());
            }
            let Type::List(element) = list else {
                return Err("List pop target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            emit_address(body, frame, tag);
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            list_descriptor::load_length(body);
            body.instructions()
                .local_tee(scratch)
                .if_(BlockType::Result(ValType::I32));
            body.instructions()
                .local_get(scratch)
                .i32_const(1)
                .i32_sub()
                .local_set(scratch);
            // The last initialized index is within the checked extent from push.
            emit_address(body, frame, payload);
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(scratch)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            match element.as_ref() {
                Type::Primitive(kind) => {
                    emit_load(body, *kind);
                    emit_store(body, *kind);
                }
                _ => {
                    // The element moves bitwise into the Option payload; the
                    // shortened list no longer owns the vacated slot.
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            body.instructions().local_get(scratch);
            list_descriptor::store_length(body);
            body.instructions().i32_const(0).else_().i32_const(1).end();
            emit_store(body, Primitive::U8);
        }
        InstructionKind::ListRemove { target, index } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List remove target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            // Save index in power_count and length in cleanup_base.
            emit_operand(body, function, param_count, index, layout, frame)?;
            body.instruction(&WasmInstruction::LocalTee(power_count));
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions().local_tee(cleanup_base).i32_ge_u();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::IndexOutOfBounds,
            );
            // Copy the removed element out before shifting the tail left.
            match element.as_ref() {
                Type::Primitive(kind) => {
                    emit_operand(body, function, param_count, &receiver, layout, frame)?;
                    list_descriptor::load_address(body);
                    body.instructions()
                        .local_get(power_count)
                        .i32_const(width as i32)
                        .i32_mul()
                        .i32_add();
                    emit_load(body, *kind);
                    body.instructions()
                        .local_set(output.ok_or("List remove lacks an output")?);
                }
                _ => {
                    let frame = frame.ok_or("List remove requires a frame")?;
                    let value = instruction.output.ok_or("List remove lacks an output")?;
                    let cell = array_cell_of(layout, Slot::Value(value.0))?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                    list_descriptor::load_address(body);
                    body.instructions()
                        .local_get(power_count)
                        .i32_const(width as i32)
                        .i32_mul()
                        .i32_add()
                        .i32_const(width as i32)
                        .memory_copy(0, 0);
                }
            }
            // Shift [index + 1 .. len) left by one element when removing before the end.
            body.instructions()
                .local_get(cleanup_base)
                .i32_const(1)
                .i32_sub()
                .local_tee(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .if_(BlockType::Empty);
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(1)
                .i32_add()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .i32_const(width as i32)
                .i32_mul()
                .memory_copy(0, 0)
                .end();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions().local_get(cleanup_base);
            list_descriptor::store_length(body);
        }
        InstructionKind::ListInsert {
            target,
            index,
            value,
        } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List insert target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            // Check index <= old_len BEFORE growing the allocation.
            emit_operand(body, function, param_count, index, layout, frame)?;
            body.instruction(&WasmInstruction::LocalTee(power_count));
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions().local_tee(cleanup_base).i32_gt_u();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::IndexOutOfBounds,
            );
            // Grow by one element slot (updates length to old_len + 1).
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .call(heap_copy_index.ok_or("missing List allocation helper")? + 3)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            // Shift [index .. old_len) right by one element using overlap-safe memory.copy.
            body.instructions()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .if_(BlockType::Empty);
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(1)
                .i32_add()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .i32_const(width as i32)
                .i32_mul()
                .memory_copy(0, 0)
                .end();
            // Store the inserted element at data + index * width.
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, value, layout, frame)?;
            match element.as_ref() {
                Type::Primitive(kind) => emit_store(body, *kind),
                _ => {
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                    if type_has_string_storage(type_definitions, element) {
                        clear_moved_heap_source(
                            body,
                            function,
                            param_count,
                            value,
                            layout,
                            frame,
                            type_definitions,
                            cleanup_base,
                            heap_locals,
                        )?;
                    }
                }
            }
        }
        InstructionKind::ListGet { source, index }
        | InstructionKind::ListRead { source, index } => {
            let option_slots = if matches!(instruction.kind, InstructionKind::ListGet { .. }) {
                let frame = frame.ok_or("List get requires a frame")?;
                let value = instruction.output.ok_or("List get lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, tag);
                Some((frame, payload))
            } else {
                None
            };
            let source_type = value_type(function, source)?;
            let owner_type = match &source_type {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = owner_type else {
                return Err("List element read source is not a List".into());
            };
            let Type::Primitive(element) = **element else {
                return Err("List get and read require a primitive element".into());
            };
            let (width, _) = storage_layout(element)?;
            emit_operand(body, function, param_count, index, layout, frame)?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_length(body);
            if let Some((frame, payload)) = option_slots {
                body.instructions()
                    .i32_lt_u()
                    .if_(BlockType::Result(ValType::I32));
                emit_address(body, frame, payload);
            } else {
                body.instructions().i32_ge_u();
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::IndexOutOfBounds,
                );
            }

            // An initialized index is within the checked extent from push.
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_address(body);
            emit_operand(body, function, param_count, index, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_load(body, element);
            if option_slots.is_some() {
                emit_store(body, element);
                body.instructions().i32_const(0).else_().i32_const(1).end();
                emit_store(body, Primitive::U8);
            } else {
                body.instructions()
                    .local_set(output.ok_or("List read lacks an output")?);
            }
        }
        InstructionKind::CollectionSearch {
            source,
            value,
            return_index,
        } => {
            let output = output.ok_or("collection search lacks an output")?;
            let Type::Reference { inner, .. } = value_type(function, source)? else {
                return Err("collection search requires a collection reference".into());
            };
            let (element, length) = match *inner {
                Type::Array { element, len } => {
                    let Type::Primitive(element) = *element else {
                        return Err("collection search requires primitive array elements".into());
                    };
                    (element, Some(len))
                }
                Type::List(element) => {
                    let Type::Primitive(element) = *element else {
                        return Err("collection search requires primitive List elements".into());
                    };
                    (element, None)
                }
                _ => return Err("collection search requires an Array or List".into()),
            };
            let (width, _) = storage_layout(element)?;

            let option = if *return_index {
                let frame = frame.ok_or("index_of requires a frame")?;
                let value = instruction.output.ok_or("index_of lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, tag);
                Some((frame, payload))
            } else {
                None
            };
            // Use the result local as the index. The loop returns a Bool or
            // an Option tag (0 for Some, 1 for None).
            body.instructions()
                .i32_const(0)
                .local_set(output)
                .block(BlockType::Result(ValType::I32))
                .loop_(BlockType::Empty)
                .local_get(output);
            if let Some(length) = length {
                body.instructions().i32_const(length as i32);
            } else {
                emit_operand(body, function, param_count, source, layout, frame)?;
                list_descriptor::load_length(body);
            }
            body.instructions()
                .i32_ge_u()
                .if_(BlockType::Empty)
                .i32_const(i32::from(*return_index))
                .br(2)
                .end();

            // Only indices below the initialized length reach a payload load.
            emit_operand(body, function, param_count, source, layout, frame)?;
            if length.is_none() {
                list_descriptor::load_address(body);
            }
            body.instructions()
                .local_get(output)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_load(body, element);
            emit_operand(body, function, param_count, value, layout, frame)?;
            body.instruction(&primitive_eq(element));
            body.instructions().if_(BlockType::Empty);
            if let Some((frame, payload)) = option {
                emit_address(body, frame, payload);
                body.instructions().local_get(output);
                emit_store(body, Primitive::U32);
            }
            body.instructions()
                .i32_const(i32::from(!*return_index))
                .br(2)
                .end()
                .local_get(output)
                .i32_const(1)
                .i32_add()
                .local_set(output)
                .br(0)
                .end()
                .unreachable()
                .end();
            if *return_index {
                emit_store(body, Primitive::U8);
            } else {
                body.instructions().local_set(output);
            }
        }
        InstructionKind::ListLen { source } => {
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions()
                .local_set(output.ok_or("List length lacks an output")?);
        }
        InstructionKind::StringLen { source } => {
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("StringLen lacks an output")?,
            ));
        }
        InstructionKind::StringSearch {
            source,
            needle,
            start,
            mode,
        } => {
            const NO_MATCH: i32 = -1;
            const INVALID_START: i32 = -2;
            let output = output.ok_or("StringSearch lacks an output")?;
            let source_len = search_scratch;
            let needle_len = search_scratch + 1;
            let inner = search_scratch + 2;
            // The result local is the candidate byte offset. The dedicated
            // locals keep the candidate and needle length alive across the
            // nested comparison loop.
            emit_operand(body, function, param_count, needle, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(needle_len));
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(source_len));
            body.instruction(&WasmInstruction::Block(BlockType::Result(ValType::I32)));
            if *mode == StringSearchMode::SplitNext {
                let start = start.as_ref().ok_or("split_next lacks start")?;
                emit_operand(body, function, param_count, start, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(output));
                emit_string_boundary_test(
                    body,
                    function,
                    param_count,
                    source,
                    start,
                    inner,
                    layout,
                    frame.ok_or("split_next requires frame")?,
                )?;
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(INVALID_START));
                body.instruction(&WasmInstruction::Br(1));
                body.instruction(&WasmInstruction::End);
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(1));
                body.instruction(&WasmInstruction::End);
            } else {
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::LocalSet(output));
            }
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::LocalGet(source_len));
            body.instruction(&WasmInstruction::I32GtU);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::I32Const(NO_MATCH));
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
            if *mode == StringSearchMode::Suffix {
                // The needle fits. Compare at the last possible byte offset.
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::LocalSet(output));
            } else {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32GtU);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(2));
                body.instruction(&WasmInstruction::End);
            }
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(inner));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            emit_string_byte_at_local(
                body,
                function,
                param_count,
                source,
                output,
                inner,
                layout,
                frame,
            )?;
            emit_string_byte_at_local(
                body,
                function,
                param_count,
                needle,
                u32::MAX,
                inner,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::BrIf(1));
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(inner));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
            if matches!(mode, StringSearchMode::Find | StringSearchMode::SplitNext) {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(1));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::Br(0));
            } else {
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(1));
            }
            body.instruction(&WasmInstruction::End);
            // Every path exits the result block through a branch carrying an
            // i32; the loop's syntactic fallthrough is unreachable.
            body.instruction(&WasmInstruction::Unreachable);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
            if *mode == StringSearchMode::Find {
                let frame = frame.ok_or("String find requires a frame")?;
                let value = instruction.output.ok_or("String find lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, payload);
                body.instruction(&WasmInstruction::LocalGet(output));
                emit_store(body, Primitive::U32);
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                emit_store(body, Primitive::U8);
            } else if *mode == StringSearchMode::SplitNext {
                let frame = frame.ok_or("split_next requires a frame")?;
                let value = instruction.output.ok_or("split_next lacks output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                let Type::Enum(option_id) = function.values[value.0 as usize] else {
                    return Err("split_next output is not optional".into());
                };
                let TypeDefKind::Enum { variants } = &type_definitions[option_id.0 as usize].kind
                else {
                    return Err("split_next option is not an enum".into());
                };
                let Some(Type::Struct(tuple_id)) =
                    variants.first().and_then(|variant| variant.payload.first())
                else {
                    return Err("split_next payload is not a tuple".into());
                };
                let tuple = layout
                    .structs
                    .get(tuple_id.0 as usize)
                    .ok_or("missing split_next tuple layout")?;
                if tuple.offsets.len() != 3 {
                    return Err("split_next tuple has wrong arity".into());
                }
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::LocalSet(inner));
                // A non-match describes the remaining suffix; a match describes
                // the field before it and advances past the delimiter.
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::End);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(INVALID_START));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::I32Const(1));
                emit_store(body, Primitive::U8);
                body.instruction(&WasmInstruction::Else);
                emit_address(body, frame, payload + tuple.offsets[0]);
                body.instruction(&WasmInstruction::LocalGet(output));
                emit_store(body, Primitive::U32);
                emit_address(body, frame, payload + tuple.offsets[1]);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::End);
                emit_store(body, Primitive::U32);
                emit_address(body, frame, payload + tuple.offsets[2]);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Ne);
                emit_store(body, Primitive::U8);
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::I32Const(0));
                emit_store(body, Primitive::U8);
                body.instruction(&WasmInstruction::End);
            } else {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Ne);
                body.instruction(&WasmInstruction::LocalSet(output));
            }
        }
        InstructionKind::StringIsCharBoundary { source, offset } => {
            let output = output.ok_or("StringIsCharBoundary lacks an output")?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(output));
            emit_operand(body, function, param_count, offset, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            // Only offsets strictly below the byte length can reach the byte load.
            emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(0xc0));
            body.instruction(&WasmInstruction::I32And);
            body.instruction(&WasmInstruction::I32Const(0x80));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::Else);
            emit_operand(body, function, param_count, offset, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::StringScalarRead {
            source,
            offset,
            width,
        } => {
            let output = output.ok_or("String scalar read lacks an output")?;
            if *width {
                // Width from the lead byte of a validated scalar start.
                emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::I32Const(1));
                for limit in [0xc0, 0xe0, 0xf0] {
                    body.instruction(&WasmInstruction::LocalGet(output));
                    body.instruction(&WasmInstruction::I32Const(limit));
                    body.instruction(&WasmInstruction::I32GeU);
                    body.instruction(&WasmInstruction::I32Add);
                }
            } else {
                emit_string_scalar(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    frame,
                    output,
                )?;
            }
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::StringNextScalar { source, offset } => {
            let output = output.ok_or("next_scalar lacks output")?;
            let value = instruction.output.ok_or("next_scalar lacks value")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let Type::Enum(option_id) = function.values[value.0 as usize] else {
                return Err("next_scalar output must be optional tuple".into());
            };
            let TypeDefKind::Enum { variants } = &type_definitions[option_id.0 as usize].kind
            else {
                return Err("next_scalar output type is not an enum".into());
            };
            let Some(Type::Struct(tuple_id)) = variants.first().and_then(|v| v.payload.first())
            else {
                return Err("next_scalar payload must be a tuple".into());
            };
            let tuple = layout
                .structs
                .get(tuple_id.0 as usize)
                .ok_or("missing next_scalar tuple layout")?;
            let scalar_field = *tuple.offsets.first().ok_or("missing scalar tuple field")?;
            let next_field = *tuple
                .offsets
                .get(1)
                .ok_or("missing next offset tuple field")?;
            let frame = frame.ok_or("next_scalar requires frame")?;
            // Invalid/end offsets select None before any byte is read.
            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_string_byte(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
            )?;
            body.instruction(&WasmInstruction::I32Const(0xc0));
            body.instruction(&WasmInstruction::I32And);
            body.instruction(&WasmInstruction::I32Const(0x80));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_string_scalar(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
                output,
            )?;
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::LocalSet(scratch64));
            // Width is 1 + the number of thresholds (0xc0, 0xe0, 0xf0) met.
            emit_string_byte(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::I32Const(1));
            for limit in [0xc0, 0xe0, 0xf0] {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(limit));
                body.instruction(&WasmInstruction::I32GeU);
                body.instruction(&WasmInstruction::I32Add);
            }
            body.instruction(&WasmInstruction::LocalSet(output));
            emit_address(body, frame, payload + scalar_field);
            body.instruction(&WasmInstruction::LocalGet(scratch64));
            body.instruction(&WasmInstruction::I32WrapI64);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, payload + next_field);
            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Add);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringView {
            source, start, end, ..
        } => {
            let output = output.ok_or("String view lacks output")?;
            let value = instruction.output.ok_or("String view lacks result")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String view requires frame")?;
            let descriptor = *layout
                .views
                .get(&value.0)
                .ok_or("String view lacks frame descriptor")?;
            let buffer = byte_buffer_length(function, source);
            if let Some(len) = buffer {
                // A byte-array source has no descriptor and no UTF-8 guarantee:
                // check `start <= end <= len`, then validate `[start, end)`.
                let (validator, _) = utf8.ok_or("missing UTF-8 validator")?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32LeU);
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Const(len as i32));
                body.instruction(&WasmInstruction::I32LeU);
                body.instruction(&WasmInstruction::I32And);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                emit_operand(body, function, param_count, source, layout, Some(frame))?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Add);
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(len as i32));
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::Call(validator));
                body.instruction(&WasmInstruction::I64Const(32));
                body.instruction(&WasmInstruction::I64ShrU);
                body.instruction(&WasmInstruction::I32WrapI64);
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::End);
            } else {
                // Validate the range and both UTF-8 boundaries before constructing
                // a descriptor. Invalid ranges select None without touching bytes.
                emit_string_range_test(
                    body,
                    function,
                    param_count,
                    source,
                    start,
                    end,
                    output,
                    layout,
                    frame,
                )?;
            }
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_address(body, frame, descriptor);
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            if buffer.is_none() {
                string_descriptor::load_address(body);
            }
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Add);
            string_descriptor::store_address(body);
            emit_address(body, frame, descriptor);
            emit_operand(body, function, param_count, end, layout, Some(frame))?;
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Sub);
            string_descriptor::store_length(body);
            emit_address(body, frame, descriptor);
            body.instruction(&WasmInstruction::I32Const(0));
            string_descriptor::store_allocation(body);
            emit_address(body, frame, payload);
            emit_address(body, frame, descriptor);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringSlice { source, start, end } => {
            let output = output.ok_or("String slice lacks output")?;
            let value = instruction.output.ok_or("String slice lacks result")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String slice requires frame")?;
            // Validate the full range and both UTF-8 boundaries before reading
            // bytes or allocating. This also handles start/end beyond length.
            emit_string_range_test(
                body,
                function,
                param_count,
                source,
                start,
                end,
                output,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_address(body);
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Add);
            emit_operand(body, function, param_count, end, layout, Some(frame))?;
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Sub);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::I32Const(0));
            emit_address(body, frame, payload);
            body.instruction(&WasmInstruction::Call(
                heap_copy_index.ok_or("missing String allocation helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringByteAt { source, offset }
        | InstructionKind::StringScalarAt { source, offset } => {
            let scalar = matches!(&instruction.kind, InstructionKind::StringScalarAt { .. });
            let output = output.ok_or("String read lacks an output")?;
            let value = instruction.output.ok_or("String read lacks an output")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String read requires a frame")?;

            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            let payload_type = if scalar {
                // Aggregate operands use the frame cell. Their otherwise unused
                // Wasm local can hold the lead byte and then the decoded scalar.
                emit_string_scalar(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    Some(frame),
                    output,
                )?;
                Primitive::U32
            } else {
                emit_string_byte(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    Some(frame),
                )?;
                Primitive::U8
            };
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));

            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_address(body, frame, payload);
            body.instruction(&WasmInstruction::LocalGet(output));
            emit_store(body, payload_type);
            body.instruction(&WasmInstruction::I32Const(0)); // Some
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(1)); // None
            body.instruction(&WasmInstruction::End);
            // Both Option types have two variants and therefore a one-byte tag.
            emit_store(body, Primitive::U8);
        }
        InstructionKind::CharFromU32 { value: operand } => {
            let value = instruction.output.ok_or("char::from_u32 lacks an output")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("char::from_u32 requires a frame")?;
            // Valid: at most 0x10FFFF and outside the surrogate range 0xD800..=0xDFFF.
            emit_address(body, frame, tag);
            emit_operand(body, function, param_count, operand, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Const(0x10FFFF));
            body.instruction(&WasmInstruction::I32LeU);
            emit_operand(body, function, param_count, operand, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Const(0xD800));
            body.instruction(&WasmInstruction::I32Sub);
            body.instruction(&WasmInstruction::I32Const(0x800));
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::I32And);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_address(body, frame, payload);
            emit_operand(body, function, param_count, operand, layout, Some(frame))?;
            emit_store(body, Primitive::Char);
            body.instruction(&WasmInstruction::I32Const(0)); // Some
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(1)); // None
            body.instruction(&WasmInstruction::End);
            emit_store(body, Primitive::U8);
        }
        InstructionKind::Copy { source } => {
            if let Some(value) = instruction.output {
                if matches!(function.values.get(value.0 as usize), Some(Type::Enum(_))) {
                    // A payload-free enum is copied byte for byte into its own cell.
                    let cell = array_cell_of(layout, Slot::Value(value.0))?;
                    return emit_array_copy(
                        body,
                        function,
                        param_count,
                        cell,
                        source,
                        layout,
                        frame,
                    );
                }
            }
            let output = output.ok_or("copy lacks an output")?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::ArrayNew { init } => {
            let value = instruction.output.ok_or("array creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("array cell requires frame")?;
            let Type::Array { element, len } = function.values[value.0 as usize].clone() else {
                return Err("array creation output must have an array type".into());
            };
            let (size, _) = aggregate_layout(&layout.structs, &element)?;
            match init {
                ArrayInit::Elements(elements) => {
                    if elements.len() != len as usize {
                        return Err("array literal length differs from its array type".into());
                    }
                    for (index, operand) in elements.iter().enumerate() {
                        let destination = cell
                            .offset
                            .checked_add(
                                u32::try_from(index)
                                    .ok()
                                    .and_then(|index| index.checked_mul(size))
                                    .ok_or(LAYOUT_OVERFLOW)?,
                            )
                            .ok_or(LAYOUT_OVERFLOW)?;
                        emit_address(body, frame, destination);
                        emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                        match element.as_ref() {
                            Type::Primitive(kind) => emit_store(body, *kind),
                            _ => {
                                // A nested array element is copied from its cell.
                                body.instruction(&WasmInstruction::I32Const(size as i32));
                                body.instruction(&WasmInstruction::MemoryCopy {
                                    src_mem: 0,
                                    dst_mem: 0,
                                });
                            }
                        }
                        if type_has_string_storage(type_definitions, &element) {
                            clear_moved_heap_source(
                                body,
                                function,
                                param_count,
                                operand,
                                layout,
                                Some(frame),
                                type_definitions,
                                cleanup_base,
                                heap_locals,
                            )?;
                        }
                    }
                }
                ArrayInit::Zeroed => {
                    emit_address(body, frame, cell.offset);
                    body.instruction(&WasmInstruction::I32Const(0));
                    body.instruction(&WasmInstruction::I32Const(cell.size as i32));
                    body.instruction(&WasmInstruction::MemoryFill(0));
                }
            }
        }
        InstructionKind::StructNew { fields, .. } => {
            let value = instruction
                .output
                .ok_or("struct creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("struct cell requires frame")?;
            let Type::Struct(type_id) = function.values[value.0 as usize] else {
                return Err("struct creation output must have a struct type".into());
            };
            let struct_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("struct type is out of range")?;
            if struct_layout.offsets.len() != fields.len() {
                return Err("struct creation operand count differs from its type".into());
            }
            if let Some(identity) = struct_layout.error_identity {
                emit_address(body, frame, cell.offset);
                body.instruction(&WasmInstruction::I32Const(identity as i32));
                emit_store(body, Primitive::U32);
            }
            for (index, operand) in fields.iter().enumerate() {
                let destination = cell
                    .offset
                    .checked_add(struct_layout.offsets[index])
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                emit_address(body, frame, destination);
                emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                match struct_layout.fields[index] {
                    FieldStorage::Primitive(kind) => emit_store(body, kind),
                    FieldStorage::Aggregate(size) => {
                        // A nested struct or array field is copied from its cell.
                        body.instruction(&WasmInstruction::I32Const(size as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
                let field_ty = &type_definitions[type_id.0 as usize].kind;
                let TypeDefKind::Struct { fields: declared } = field_ty else {
                    return Err("struct creation output has an enum definition".into());
                };
                let owns_nested_string = declared
                    .get(index)
                    .is_some_and(|field| type_has_string_storage(type_definitions, &field.ty));
                if owns_nested_string {
                    clear_moved_heap_source(
                        body,
                        function,
                        param_count,
                        operand,
                        layout,
                        Some(frame),
                        type_definitions,
                        cleanup_base,
                        heap_locals,
                    )?;
                }
            }
        }
        InstructionKind::EnumNew {
            variant, payload, ..
        } => {
            let value = instruction.output.ok_or("enum creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("enum cell requires frame")?;
            let Type::Enum(type_id) = function.values[value.0 as usize] else {
                return Err("enum creation output must have an enum type".into());
            };
            let enum_type = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("enum type is out of range")?;
            let enum_layout = enum_type
                .enum_layout
                .as_ref()
                .ok_or("enum creation names a struct type")?;
            let variant_layout = enum_layout
                .variants
                .get(*variant as usize)
                .ok_or("enum creation refers to a missing variant")?;
            if variant_layout.offsets.len() != payload.len() {
                return Err("enum creation operand count differs from its variant".into());
            }
            // Payload operands are read before the tag is written, so building
            // into the destination cell never reads a half-written enum.
            for (index, operand) in payload.iter().enumerate() {
                let destination = cell
                    .offset
                    .checked_add(variant_layout.offsets[index])
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                emit_address(body, frame, destination);
                emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                match variant_layout.fields[index] {
                    FieldStorage::Primitive(kind) => emit_store(body, kind),
                    FieldStorage::Aggregate(size) => {
                        body.instruction(&WasmInstruction::I32Const(size as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
            }
            let TypeDefKind::Enum { variants } = &type_definitions[type_id.0 as usize].kind else {
                return Err("enum creation output has a struct definition".into());
            };
            for (operand, field_ty) in payload.iter().zip(&variants[*variant as usize].payload) {
                if type_has_string_storage(type_definitions, field_ty) {
                    clear_moved_heap_source(
                        body,
                        function,
                        param_count,
                        operand,
                        layout,
                        Some(frame),
                        type_definitions,
                        cleanup_base,
                        heap_locals,
                    )?;
                }
            }
            emit_address(body, frame, cell.offset);
            body.instruction(&WasmInstruction::I32Const(*variant as i32));
            match enum_layout.tag_size {
                1 => emit_store(body, Primitive::U8),
                2 => emit_store(body, Primitive::U16),
                _ => emit_store(body, Primitive::U32),
            }
        }
        InstructionKind::Extract { base, field } => {
            let output = output.ok_or("field extraction lacks an output")?;
            let Type::Struct(type_id) = value_type(function, base)? else {
                return Err("field extraction base is not a struct".into());
            };
            let struct_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("field extraction refers to a missing struct")?;
            let offset = *struct_layout
                .offsets
                .get(*field as usize)
                .ok_or("field extraction refers to a missing field")?;
            match struct_layout.fields[*field as usize] {
                FieldStorage::Primitive(kind) => {
                    emit_operand(body, function, param_count, base, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_load(body, kind);
                    body.instruction(&WasmInstruction::LocalSet(output));
                }
                FieldStorage::Aggregate(size) => {
                    // A nested struct or array moves into the output's own cell.
                    let cell = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0))?;
                    let frame = frame.ok_or("aggregate cell requires frame")?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, base, layout, Some(frame))?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            let is_owned_string_tuple = match base.source {
                Source::Local(local) => {
                    function.locals.get(local.0 as usize).is_some_and(|local| {
                        memobits_ir::is_string_owner_transport(type_definitions, &local.ty)
                    })
                }
                _ => false,
            };
            if base.mode == UseMode::Consume && is_owned_string_tuple {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    base,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
        }
        InstructionKind::EnumTag { base } => {
            let output = output.ok_or("enum tag lacks an output")?;
            let type_id = match value_type(function, base)? {
                Type::Enum(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Enum(type_id) => type_id,
                    _ => return Err("enum tag base is not an enum".into()),
                },
                _ => return Err("enum tag base is not an enum".into()),
            };
            let enum_layout = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .ok_or("enum tag refers to a missing enum")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            match enum_layout.tag_size {
                1 => emit_load(body, Primitive::U8),
                2 => emit_load(body, Primitive::U16),
                _ => emit_load(body, Primitive::U32),
            }
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::VariantExtract {
            base,
            variant,
            field,
        } => {
            let output = output.ok_or("variant extraction lacks an output")?;
            let Type::Enum(type_id) = value_type(function, base)? else {
                return Err("variant extraction base is not an enum".into());
            };
            let enum_layout = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .ok_or("variant extraction refers to a missing enum")?;
            let variant_layout = enum_layout
                .variants
                .get(*variant as usize)
                .ok_or("variant extraction refers to a missing variant")?;
            if matches!(
                function.values[instruction.output.unwrap().0 as usize],
                Type::Reference { .. } | Type::String
            ) {
                // An inactive payload may contain arbitrary descriptor or reference bytes.
                emit_operand(body, function, param_count, base, layout, frame)?;
                emit_load(body, Primitive::U8); // Borrow Option and String Result have two variants
                body.instruction(&WasmInstruction::I32Const(*variant as i32));
                body.instruction(&WasmInstruction::I32Ne);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::Unreachable);
                body.instruction(&WasmInstruction::End);
            }
            let offset = *variant_layout
                .offsets
                .get(*field as usize)
                .ok_or("variant extraction refers to a missing payload field")?;
            match variant_layout.fields[*field as usize] {
                FieldStorage::Primitive(kind) => {
                    emit_operand(body, function, param_count, base, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_load(body, kind);
                    body.instruction(&WasmInstruction::LocalSet(output));
                }
                FieldStorage::Aggregate(size) => {
                    let cell = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0))?;
                    let frame = frame.ok_or("aggregate cell requires frame")?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, base, layout, Some(frame))?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            if base.mode == UseMode::Consume {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    base,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
        }
        InstructionKind::FieldAddr { base, field, .. } => {
            let output = output.ok_or("field address lacks an output")?;
            // The base is a struct owner (its operand is the cell address) or
            // a reference to a struct (its operand is the owner's address).
            let type_id = match value_type(function, base)? {
                Type::Struct(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Struct(type_id) => type_id,
                    _ => return Err("field address base is not a struct".into()),
                },
                _ => return Err("field address base is not a struct".into()),
            };
            let offset = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|struct_layout| struct_layout.offsets.get(*field as usize))
                .copied()
                .ok_or("field address refers to a missing field")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(offset as i32));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::VariantAddr {
            base,
            variant,
            field,
            ..
        } => {
            let output = output.ok_or("variant address lacks an output")?;
            let type_id = match value_type(function, base)? {
                Type::Enum(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Enum(type_id) => type_id,
                    _ => return Err("variant address base is not an enum".into()),
                },
                _ => return Err("variant address base is not an enum".into()),
            };
            let offset = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .and_then(|enum_layout| enum_layout.variants.get(*variant as usize))
                .and_then(|variant_layout| variant_layout.offsets.get(*field as usize))
                .copied()
                .ok_or("variant address refers to a missing payload field")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(offset as i32));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::ElementAddr { base, index, .. } => {
            let output = output.ok_or("element address lacks an output")?;
            // The base is an array owner (its operand is the cell address) or a
            // reference to an array (its operand is the owner's address). A List
            // owner or reference yields its descriptor address; the length and
            // the element block are read from the descriptor.
            let base_type = value_type(function, base)?;
            let collection = match &base_type {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if matches!(collection, Type::Box(_)) {
                // The value of a live box: its block address plus the offset
                // of the content. The index is the constant 0 and unchecked.
                emit_operand(body, function, param_count, base, layout, frame)?;
                box_cell::load_block(body);
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::LocalSet(output));
                return Ok(());
            }
            let (len, element) = match collection {
                Type::Array { element, len } => (Some(*len), element.as_ref()),
                Type::List(element) => (None, element.as_ref()),
                _ => return Err("element address base is not an array or List".into()),
            };
            let (size, _) = aggregate_layout(&layout.structs, element)?;
            let wide = matches!(
                value_type(function, index)?,
                Type::Primitive(Primitive::I64 | Primitive::U64)
            );
            let site = traps.site(instruction.span);
            // The unsigned comparison also rejects negative indices. The index
            // operand is read-only, so it is re-read for the address computation.
            emit_operand(body, function, param_count, index, layout, frame)?;
            match len {
                Some(len) if wide => {
                    body.instruction(&WasmInstruction::I64Const(i64::from(len)));
                    body.instruction(&WasmInstruction::I64GeU);
                }
                Some(len) => {
                    body.instruction(&WasmInstruction::I32Const(len as i32));
                    body.instruction(&WasmInstruction::I32GeU);
                }
                None => {
                    emit_operand(body, function, param_count, base, layout, frame)?;
                    list_descriptor::load_length(body);
                    if wide {
                        body.instruction(&WasmInstruction::I64ExtendI32U);
                        body.instruction(&WasmInstruction::I64GeU);
                    } else {
                        body.instruction(&WasmInstruction::I32GeU);
                    }
                }
            }
            trap_if(body, site, TrapReason::IndexOutOfBounds);
            emit_operand(body, function, param_count, base, layout, frame)?;
            if len.is_none() {
                list_descriptor::load_address(body);
            }
            emit_operand(body, function, param_count, index, layout, frame)?;
            if wide {
                body.instruction(&WasmInstruction::I32WrapI64);
            }
            body.instruction(&WasmInstruction::I32Const(size as i32));
            body.instruction(&WasmInstruction::I32Mul);
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Borrow { owner, .. } => {
            if let Source::Local(local) = owner.source {
                if let Some(slot) = layout.slots.get(&local.0) {
                    emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
                } else {
                    emit_operand(body, function, param_count, owner, layout, frame)?;
                }
            } else {
                emit_operand(body, function, param_count, owner, layout, frame)?;
            }
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("borrow lacks output")?,
            ));
        }
        InstructionKind::ClosureNew {
            function: target,
            captures,
        } => {
            let output_id = instruction.output.ok_or("closure lacks an output")?;
            let offset = *layout
                .closures
                .get(&output_id.0)
                .ok_or("closure has no environment cell")?;
            let frame = frame.ok_or("closure environment requires a frame")?;
            for (index, capture) in captures.iter().enumerate() {
                emit_address(body, frame, offset + 4 * index as u32);
                emit_operand(body, function, param_count, capture, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Store(MemArg {
                    offset: 0,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
            }
            // (environment address << 32) | table slot
            emit_address(body, frame, offset);
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::I64Const(32));
            body.instruction(&WasmInstruction::I64Shl);
            body.instruction(&WasmInstruction::I64Const(i64::from(
                *values
                    .slots
                    .get(&target.0)
                    .ok_or("closure function has no table slot")?,
            )));
            body.instruction(&WasmInstruction::I64Or);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("closure lacks output")?,
            ));
        }
        InstructionKind::ClosureOwned {
            function: target,
            env,
            ..
        } => {
            // ((box block + content offset) << 32) | table slot
            emit_operand(body, function, param_count, env, layout, frame)?;
            box_cell::load_block(body);
            body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::I64Const(32));
            body.instruction(&WasmInstruction::I64Shl);
            let slot = *values
                .slots
                .get(&target.0)
                .ok_or("closure function has no table slot")?;
            body.instruction(&WasmInstruction::I64Const(i64::from(slot)));
            body.instruction(&WasmInstruction::I64Or);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("closure lacks output")?,
            ));
        }
        InstructionKind::Load { reference } => {
            emit_operand(body, function, param_count, reference, layout, frame)?;
            emit_load(body, reference_primitive(function, reference)?);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("load lacks output")?,
            ));
        }
        InstructionKind::ReplaceStringField {
            target,
            field,
            value,
        } => {
            match &function.locals[target.0 as usize].ty {
                Type::Struct(id) => {
                    let cell = array_cell_of(layout, Slot::Local(target.0))?;
                    let offset =
                        cell.offset + layout.structs[id.0 as usize].offsets[*field as usize];
                    let frame = frame.ok_or("struct local requires a frame")?;
                    if heap_locals.contains(target) {
                        release_string_at(body, frame, offset, heap_copy_index)?;
                    }
                    emit_array_copy(
                        body,
                        function,
                        param_count,
                        ArrayCell {
                            offset,
                            size: string_descriptor::SIZE,
                        },
                        value,
                        layout,
                        Some(frame),
                    )?;
                }
                Type::Reference {
                    access: memobits_ir::Access::Share,
                    inner,
                } => {
                    let Type::Struct(id) = inner.as_ref() else {
                        return Err(
                            "String field replacement requires a shared struct parameter".into(),
                        );
                    };
                    let offset = layout.structs[id.0 as usize].offsets[*field as usize];
                    let target_operand = Operand {
                        source: Source::Local(*target),
                        mode: memobits_ir::UseMode::Read,
                        span: instruction.span,
                    };
                    emit_operand(body, function, param_count, &target_operand, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    if let Some(copy) = heap_copy_index {
                        string_descriptor::load_allocation(body);
                        body.instruction(&WasmInstruction::Call(copy + 1));
                    }
                    emit_operand(body, function, param_count, &target_operand, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_operand(body, function, param_count, value, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(string_descriptor::SIZE as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
                _ => {
                    return Err(
                        "String field replacement target is not an owner or share parameter".into(),
                    );
                }
            }
            clear_moved_heap_source(
                body,
                function,
                param_count,
                value,
                layout,
                frame,
                type_definitions,
                cleanup_base,
                heap_locals,
            )?;
        }
        InstructionKind::SwapPlaces { left, right } => {
            let Type::Reference { inner, .. } = value_type(function, left)? else {
                return Err("swap operand is not a reference".into());
            };
            let size = if let Type::Primitive(kind) = inner.as_ref() {
                storage_layout(*kind)?.0
            } else {
                aggregate_bytes(&layout.structs, &inner)?
            };
            let mut offset = 0u32;
            while offset < size {
                let remaining = size - offset;
                let (width, load, store): (u32, WasmInstruction, WasmInstruction) =
                    if remaining >= 8 {
                        (
                            8,
                            WasmInstruction::I64Load(swap_arg(offset, 3)),
                            WasmInstruction::I64Store(swap_arg(offset, 3)),
                        )
                    } else if remaining >= 4 {
                        (
                            4,
                            WasmInstruction::I64Load32U(swap_arg(offset, 2)),
                            WasmInstruction::I64Store32(swap_arg(offset, 2)),
                        )
                    } else if remaining >= 2 {
                        (
                            2,
                            WasmInstruction::I64Load16U(swap_arg(offset, 1)),
                            WasmInstruction::I64Store16(swap_arg(offset, 1)),
                        )
                    } else {
                        (
                            1,
                            WasmInstruction::I64Load8U(swap_arg(offset, 0)),
                            WasmInstruction::I64Store8(swap_arg(offset, 0)),
                        )
                    };
                // scratch = *left; *left = *right; *right = scratch
                emit_operand(body, function, param_count, left, layout, frame)?;
                body.instruction(&load);
                body.instruction(&WasmInstruction::LocalSet(scratch64));
                emit_operand(body, function, param_count, left, layout, frame)?;
                emit_operand(body, function, param_count, right, layout, frame)?;
                body.instruction(&match width {
                    8 => WasmInstruction::I64Load(swap_arg(offset, 3)),
                    4 => WasmInstruction::I64Load32U(swap_arg(offset, 2)),
                    2 => WasmInstruction::I64Load16U(swap_arg(offset, 1)),
                    _ => WasmInstruction::I64Load8U(swap_arg(offset, 0)),
                });
                body.instruction(&store);
                emit_operand(body, function, param_count, right, layout, frame)?;
                body.instruction(&WasmInstruction::LocalGet(scratch64));
                body.instruction(&match width {
                    8 => WasmInstruction::I64Store(swap_arg(offset, 3)),
                    4 => WasmInstruction::I64Store32(swap_arg(offset, 2)),
                    2 => WasmInstruction::I64Store16(swap_arg(offset, 1)),
                    _ => WasmInstruction::I64Store8(swap_arg(offset, 0)),
                });
                offset += width;
            }
        }
        InstructionKind::Store { reference, value } => {
            if let Type::Reference { inner, .. } = value_type(function, reference)? {
                if is_aggregate(&inner) {
                    let list = matches!(inner.as_ref(), Type::List(_));
                    let boxed = matches!(inner.as_ref(), Type::Box(_));
                    let owns_heap = list || boxed || *inner == Type::String;
                    if owns_heap {
                        if let Some(copy) = heap_copy_index {
                            emit_operand(body, function, param_count, reference, layout, frame)?;
                            if list {
                                list_descriptor::load_allocation(body);
                            } else if boxed {
                                box_cell::load_block(body);
                            } else {
                                string_descriptor::load_allocation(body);
                            }
                            body.instruction(&WasmInstruction::Call(copy + 1));
                        }
                    }
                    // An error share can point at a descendant. Replace only the
                    // statically visible fields, keeping the object's identity.
                    let skip = match inner.as_ref() {
                        Type::Struct(id)
                            if layout.structs[id.0 as usize].error_identity.is_some() =>
                        {
                            entry_abi::ERROR_ID_BYTES
                        }
                        _ => 0,
                    };
                    for operand in [reference, value] {
                        emit_operand(body, function, param_count, operand, layout, frame)?;
                        if skip != 0 {
                            body.instruction(&WasmInstruction::I32Const(skip as i32));
                            body.instruction(&WasmInstruction::I32Add);
                        }
                    }
                    let size = aggregate_bytes(&layout.structs, &inner)? - skip;
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                    if owns_heap {
                        clear_moved_heap_source(
                            body,
                            function,
                            param_count,
                            value,
                            layout,
                            frame,
                            type_definitions,
                            cleanup_base,
                            heap_locals,
                        )?;
                    }
                    return Ok(());
                }
            }
            emit_operand(body, function, param_count, reference, layout, frame)?;
            emit_operand(body, function, param_count, value, layout, frame)?;
            emit_store(body, reference_primitive(function, reference)?);
        }
        InstructionKind::Assign {
            target,
            value,
            initialize,
        } => {
            if let Some(cell) = layout.arrays.get(&Slot::Local(target.0)).copied() {
                let list = matches!(
                    function.locals[target.0 as usize].ty,
                    Type::List(_) | Type::Box(_)
                );
                if !initialize && (list || heap_locals.contains(target)) {
                    // A self-move leaves the descriptor in the same slot.
                    if value.source == Source::Local(*target) {
                        return Ok(());
                    }
                    if list {
                        release_list_cell(
                            body,
                            type_definitions,
                            &layout.structs,
                            &function.locals[target.0 as usize].ty,
                            cell,
                            frame,
                            cleanup_base,
                            heap_copy_index,
                        )?;
                    } else {
                        emit_local_string_storage_cleanup(
                            body,
                            type_definitions,
                            &layout.structs,
                            &function.locals[target.0 as usize].ty,
                            frame.ok_or("aggregate local requires a frame")?,
                            cell.offset,
                            cleanup_base,
                            heap_copy_index,
                            true,
                        )?;
                    }
                }
                emit_array_copy(body, function, param_count, cell, value, layout, frame)?;
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    value,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
                return Ok(());
            }
            if let Some(slot) = layout.slots.get(&target.0) {
                emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
                emit_operand(body, function, param_count, value, layout, frame)?;
                emit_store(body, slot.ty);
            } else {
                emit_operand(body, function, param_count, value, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(param_count + target.0));
            }
        }
        InstructionKind::Call { callee, arguments } => {
            let target = match callee.source {
                Source::Function(target) => Some(target),
                _ => None,
            };
            let indirect_type = if target.is_none() {
                let id = instruction.output.ok_or("call lacks an output")?;
                let type_index = *values
                    .calls
                    .get(&id.0)
                    .ok_or("indirect call has no recorded signature")?;
                // Reject a function value outside the table before calling.
                emit_operand(body, function, param_count, callee, layout, frame)?;
                body.instruction(&WasmInstruction::I32WrapI64);
                body.instruction(&WasmInstruction::I32Const(1));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(values.slots.len() as i32));
                body.instruction(&WasmInstruction::I32GeU);
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::InvalidFunction,
                );
                Some(type_index)
            } else {
                None
            };
            for argument in arguments {
                emit_operand(body, function, param_count, argument, layout, frame)?;
            }
            if indirect_type.is_some() {
                // The environment pointer is the high word of the function value.
                emit_operand(body, function, param_count, callee, layout, frame)?;
                body.instruction(&WasmInstruction::I64Const(32));
                body.instruction(&WasmInstruction::I64ShrU);
                body.instruction(&WasmInstruction::I32WrapI64);
            }
            let value = output.ok_or("call lacks an output")?;
            let id = instruction.output.unwrap();
            let aggregate = is_aggregate(&function.values[id.0 as usize]);
            if aggregate {
                // Struct-return: the callee writes its result into this call's
                // own value cell in the caller's frame (never into a dead
                // callee frame), passed as the hidden trailing pointer.
                let cell = array_cell_of(layout, Slot::Value(id.0))?;
                emit_address(body, frame.ok_or("array cell requires frame")?, cell.offset);
            }
            if values.borrowed_result_calls.contains(&id.0) {
                let descriptor = *layout
                    .returned_views
                    .get(&id.0)
                    .ok_or("borrowed call result lacks caller-owned descriptor storage")?;
                emit_address(
                    body,
                    frame.ok_or("borrowed call result requires frame")?,
                    descriptor,
                );
            }
            match (target, indirect_type) {
                (Some(target), _) => {
                    body.instruction(&WasmInstruction::Call(indices[&target.0]));
                }
                (None, Some(type_index)) => {
                    emit_operand(body, function, param_count, callee, layout, frame)?;
                    body.instruction(&WasmInstruction::I32WrapI64);
                    body.instruction(&WasmInstruction::CallIndirect {
                        type_index,
                        table_index: 0,
                    });
                }
                (None, None) => unreachable!("indirect call type recorded above"),
            }
            for argument in arguments {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    argument,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
            if aggregate {
                return Ok(());
            }
            // The Program's function table is available only to the caller; a
            // Unit call leaves no Wasm stack result and receives an internal zero.
            // Determine Unit from the value's recorded type.
            if matches!(
                function.values[id.0 as usize],
                Type::Primitive(Primitive::Unit)
            ) {
                body.instruction(&WasmInstruction::I32Const(0));
            }
            body.instruction(&WasmInstruction::LocalSet(value));
        }
        InstructionKind::Unary { op, operand } => {
            let output = output.ok_or("unary operation lacks an output")?;
            let ty = value_type(function, operand)?;
            refresh_operand(body, function, param_count, operand, layout, frame)?;
            let site = if matches!(op, UnaryOp::Negate | UnaryOp::Absolute) && is_integer(&ty) {
                traps.site(instruction.span)
            } else {
                traps.site(None)
            };
            emit_unary(
                body,
                *op,
                operand_local(function, param_count, operand)?,
                &ty,
                output,
                site,
            )?;
        }
        InstructionKind::Cast {
            value,
            source,
            target,
        } => {
            emit_operand(body, function, param_count, value, layout, frame)?;
            emit_numeric_cast(body, *source, *target)?;
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("cast lacks output")?,
            ));
        }
        InstructionKind::Binary { op, left, right } => {
            let output = output.ok_or("binary operation lacks an output")?;
            let ty = value_type(function, left)?;
            refresh_operand(body, function, param_count, left, layout, frame)?;
            refresh_operand(body, function, param_count, right, layout, frame)?;
            if numerics::is_checked(*op) {
                let Type::Primitive(kind) = &ty else {
                    return Err("checked integer operations require primitive operands".into());
                };
                numerics::emit_checked(
                    body,
                    *op,
                    operand_local(function, param_count, left)?,
                    operand_local(function, param_count, right)?,
                    *kind,
                    output,
                    scratch64,
                    function,
                    instruction
                        .output
                        .ok_or("checked operation lacks an output")?,
                    layout,
                    frame,
                )?;
                return Ok(());
            }
            let checked = matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Subtract
                    | BinaryOp::Multiply
                    | BinaryOp::Divide
                    | BinaryOp::Remainder
                    | BinaryOp::ShiftLeft
                    | BinaryOp::ShiftRight
                    | BinaryOp::Power
            ) && is_integer(&ty);
            let site = traps.site(if checked { instruction.span } else { None });
            emit_binary(
                body,
                *op,
                operand_local(function, param_count, left)?,
                operand_local(function, param_count, right)?,
                &ty,
                output,
                scratch64,
                power_count,
                site,
            )?;
        }
    }
    Ok(())
}

fn is_integer(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Primitive(
            Primitive::I8
                | Primitive::I16
                | Primitive::I32
                | Primitive::I64
                | Primitive::U8
                | Primitive::U16
                | Primitive::U32
                | Primitive::U64
        )
    )
}

fn emit_constant(
    body: &mut wasm_encoder::Function,
    constant: &Constant,
    ty: Type,
) -> Result<(), String> {
    match (constant, ty) {
        (Constant::Unit, Type::Primitive(Primitive::Unit)) => {
            body.instruction(&WasmInstruction::I32Const(0));
        }
        (Constant::Bool(value), Type::Primitive(Primitive::Bool)) => {
            body.instruction(&WasmInstruction::I32Const(i32::from(*value)));
        }
        (Constant::Integer(text), Type::Primitive(kind)) => match kind {
            Primitive::I8 | Primitive::I16 | Primitive::I32 => {
                let value = text
                    .replace('_', "")
                    .parse::<i32>()
                    .map_err(|_| "invalid signed integer constant")?;
                if !integer_fits_signed(kind, value as i128) {
                    return Err(format!("integer constant does not fit {kind:?}"));
                }
                body.instruction(&WasmInstruction::I32Const(value));
            }
            Primitive::U8 | Primitive::U16 | Primitive::U32 | Primitive::Char => {
                let value = text
                    .replace('_', "")
                    .parse::<u32>()
                    .map_err(|_| "invalid unsigned integer constant")?;
                if kind == Primitive::Char && char::from_u32(value).is_none() {
                    return Err("character constant is not a Unicode scalar value".into());
                }
                if kind != Primitive::Char && !integer_fits_unsigned(kind, value as u128) {
                    return Err(format!("integer constant does not fit {kind:?}"));
                }
                body.instruction(&WasmInstruction::I32Const(value as i32));
            }
            Primitive::I64 => {
                let value = text
                    .replace('_', "")
                    .parse::<i64>()
                    .map_err(|_| "invalid signed integer constant")?;
                body.instruction(&WasmInstruction::I64Const(value));
            }
            Primitive::U64 => {
                let value = text
                    .replace('_', "")
                    .parse::<u64>()
                    .map_err(|_| "invalid unsigned integer constant")?;
                body.instruction(&WasmInstruction::I64Const(value as i64));
            }
            _ => return Err(format!("integer constant has non-integer type {kind:?}")),
        },
        (Constant::Float(text), Type::Primitive(Primitive::F32)) => {
            let value = text
                .replace('_', "")
                .parse::<f32>()
                .map_err(|_| "invalid f32 constant")?;
            body.instruction(&WasmInstruction::F32Const(value.into()));
        }
        (Constant::Float(text), Type::Primitive(Primitive::F64)) => {
            let value = text
                .replace('_', "")
                .parse::<f64>()
                .map_err(|_| "invalid f64 constant")?;
            body.instruction(&WasmInstruction::F64Const(value.into()));
        }
        _ => return Err("constant does not match its recorded primitive type".into()),
    }
    Ok(())
}

fn integer_fits_signed(kind: Primitive, value: i128) -> bool {
    match kind {
        Primitive::I8 => i8::try_from(value).is_ok(),
        Primitive::I16 => i16::try_from(value).is_ok(),
        Primitive::I32 => i32::try_from(value).is_ok(),
        _ => false,
    }
}

fn integer_fits_unsigned(kind: Primitive, value: u128) -> bool {
    match kind {
        Primitive::U8 => u8::try_from(value).is_ok(),
        Primitive::U16 => u16::try_from(value).is_ok(),
        Primitive::U32 => u32::try_from(value).is_ok(),
        _ => false,
    }
}

fn compile_terminator(
    body: &mut wasm_encoder::Function,
    terminator: &TerminatorKind,
    function: &Function,
    pc: u32,
    param_count: u32,
    frame: Option<FrameState>,
    layout: &FrameLayout,
    types: &[TypeDef],
) -> Result<(), String> {
    match terminator {
        TerminatorKind::Goto(edge) => {
            emit_edge(
                body,
                function,
                edge.target,
                &edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(1));
        }
        TerminatorKind::Branch {
            condition,
            then_edge,
            else_edge,
        } => {
            emit_operand(body, function, param_count, condition, layout, frame)?;
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_edge(
                body,
                function,
                then_edge.target,
                &then_edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::Else);
            emit_edge(
                body,
                function,
                else_edge.target,
                &else_edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
        }
        TerminatorKind::Switch {
            tag,
            targets,
            default,
            ..
        } => {
            // A compare chain over the tag: each listed variant tests the tag
            // and takes its edge; the default (or, when every variant is
            // listed and there is no default, the last target) is the fallthrough.
            let (tested, fallthrough) = match default {
                Some(edge) => (&targets[..], edge),
                None => {
                    let (last, rest) = targets
                        .split_last()
                        .ok_or("switch has neither targets nor a default")?;
                    (rest, &last.1)
                }
            };
            for (variant, edge) in tested {
                emit_operand(body, function, param_count, tag, layout, frame)?;
                body.instruction(&WasmInstruction::I32Const(*variant as i32));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                emit_edge(
                    body,
                    function,
                    edge.target,
                    &edge.arguments,
                    pc,
                    param_count,
                    layout,
                    frame,
                )?;
                body.instruction(&WasmInstruction::Br(2));
                body.instruction(&WasmInstruction::End);
            }
            emit_edge(
                body,
                function,
                fallthrough.target,
                &fallthrough.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(1));
        }
        TerminatorKind::Return(value) => {
            if let Some(value) = value {
                let ty = value_type(function, value)?;
                if is_aggregate(&ty) {
                    if function.signature.borrowed_result_source.is_some() {
                        let paths = borrowed_string_option_paths(types, layout, &ty)?;
                        let view_parameter = param_count - 1;
                        for (ordinal, path) in paths.iter().enumerate() {
                            // Follow Some payloads to this borrowed String leaf.
                            // A None at any level has no descriptor to re-home.
                            for (base, tag_size, expected_tag, _) in path {
                                emit_operand(body, function, param_count, value, layout, frame)?;
                                if *base != 0 {
                                    body.instruction(&WasmInstruction::I32Const(*base as i32));
                                    body.instruction(&WasmInstruction::I32Add);
                                }
                                let memarg = MemArg {
                                    offset: 0,
                                    align: tag_size.trailing_zeros(),
                                    target: wasm_encoder::MemArgTarget::Memory(0),
                                    ordering: None,
                                };
                                match tag_size {
                                    1 => body.instruction(&WasmInstruction::I32Load8U(memarg)),
                                    2 => body.instruction(&WasmInstruction::I32Load16U(memarg)),
                                    4 => body.instruction(&WasmInstruction::I32Load(memarg)),
                                    _ => return Err("invalid Option tag size".into()),
                                };
                                if *expected_tag == 0 {
                                    body.instruction(&WasmInstruction::I32Eqz);
                                } else {
                                    body.instruction(&WasmInstruction::I32Const(
                                        *expected_tag as i32,
                                    ));
                                    body.instruction(&WasmInstruction::I32Ne);
                                }
                                body.instruction(&WasmInstruction::If(BlockType::Empty));
                            }
                            let (leaf_base, _, _, leaf_payload) =
                                path.last().ok_or("borrowed result Option chain is empty")?;
                            let leaf_offset = leaf_base
                                .checked_add(*leaf_payload)
                                .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                            body.instruction(&WasmInstruction::LocalGet(view_parameter));
                            if ordinal != 0 {
                                body.instruction(&WasmInstruction::I32Const(
                                    (ordinal as u32 * string_descriptor::SIZE) as i32,
                                ));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            emit_operand(body, function, param_count, value, layout, frame)?;
                            if leaf_offset != 0 {
                                body.instruction(&WasmInstruction::I32Const(leaf_offset as i32));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            body.instruction(&WasmInstruction::I32Load(MemArg {
                                offset: 0,
                                align: 2,
                                target: wasm_encoder::MemArgTarget::Memory(0),
                                ordering: None,
                            }));
                            body.instruction(&WasmInstruction::I32Const(
                                string_descriptor::SIZE as i32,
                            ));
                            body.instruction(&WasmInstruction::MemoryCopy {
                                src_mem: 0,
                                dst_mem: 0,
                            });
                            emit_operand(body, function, param_count, value, layout, frame)?;
                            if leaf_offset != 0 {
                                body.instruction(&WasmInstruction::I32Const(leaf_offset as i32));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            body.instruction(&WasmInstruction::LocalGet(view_parameter));
                            if ordinal != 0 {
                                body.instruction(&WasmInstruction::I32Const(
                                    (ordinal as u32 * string_descriptor::SIZE) as i32,
                                ));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            emit_store(body, Primitive::U32);
                            for _ in path {
                                body.instruction(&WasmInstruction::End);
                            }
                        }
                    }
                    // The aggregate pointer precedes the optional descriptor
                    // pointer in the Wasm ABI.
                    let result_parameter = param_count
                        - 1
                        - u32::from(function.signature.borrowed_result_source.is_some());
                    body.instruction(&WasmInstruction::LocalGet(result_parameter));
                    emit_operand(body, function, param_count, value, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(aggregate_bytes(
                        &layout.structs,
                        &ty,
                    )? as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                } else if ty != Type::Primitive(Primitive::Unit) {
                    emit_operand(body, function, param_count, value, layout, frame)?;
                }
            }
            if let Some(frame) = frame {
                frame.restore(body);
            }
            body.instruction(&WasmInstruction::Return);
        }
        TerminatorKind::Unreachable => {
            body.instruction(&WasmInstruction::Unreachable);
        }
    };
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_edge(
    body: &mut wasm_encoder::Function,
    function: &Function,
    target: BlockId,
    arguments: &[Operand],
    pc: u32,
    param_count: u32,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    let parameters = &function.blocks[target.0 as usize].parameters;
    // Stage every argument on the operand stack before assigning any target
    // parameter. This gives block edges parallel-copy semantics, including
    // swaps and loop backedges.
    // Array parameters live in frame cells: their arguments are copied in
    // memory after the scalars are staged, so they take no stack slot.
    let is_array =
        |parameter: &memobits_ir::ValueId| is_aggregate(&function.values[parameter.0 as usize]);
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if !is_array(parameter) {
            emit_operand(body, function, param_count, argument, layout, frame)?;
        }
    }
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if is_array(parameter) {
            let cell = array_cell_of(layout, Slot::Value(parameter.0))?;
            emit_array_copy(body, function, param_count, cell, argument, layout, frame)?;
        }
    }
    for parameter in parameters.iter().rev() {
        if !is_array(parameter) {
            body.instruction(&WasmInstruction::LocalSet(value_local(
                function,
                param_count,
                *parameter,
            )));
        }
    }
    body.instruction(&WasmInstruction::I32Const(target.0 as i32));
    body.instruction(&WasmInstruction::LocalSet(pc));
    Ok(())
}

#[cfg(test)]
mod frame_layout_tests {
    use super::*;
    use memobits_ir::{Block, CanonicalFunction, LoanId, Local, Signature, TypeId};

    #[test]
    fn large_string_tuple_array_layout_does_not_expand_per_element_offsets() {
        let layouts = [StructLayout {
            size: 16,
            align: 8,
            offsets: Vec::new(),
            fields: Vec::new(),
            enum_layout: None,
            error_identity: None,
            has_string_fields: true,
            is_tuple: true,
            is_flat_string_owner: false,
        }];
        let ty = Type::Array {
            element: Box::new(Type::Struct(TypeId(0))),
            len: 1_000_000,
        };

        assert_eq!(
            type_layout(&|id| layouts.get(id as usize), &ty).unwrap(),
            (16_000_000, 8)
        );
    }

    fn fixture(local_types: Vec<Type>, owners: Vec<Source>) -> Function {
        let span = Span {
            source: memobits_diagnostics::SourceId(7),
            start: 3,
            end: 8,
        };
        let locals = local_types
            .iter()
            .enumerate()
            .map(|(index, ty)| Local {
                name: format!("owner_{index}"),
                ty: ty.clone(),
                mutable: true,
                kind: memobits_ir::LocalKind::Ordinary,
                span,
            })
            .collect::<Vec<_>>();
        let mut values = Vec::new();
        let instructions = owners
            .into_iter()
            .enumerate()
            .map(|(index, source)| {
                let inner = match source {
                    Source::Local(local) => local_types
                        .get(local.0 as usize)
                        .cloned()
                        .unwrap_or(Type::Primitive(Primitive::I32)),
                    _ => Type::Primitive(Primitive::I32),
                };
                values.push(Type::Reference {
                    access: memobits_ir::Access::Borrow,
                    inner: Box::new(inner),
                });
                Instruction {
                    span: Some(span),
                    output: Some(memobits_ir::ValueId(index as u32)),
                    kind: InstructionKind::Borrow {
                        loan: LoanId(index as u32),
                        owner: Operand {
                            source,
                            mode: memobits_ir::UseMode::Borrow,
                            span: Some(span),
                        },
                        access: memobits_ir::Access::Borrow,
                    },
                }
            })
            .collect();
        Function {
            path: CanonicalFunction {
                package: "fixture".into(),
                module: vec!["layout".into()],
                name: "test".into(),
            },
            span,
            signature: Signature {
                parameters: vec![],
                result: Box::new(Type::Primitive(Primitive::Unit)),
                borrowed_result_source: None,
            },
            parameter_locals: vec![],
            locals,
            values,
            blocks: vec![Block {
                parameters: vec![],
                instructions,
                terminator: memobits_ir::Terminator {
                    span: Some(span),
                    kind: TerminatorKind::Return(None),
                },
            }],
            entry: BlockId(0),
        }
    }

    #[test]
    fn cells_are_collected_once_and_aligned_by_local_identity() {
        let types = [
            Primitive::I8,
            Primitive::I16,
            Primitive::I32,
            Primitive::I64,
            Primitive::F32,
            Primitive::F64,
        ]
        .into_iter()
        .map(Type::Primitive)
        .collect();
        let owners = vec![
            Source::Local(LocalId(5)),
            Source::Local(LocalId(0)),
            Source::Local(LocalId(3)),
            Source::Local(LocalId(2)),
            Source::Local(LocalId(4)),
            Source::Local(LocalId(1)),
            Source::Local(LocalId(0)),
        ];
        let function = fixture(types, owners);
        let layout = FrameLayout::for_function(&function).unwrap();
        let expected = [
            (0, 0, 1),
            (1, 2, 2),
            (2, 4, 4),
            (3, 8, 8),
            (4, 16, 4),
            (5, 24, 8),
        ];
        assert_eq!(layout.slots.len(), expected.len());
        for (local, offset, size) in expected {
            let slot = layout.slots.get(&local).unwrap();
            assert_eq!((slot.offset, slot.size), (offset, size));
            assert_eq!(slot.offset % slot.align, 0);
        }
        assert_eq!(layout.size, 32);
        let mut ends = layout
            .slots
            .values()
            .map(|slot| slot.offset..slot.offset + slot.size)
            .collect::<Vec<_>>();
        ends.sort_by_key(|range| range.start);
        assert!(ends.windows(2).all(|pair| pair[0].end <= pair[1].start));
        assert!(ends.iter().all(|range| range.end <= layout.size));

        let rebuilt = FrameLayout::for_function(&fixture(
            function
                .locals
                .iter()
                .map(|local| local.ty.clone())
                .collect(),
            vec![
                Source::Local(LocalId(0)),
                Source::Local(LocalId(1)),
                Source::Local(LocalId(2)),
                Source::Local(LocalId(3)),
                Source::Local(LocalId(4)),
                Source::Local(LocalId(5)),
            ],
        ))
        .unwrap();
        assert_eq!(layout, rebuilt);
    }

    #[test]
    fn no_owner_borrows_need_no_frame_and_alignment_is_checked() {
        let function = fixture(vec![Type::Primitive(Primitive::I32)], vec![]);
        assert_eq!(FrameLayout::for_function(&function).unwrap().size, 0);
        assert_eq!(align_up(0, 8), Some(0));
        assert_eq!(align_up(9, 8), Some(16));
        assert_eq!(align_up(u32::MAX, 8), None);
    }

    fn reference(access: memobits_ir::Access, inner: Type) -> Type {
        Type::Reference {
            access,
            inner: Box::new(inner),
        }
    }

    #[test]
    fn reference_handles_reuse_addresses_and_owners_remain_deterministic() {
        use memobits_ir::{Access, ValueId};
        let types = vec![
            Type::Primitive(Primitive::I8),
            reference(Access::Borrow, Type::Primitive(Primitive::I32)),
            Type::Primitive(Primitive::I64),
        ];
        let mut function = fixture(
            types.clone(),
            vec![
                Source::Local(LocalId(2)),
                Source::Local(LocalId(1)),
                Source::Value(ValueId(0)),
                Source::Local(LocalId(0)),
            ],
        );
        function.values[0] = reference(Access::Share, Type::Primitive(Primitive::I16));
        let layout = FrameLayout::for_function(&function).unwrap();
        assert_eq!(
            layout,
            FrameLayout::for_function(&fixture(
                types,
                vec![Source::Local(LocalId(0)), Source::Local(LocalId(2))]
            ))
            .unwrap()
        );
        assert_eq!(layout.slots[&2].offset, 8);
        assert_eq!(layout.size, 16);
    }

    #[test]
    fn unsupported_roots_and_invalid_ids_are_rejected_with_spans() {
        use memobits_ir::{Access, ValueId};
        let primitive = Type::Primitive(Primitive::I32);
        let cases = [
            (
                primitive.clone(),
                Source::Value(ValueId(0)),
                "primitive temporary",
            ),
            (
                primitive.clone(),
                Source::Value(ValueId(99)),
                "out of range",
            ),
            (
                primitive.clone(),
                Source::Local(LocalId(99)),
                "out of range",
            ),
            (
                primitive.clone(),
                Source::Function(FunctionId(0)),
                "function",
            ),
            (
                Type::Primitive(Primitive::Unit),
                Source::Local(LocalId(0)),
                "Unit",
            ),
            (
                reference(Access::Owned, primitive.clone()),
                Source::Local(LocalId(0)),
                "Owned",
            ),
            (
                reference(Access::Borrow, reference(Access::Borrow, primitive)),
                Source::Local(LocalId(0)),
                "nested",
            ),
        ];
        for (ty, source, message) in cases {
            let mut function = fixture(vec![ty.clone()], vec![source]);
            function.values[0] = ty;
            let error = FrameLayout::for_function(&function).unwrap_err();
            assert!(error.message.contains(message), "{error:?}");
            assert_eq!(error.span, Some(function.span));
        }
    }

    #[test]
    fn source_call_reborrows_need_only_owner_cells() {
        let source = "fn read(x: borrow i32) -> i32 { x + 0 } fn relay(x: borrow i32) -> i32 { read(x) } fn main() -> i32 { let x := 1; let r := x.borrow(); read(r) + read(x.borrow()) }";
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let program =
            memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap();
        assert!(memobits_ownership::check_ownership(&program).is_empty());
        let mut saw_local_reborrow = false;
        let mut saw_value_reborrow = false;
        for function in &program.functions {
            let layout = FrameLayout::for_function(function).unwrap();
            if function.path.name == "main" {
                assert_eq!(layout.slots.len(), 1);
                assert_eq!(layout.size, 16);
            } else {
                assert!(layout.slots.is_empty());
                assert_eq!(layout.size, 0);
            }
            for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
                if let InstructionKind::Borrow { owner, .. } = &instruction.kind {
                    match owner.source {
                        Source::Local(local)
                            if matches!(
                                function.locals[local.0 as usize].ty,
                                Type::Reference { .. }
                            ) =>
                        {
                            saw_local_reborrow = true
                        }
                        Source::Value(value)
                            if matches!(
                                function.values[value.0 as usize],
                                Type::Reference { .. }
                            ) =>
                        {
                            saw_value_reborrow = true
                        }
                        _ => {}
                    }
                }
            }
        }
        assert!(saw_local_reborrow);
        assert!(saw_value_reborrow);
        assert!(compile(&program, &BTreeMap::new()).is_ok());
    }
}

#[cfg(test)]
mod activation_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    fn instance(bytes: &[u8]) -> (Store<()>, wasmi::Instance) {
        wasmparser::validate(bytes).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, bytes).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        (store, instance)
    }

    fn sp(store: &Store<()>, instance: wasmi::Instance) -> i32 {
        instance
            .get_global(store, "__test_sp")
            .unwrap()
            .get(store)
            .i32()
            .unwrap()
    }

    #[test]
    fn nested_recursive_and_early_returns_restore_each_activation() {
        let program = lower(
            "fn recurse(n: i32) -> i32 { if n == 0 { return 42; } recurse(n - 1) } fn main() -> i32 { recurse(3) }",
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let wasm =
            encode_with_frame_sizes(&program, &exports, &[16, 32], DEFAULT_STACK_SIZE).unwrap();
        let (mut store, instance) = instance(&wasm);
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        for _ in 0..20 {
            assert_eq!(main.call(&mut store, ()).unwrap(), 42);
            assert_eq!(sp(&store, instance), FRAME_START as i32);
        }
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        let data = memory.data(&store);
        // Main and each recursive invocation retain separate base addresses.
        for base in [16usize, 48, 64, 80, 96] {
            assert_eq!(
                u32::from_le_bytes(data[base..base + 4].try_into().unwrap()),
                base as u32
            );
        }
    }

    #[test]
    fn exhaustion_traps_before_mutation_and_oversized_frames_do_not_wrap() {
        let program =
            lower("fn recurse(n: i32) -> i32 { if n == 0 { 7 } else { recurse(n - 1) } }");
        let exports = BTreeMap::from([("recurse".into(), FunctionId(0))]);
        let wasm = encode_with_frame_sizes(&program, &exports, &[32752], 65520).unwrap();
        let (mut store, instance) = instance(&wasm);
        let recurse = instance
            .get_typed_func::<i32, i32>(&store, "recurse")
            .unwrap();
        assert_eq!(recurse.call(&mut store, 1).unwrap(), 7);
        assert_eq!(sp(&store, instance), 16);
        assert!(recurse.call(&mut store, 2).is_err());
        // Two active frames remain after a trap; failed third entry changed nothing.
        assert_eq!(sp(&store, instance), 65520);
        for size in [65536, u32::MAX] {
            let bytes = encode_with_frame_sizes(&program, &exports, &[size], 65520).unwrap();
            let (mut store, instance) = self::instance(&bytes);
            let recurse = instance
                .get_typed_func::<i32, i32>(&store, "recurse")
                .unwrap();
            assert!(recurse.call(&mut store, 0).is_err());
            assert_eq!(sp(&store, instance), 16);
        }
    }

    #[test]
    fn unit_returns_restore_and_unselected_frames_emit_no_stack() {
        let program = lower("fn helper() { return; } fn main() { helper() }");
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let bytes =
            encode_with_frame_sizes(&program, &exports, &[16, 16], DEFAULT_STACK_SIZE).unwrap();
        let (mut store, instance) = instance(&bytes);
        let main = instance.get_typed_func::<(), ()>(&store, "main").unwrap();
        for _ in 0..3 {
            main.call(&mut store, ()).unwrap();
            assert_eq!(sp(&store, instance), 16);
        }
        let no_roots =
            encode_with_frame_sizes(&program, &BTreeMap::new(), &[16, 16], DEFAULT_STACK_SIZE)
                .unwrap();
        assert!(!wasmparser::Parser::new(0)
            .parse_all(&no_roots)
            .any(|part| matches!(
                part.unwrap(),
                wasmparser::Payload::MemorySection(_) | wasmparser::Payload::GlobalSection(_)
            )));
    }

    #[test]
    fn zero_frame_output_is_identical_and_private_stack_is_unexported() {
        let program = lower("fn main() -> i32 { 42 }");
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let normal = compile(&program, &exports).unwrap();
        assert_eq!(
            normal,
            encode_with_frame_sizes(&program, &exports, &[0], DEFAULT_STACK_SIZE).unwrap()
        );
        assert!(!wasmparser::Parser::new(0)
            .parse_all(&normal)
            .any(|part| matches!(
                part.unwrap(),
                wasmparser::Payload::MemorySection(_) | wasmparser::Payload::GlobalSection(_)
            )));
        let private = encode_frames(&program, &exports, &[16], false, DEFAULT_STACK_SIZE).unwrap();
        let (store, instance) = instance(&private);
        assert!(instance.get_memory(&store, "__test_memory").is_none());
        assert!(instance.get_global(&store, "__test_sp").is_none());
    }
}

#[cfg(test)]
mod struct_layout_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    const MIXED: &str = "type M { a: u8, b: i64, c: bool, d: f32, e: i16 } \
        fn main() -> i32 { let m := M { e: -7, a: 200, d: 1.5, c: true, b: 5000000000 }; 1 }";

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    /// A box is one pointer word where a List is the 12-byte descriptor, in
    /// struct fields, enum payloads and arrays.
    #[test]
    fn a_box_occupies_one_pointer_word_where_a_list_occupies_a_descriptor() {
        let sizes = |source: &str| {
            let program = lower(source);
            struct_layouts(&program.types)
                .unwrap()
                .iter()
                .map(|layout| layout.size)
                .collect::<Vec<_>>()
        };
        let boxed = sizes(
            "use alloc::Box; type B { a: Box<i32>, n: i32 } type C [Some(Box<i64>), Nil] \
             type D { a: array<Box<i32>, 4> } fn main() {}",
        );
        let listed = sizes(
            "use alloc::List; type B { a: List<i32>, n: i32 } type C [Some(List<i64>), Nil] \
             type D { a: array<List<i32>, 4> } fn main() {}",
        );
        // B: 4 + 4 vs 12 + 4; C: tag + payload; D: 4 * 4 vs 4 * 12.
        assert_eq!(boxed[0], 8);
        assert_eq!(listed[0], 16);
        assert_eq!(boxed[1], 8);
        assert_eq!(listed[1], 16);
        assert_eq!(boxed[2], 16);
        assert_eq!(listed[2], 48);
        let (size, align) = type_layout(
            &|_| None,
            &Type::Box(Box::new(Type::Primitive(Primitive::I64))),
        )
        .unwrap();
        assert_eq!((size, align), (box_cell::SIZE, box_cell::ALIGN));
        assert_eq!(size, 4);
    }

    #[test]
    fn fields_use_natural_alignment_in_declaration_order() {
        let program = lower(MIXED);
        let layouts = struct_layouts(&program.types).unwrap();
        assert_eq!(layouts.len(), 1);
        // a: u8 @0, b: i64 @8, c: Bool @16, d: f32 @20, e: i16 @24; size 32, align 8.
        assert_eq!(layouts[0].offsets, [0, 8, 16, 20, 24]);
        assert_eq!(layouts[0].size, 32);
        assert_eq!(layouts[0].align, 8);
        let small = lower("type S { a: u8, b: u16, c: u8 } fn main() {}");
        let layouts = struct_layouts(&small.types).unwrap();
        assert_eq!(layouts[0].offsets, [0, 2, 4]);
        assert_eq!(layouts[0].size, 6);
        assert_eq!(layouts[0].align, 2);
        let empty = lower("type U {} fn main() {}");
        let layouts = struct_layouts(&empty.types).unwrap();
        assert_eq!((layouts[0].size, layouts[0].align), (0, 1));
    }

    #[test]
    fn nested_aggregates_are_laid_out_inline_with_their_own_alignment() {
        let program = lower(
            "type Q { a: u8, b: i64, f: f32, ok: bool } \
             type R { tag: u8, q: Q, xs: array<Q, 2>, last: i16 } \
             type Z { e: array<Q, 0>, n: u8 } \
             type W { g: array<array<R, 2>, 3> } fn main() {}",
        );
        let layouts = struct_layouts(&program.types).unwrap();
        // Q: u8 @0, i64 @8, f32 @16, Bool @20; size 24, align 8.
        assert_eq!((layouts[0].size, layouts[0].align), (24, 8));
        assert_eq!(layouts[0].offsets, [0, 8, 16, 20]);
        // R: u8 @0, Q @8, [Q; 2] @32 (48 bytes), i16 @80; size 88, align 8.
        assert_eq!(layouts[1].offsets, [0, 8, 32, 80]);
        assert_eq!((layouts[1].size, layouts[1].align), (88, 8));
        assert_eq!(
            layouts[1].fields,
            [
                FieldStorage::Primitive(Primitive::U8),
                FieldStorage::Aggregate(24),
                FieldStorage::Aggregate(48),
                FieldStorage::Primitive(Primitive::I16)
            ]
        );
        // A zero-length array of structs is empty but keeps the element alignment.
        assert_eq!(layouts[2].offsets, [0, 0]);
        assert_eq!((layouts[2].size, layouts[2].align), (8, 8));
        // [[R; 2]; 3] is 3 * 2 * 88 bytes.
        assert_eq!(layouts[3].size, 528);
        // Overflow is reported, never wrapped.
        let huge = lower(
            "type P { x: i64 } type A { a: array<array<array<P, 65536>, 65536>, 65536> } fn main() {}",
        );
        assert!(struct_layouts(&huge.types).is_err());
    }

    #[test]
    fn construction_writes_each_field_at_its_offset() {
        let program = lower(MIXED);
        let exports = BTreeMap::from([("main".to_string(), FunctionId(0))]);
        let structs = struct_layouts(&program.types).unwrap();
        let sizes = vec![
            FrameLayout::for_function_in(
                &program.types,
                &structs,
                &program.functions[0],
                DEFAULT_STACK_SIZE,
            )
            .unwrap()
            .size,
        ];
        let wasm = encode_with_frame_sizes(&program, &exports, &sizes, DEFAULT_STACK_SIZE).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        instance
            .get_typed_func::<(), i32>(&store, "main")
            .unwrap()
            .call(&mut store, ())
            .unwrap();
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        let bytes = &memory.data(&store)[FRAME_START as usize..FRAME_START as usize + 32];
        assert_eq!(bytes[0], 200);
        assert_eq!(
            i64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            5_000_000_000
        );
        assert_eq!(bytes[16], 1);
        assert_eq!(f32::from_le_bytes(bytes[20..24].try_into().unwrap()), 1.5);
        assert_eq!(i16::from_le_bytes(bytes[24..26].try_into().unwrap()), -7);
        // Padding is untouched (still zero-initialised memory).
        assert!(bytes[1..8].iter().all(|&b| b == 0));
        assert!(bytes[17..20].iter().all(|&b| b == 0));
        assert!(bytes[26..32].iter().all(|&b| b == 0));
    }
}

#[cfg(test)]
mod enum_layout_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    fn layout_of(source: &str, name: &str) -> StructLayout {
        let program = lower(source);
        let layouts = struct_layouts(&program.types).unwrap();
        let index = program
            .types
            .iter()
            .position(|t| t.path.name == name)
            .unwrap();
        layouts[index].clone()
    }

    fn variants_of(layout: &StructLayout) -> &[VariantLayout] {
        &layout.enum_layout.as_ref().unwrap().variants
    }

    /// Test hook for the missing `match`: run `main` and return the first `len`
    /// bytes of the frame, where the first aggregate local's cell starts.
    fn frame_bytes(source: &str, len: usize) -> Vec<u8> {
        let program = lower(source);
        let exports = BTreeMap::from([("main".to_string(), FunctionId(0))]);
        let structs = struct_layouts(&program.types).unwrap();
        let sizes: Vec<u32> = program
            .functions
            .iter()
            .map(|f| {
                FrameLayout::for_function_in(&program.types, &structs, f, DEFAULT_STACK_SIZE)
                    .unwrap()
                    .size
            })
            .collect();
        let wasm = encode_with_frame_sizes(&program, &exports, &sizes, DEFAULT_STACK_SIZE).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        instance
            .get_typed_func::<(), i32>(&store, "main")
            .unwrap()
            .call(&mut store, ())
            .unwrap();
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        memory.data(&store)[FRAME_START as usize..FRAME_START as usize + len].to_vec()
    }

    #[test]
    fn unit_only_enums_are_just_a_tag() {
        let layout = layout_of("type E [ A, B, C ] fn main() {}", "E");
        assert_eq!((layout.size, layout.align), (1, 1));
        assert_eq!(layout.enum_layout.as_ref().unwrap().tag_size, 1);
        assert!(variants_of(&layout).iter().all(|v| v.offsets.is_empty()));
    }

    #[test]
    fn tag_width_is_the_smallest_that_fits_the_variant_count() {
        let make = |count: usize| {
            let variants = (0..count)
                .map(|i| format!("V{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            layout_of(&format!("type E [ {variants} ] fn main() {{}}"), "E")
        };
        for (count, tag, size) in [
            (1, 1, 1),
            (256, 1, 1),
            (257, 2, 2),
            (300, 2, 2),
            (65536, 2, 2),
        ] {
            let layout = make(count);
            assert_eq!(
                layout.enum_layout.as_ref().unwrap().tag_size,
                tag,
                "{count}"
            );
            assert_eq!((layout.size, layout.align), (size, size), "{count}");
        }
        assert_eq!(make(65537).enum_layout.unwrap().tag_size, 4);
    }

    #[test]
    fn payload_area_follows_the_tag_at_the_maximum_payload_alignment() {
        // tag @0; the widest payload alignment (i64) puts every payload at 8.
        let layout = layout_of("type M [ A(u8), B(u16), C(u8, i64), D ] fn main() {}", "M");
        let variants = variants_of(&layout);
        assert_eq!(variants[0].offsets, [8]);
        assert_eq!(variants[1].offsets, [8]);
        assert_eq!(variants[2].offsets, [8, 16]);
        assert!(variants[3].offsets.is_empty());
        assert_eq!((layout.size, layout.align), (24, 8));
        // A u16 payload starts at 2, not 1.
        let layout = layout_of("type U [ A(u16), B ] fn main() {}", "U");
        assert_eq!(variants_of(&layout)[0].offsets, [2]);
        assert_eq!((layout.size, layout.align), (4, 2));
        // Byte payloads pack right after the tag.
        let layout = layout_of("type T [ A(u8), B(u8, u8) ] fn main() {}", "T");
        assert_eq!(variants_of(&layout)[1].offsets, [1, 2]);
        assert_eq!((layout.size, layout.align), (3, 1));
        // A wide tag shares the area with a narrow payload: tag 2 bytes, u8 at 2.
        let variants = (0..300)
            .map(|i| {
                if i == 0 {
                    "V0(u8)".into()
                } else {
                    format!("V{i}")
                }
            })
            .collect::<Vec<String>>()
            .join(", ");
        let layout = layout_of(&format!("type W [ {variants} ] fn main() {{}}"), "W");
        assert_eq!(variants_of(&layout)[0].offsets, [2]);
        assert_eq!((layout.size, layout.align), (4, 2));
    }

    #[test]
    fn nested_aggregates_use_their_own_size_and_alignment() {
        let layout = layout_of(
            "type P { x: i32, y: i32 } type Shape [ Empty, Circle(f64), Rect(i32, i32), \
             Poly(P, array<u8, 3>) ] fn main() {}",
            "Shape",
        );
        let variants = variants_of(&layout);
        assert_eq!(variants[1].offsets, [8]);
        assert_eq!(variants[2].offsets, [8, 12]);
        assert_eq!(variants[3].offsets, [8, 16]);
        assert_eq!(
            variants[3].fields,
            [FieldStorage::Aggregate(8), FieldStorage::Aggregate(3)]
        );
        // Largest variant is Poly: 16 + 3 = 19, rounded to the alignment 8.
        assert_eq!((layout.size, layout.align), (24, 8));
        // An enum inside an enum, and an array of enums, stride by the enum size.
        let program =
            lower("type In [ X(i16), Y ] type Out [ A(In), B(array<In, 3>) ] fn main() {}");
        let layouts = struct_layouts(&program.types).unwrap();
        assert_eq!((layouts[0].size, layouts[0].align), (4, 2));
        assert_eq!(
            layouts[1].enum_layout.as_ref().unwrap().variants[1].offsets,
            [2]
        );
        assert_eq!((layouts[1].size, layouts[1].align), (14, 2));
    }

    #[test]
    fn layout_arithmetic_is_checked() {
        let program =
            lower("type Huge [ A(array<array<array<i64, 65536>, 65536>, 65536>) ] fn main() {}");
        assert!(struct_layouts(&program.types).is_err());
    }

    #[test]
    fn construction_writes_the_tag_and_the_payload_at_their_offsets() {
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64), Rect(i32, i32) ] \
             fn main() -> i32 { let s := Shape::Rect(7, -9); 1 }",
            16,
        );
        assert_eq!(bytes[0], 2);
        assert_eq!(i32::from_le_bytes(bytes[8..12].try_into().unwrap()), 7);
        assert_eq!(i32::from_le_bytes(bytes[12..16].try_into().unwrap()), -9);
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64), Rect(i32, i32) ] \
             fn main() -> i32 { let s := Shape::Circle(1.5); 1 }",
            16,
        );
        assert_eq!(bytes[0], 1);
        assert_eq!(f64::from_le_bytes(bytes[8..16].try_into().unwrap()), 1.5);
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64) ] fn main() -> i32 { let s := Shape::Empty; 1 }",
            1,
        );
        assert_eq!(bytes[0], 0);
    }

    #[test]
    fn a_300_variant_enum_stores_a_u16_tag() {
        let variants = (0..300)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let bytes = frame_bytes(
            &format!("type Big [ {variants} ] fn main() -> i32 {{ let b := Big::V299; 1 }}"),
            2,
        );
        assert_eq!(u16::from_le_bytes(bytes[0..2].try_into().unwrap()), 299);
    }

    #[test]
    fn nested_payloads_land_inside_the_outer_payload_area() {
        // `In` is 4 bytes (tag @0, i16 @2, align 2); `Out` stores that cell at
        // its own payload offset 2.
        let bytes = frame_bytes(
            "type In [ X(i16), Y ] type Out [ A(In), B(u8) ] \
             fn main() -> i32 { let o := Out::A(In::X(1234)); 1 }",
            8,
        );
        // Out: tag A = 0 @0, In @2 (size 4, align 2): In tag X = 0 @2, i16 @4.
        assert_eq!(bytes[0], 0);
        assert_eq!(bytes[2], 0);
        assert_eq!(i16::from_le_bytes(bytes[4..6].try_into().unwrap()), 1234);
    }
}
