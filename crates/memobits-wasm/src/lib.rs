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
    InstructionKind, LocalId, LocalKind, Operand, Primitive, Program, Source, StringSearchMode,
    TerminatorKind, Type, TypeDef, TypeDefKind, UnaryOp, UseMode, ValueId,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, CustomSection, DataSection, ElementSection, Elements,
    EntityType, ExportKind, ExportSection, Function as WasmFunction, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Instruction as WasmInstruction, MemArg,
    MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection, ValType,
};

pub mod abi;
mod abi_support;
mod arrays;
mod box_cell;
mod cache;
mod emit;
mod entry_adapter;
mod module_encode;
use abi_support::*;
pub use cache::{BodyCache, BuildFingerprint};
use emit::*;
use module_encode::*;
mod frame_layout;
mod host_imports;
use frame_layout::*;
use host_imports::{console_import, host_import, is_package_module, ConsoleImport};
mod fixed_list_parameters;
mod fixed_string_sizes;
mod float_format;
mod function_values;
mod interpolation;
mod layout;
use memobits_core::list_descriptor;
mod memory;
use entry_adapter::{
    component_outcome_has_string_error, outcome_entry, EntryAdapter, LibraryAdapter,
};
mod numerics;
mod operations;
mod recursive;
use memobits_core::string_descriptor;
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

/// Default stack size in bytes (1 MiB), matching `[host.<name>].stack_size`.
pub const DEFAULT_STACK_SIZE: u32 = 1024 * 1024;

/// Reserved low addresses: address zero stays unused and the stack begins at
/// this offset.
pub const RESERVED_BYTES: u32 = 16;

/// Backend settings. The experimental ABI is not stable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompileOptions {
    /// Stack size in bytes; a non-zero multiple of 16 that fits a 32-bit memory.
    pub stack_size: u32,
    /// Fixed number of heap pages reserved above static data. `None` keeps the
    /// growable heap used by the raw backend APIs.
    pub fixed_heap_pages: Option<u32>,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            stack_size: DEFAULT_STACK_SIZE,
            fixed_heap_pages: None,
        }
    }
}

/// First address after the stack. An outcome entry places its return cell
/// here. `None` when the layout does not fit 32-bit memory.
pub fn static_data_start(stack_size: u32) -> Option<u32> {
    align_up(RESERVED_BYTES.checked_add(stack_size)?, 16)
}

/// Estimate a fixed heap for statically sized List, Box and String allocations
/// reachable from `exports`. The estimate includes the
/// allocator's size-class rounding and each block header. It sums requests even
/// when they occur in exclusive branches, so it may overestimate. Unknown
/// requests are omitted; callers should retain the one-page minimum fallback.
/// This does not prove that arbitrary later growth or unrelated heap operations fit.
pub fn estimate_fixed_heap_pages(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> Result<u32, String> {
    let mut reachable = BTreeSet::new();
    let mut pending = exports.values().copied().collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        if !reachable.insert(id.0) {
            continue;
        }
        let function = program
            .functions
            .get(id.0 as usize)
            .ok_or_else(|| "export references a missing function".to_owned())?;
        for block in &function.blocks {
            for instruction in &block.instructions {
                match &instruction.kind {
                    InstructionKind::Call {
                        callee:
                            Operand {
                                source: Source::Function(target),
                                ..
                            },
                        ..
                    }
                    | InstructionKind::Constant(Constant::Function(target)) => {
                        pending.push(*target);
                    }
                    InstructionKind::ClosureNew {
                        function: target, ..
                    } => {
                        pending.push(*target);
                    }
                    _ => {}
                }
            }
        }
    }

    let mut requests = Vec::new();
    let mut parameter_requests = HashMap::<FunctionId, Vec<(usize, &Type)>>::new();
    let mut alias_requests = HashMap::<FunctionId, Vec<(LocalId, &Type)>>::new();
    for function_id in &reachable {
        let function = &program.functions[*function_id as usize];
        for local in &function.locals {
            match (&local.kind, &local.ty) {
                (LocalKind::ListCapacityRequest(capacity), Type::List(element)) => {
                    requests.push((*capacity, element.as_ref().clone(), false));
                }
                (LocalKind::ListCapacityParameter(index), Type::List(element)) => {
                    parameter_requests
                        .entry(FunctionId(*function_id))
                        .or_default()
                        .push((*index, element));
                }
                (LocalKind::ListCapacityLocal(local), Type::List(element)) => {
                    if !function.locals.get(local.0 as usize).is_some_and(|source| {
                        !source.mutable && source.ty == Type::Primitive(Primitive::U32)
                    }) {
                        return Err("List capacity alias references an invalid local".into());
                    }
                    alias_requests
                        .entry(FunctionId(*function_id))
                        .or_default()
                        .push((*local, element));
                }
                (
                    LocalKind::ListCapacityRequest(_)
                    | LocalKind::ListCapacityParameter(_)
                    | LocalKind::ListCapacityLocal(_),
                    _,
                ) => return Err("List capacity metadata is attached to a non-List local".into()),
                _ => {}
            }
        }
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let InstructionKind::ListPush { target, .. } = &instruction.kind {
                    if let Some(Type::Box(element)) = function
                        .locals
                        .get(target.0 as usize)
                        .map(|local| &local.ty)
                    {
                        requests.push((1, element.as_ref().clone(), true));
                    }
                }
            }
        }
    }
    if !parameter_requests.is_empty() || !alias_requests.is_empty() {
        requests.extend(
            fixed_list_parameters::requests(
                program,
                &reachable,
                &parameter_requests,
                &alias_requests,
            )
            .into_iter()
            .map(|(capacity, element)| (capacity, element, false)),
        );
    }
    let string_requests =
        fixed_string_sizes::requests(program, &reachable.iter().copied().collect::<Vec<_>>());
    if requests.is_empty() && string_requests.is_empty() {
        return Ok(1);
    }

    let mut structs = vec![None; program.types.len()];
    let mut bytes = 0u64;
    for (capacity, element, is_box) in requests {
        if capacity == 0 {
            continue;
        }
        layout::nested_struct_layouts(&program.types, &element, &mut structs, &mut Vec::new())?;
        let (stride, _) = layout::type_layout(
            &|id| structs.get(id as usize).and_then(Option::as_ref),
            &element,
        )?;
        if stride == 0 && !is_box {
            continue;
        }
        let required = u64::from(capacity)
            .checked_mul(u64::from(stride))
            .ok_or_else(|| "known heap request exceeds the supported heap size".to_owned())?;
        let block = allocator_block_size(required)?;
        bytes = bytes
            .checked_add(u64::from(block) + u64::from(string_heap::HEADER_BYTES as u32))
            .ok_or_else(|| "known heap requests exceed the supported heap size".to_owned())?;
    }
    for required in string_requests {
        let block = allocator_block_size(required)?;
        bytes = bytes
            .checked_add(u64::from(block) + u64::from(string_heap::HEADER_BYTES as u32))
            .ok_or_else(|| "known heap requests exceed the supported heap size".to_owned())?;
    }
    let pages = bytes
        .checked_add(memory::PAGE_BYTES - 1)
        .ok_or_else(|| "known heap requests exceed the supported heap size".to_owned())?
        / memory::PAGE_BYTES;
    let pages = pages.max(1);
    u32::try_from(pages)
        .ok()
        .filter(|pages| *pages <= 65_534)
        .ok_or_else(|| "known heap requests exceed the supported fixed heap page limit".into())
}

fn allocator_block_size(request: u64) -> Result<u32, String> {
    const CLASS_LIMIT: u64 = 1 << 16;
    if request == 0 {
        return Ok(4);
    }
    if request > CLASS_LIMIT {
        let aligned = request
            .checked_add(3)
            .ok_or_else(|| "known heap request exceeds the supported heap size".to_owned())?
            & !3;
        return u32::try_from(aligned)
            .map_err(|_| "known heap request exceeds the supported heap size".into());
    }
    let aligned = request
        .checked_add(3)
        .ok_or_else(|| "known heap request exceeds the supported heap size".to_owned())?
        & !3;
    if aligned <= 32 {
        return Ok(aligned.max(4) as u32);
    }
    let shift = (63 - (aligned - 1).leading_zeros() as u64) - 2;
    let class = ((aligned - 1) >> shift) + 1;
    u32::try_from(class << shift)
        .map_err(|_| "known heap request exceeds the supported heap size".into())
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
    compile_core(program, Output::Library(exports), options, ExportAbi::Bare)
}

/// Compile an application entry without package or Component adapters.
pub fn compile_application_traced(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_core(
        program,
        Output::Application(entry),
        options,
        ExportAbi::Bare,
    )
}

/// Select the public roots independently of their external representation.
pub enum Output<'a> {
    Application(FunctionId),
    Library(&'a BTreeMap<String, FunctionId>),
    /// Standalone owners stay in one trusted instance, never in a package graph.
    Session(&'a BTreeMap<String, FunctionId>),
}

/// Decide which hooks the core module must expose before encoding it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportAbi {
    Bare,
    Package,
    Component,
}

/// Inline storage requirements for instance-local owners, indexed by IR type ID.
pub fn session_extents(program: &Program) -> Result<Vec<(u32, u32)>, String> {
    let erased = function_values::erase(program);
    Ok(struct_layouts(&erased.program.types)?
        .iter()
        .map(|s| (s.size, s.align))
        .collect())
}

fn core_layouts(types: &[TypeDef]) -> Result<Vec<StructLayout>, Vec<Diagnostic>> {
    layout::located_layouts(types).map_err(|(message, span)| vec![diagnostic(message, Some(span))])
}

/// Check Core aggregate layouts and internal record signatures before emission.
/// This does not check export adapters, frames or individual instructions.
pub fn core_layout_diagnostics(program: &Program) -> Vec<Diagnostic> {
    match program.validated() {
        Ok(checked) => record_diagnostics(checked.program()),
        Err(errors) => invalid_ir(program, errors),
    }
}

/// The editor already holds an immutable, structurally checked revision.
pub fn revision_layout_diagnostics(
    revision: &memobits_ownership::CheckedRevision,
) -> Vec<Diagnostic> {
    record_diagnostics(revision.program())
}

fn record_diagnostics(program: &Program) -> Vec<Diagnostic> {
    let types = function_values::layout_types(program);
    let layouts = match core_layouts(&types) {
        Ok(layouts) => layouts,
        Err(errors) => return errors,
    };
    program
        .functions
        .iter()
        .filter_map(|function| validation::record_signature_error(&types, &layouts, function))
        .collect()
}

/// Apply the same structural and ownership gates before and after IR passes.
pub fn validate_input(program: &Program) -> Result<(), Vec<Diagnostic>> {
    validate_revision(program, None)
}

/// Use the same diagnostic mapping for a pass pipeline's borrowed baseline.
/// Final emission always calls the independent full gate.
pub fn validate_revision(
    program: &Program,
    cache: Option<&mut memobits_ownership::OwnershipCache<'_>>,
) -> Result<(), Vec<Diagnostic>> {
    let result = match cache {
        Some(cache) => cache.validate(program),
        None => program
            .validated()
            .map(memobits_ownership::check_validated_ownership),
    };
    let ownership = result.map_err(|errors| invalid_ir(program, errors))?;
    if !ownership.is_empty() {
        return Err(ownership);
    }
    Ok(())
}

fn validated_emission(
    program: &Program,
) -> Result<memobits_ir::ValidatedHeap<'_>, Vec<Diagnostic>> {
    let facts = program
        .validated_heap()
        .map_err(|errors| invalid_ir(program, errors))?;
    let ownership = memobits_ownership::check_validated_ownership(facts.checked());
    if !ownership.is_empty() {
        return Err(ownership);
    }
    Ok(facts)
}

fn invalid_ir(program: &Program, errors: Vec<memobits_ir::ValidationError>) -> Vec<Diagnostic> {
    errors
        .into_iter()
        .map(|error| {
            let span = error
                .function
                .and_then(|id| program.functions.get(id.0 as usize))
                .map(|function| function.span);
            diagnostic(format!("invalid IR: {}", error.message), span)
        })
        .collect()
}

/// Emit one validated core module and its trap spans. A Component builder
/// can wrap these bytes using the selected canonical adapter hooks.
pub fn compile_core(
    program: &Program,
    output: Output<'_>,
    options: &CompileOptions,
    abi: ExportAbi,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_core_cached(program, output, options, abi, None)
}

/// Reuse matching function encodings after the ordinary validation gates.
pub fn compile_core_cached(
    program: &Program,
    output: Output<'_>,
    options: &CompileOptions,
    abi: ExportAbi,
    cache: Option<&mut BodyCache>,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_with_dispatch(program, output, options, abi, cache, Emission::Baseline)
}

/// Enable direct dense switch dispatch and adjacent block fallthrough.
pub fn compile_core_optimized(
    program: &Program,
    output: Output<'_>,
    options: &CompileOptions,
    abi: ExportAbi,
    cache: Option<&mut BodyCache>,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_with_dispatch(program, output, options, abi, cache, Emission::Optimized)
}

/// Private training modules are transient and must never enter the artifact cache.
/// Each reachable IR definition exports an i64 entry count keyed by FunctionId.
pub fn compile_training(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Compiled, Vec<Diagnostic>> {
    compile_with_dispatch(
        program,
        Output::Application(entry),
        options,
        ExportAbi::Bare,
        None,
        Emission::Training,
    )
}

pub fn training_counter(id: FunctionId) -> String {
    format!("__mb_training_{}", id.0)
}

/// Emit an uncached, bare module for a private debugger. The sole import
/// is `memobits:debug.site(i32)`, whose argument indexes the returned spans.
/// When present, linear memory is exported as `__mb_debug_memory`.
pub fn compile_debug(
    program: &Program,
    output: Output<'_>,
    options: &CompileOptions,
) -> Result<(Compiled, Vec<Span>), Vec<Diagnostic>> {
    if matches!(&output, Output::Library(exports) if exports.contains_key(DEBUG_MEMORY)) {
        return Err(vec![diagnostic("reserved debug memory export name", None)]);
    }
    let mut sites = Vec::new();
    let compiled = compile_with_dispatch(
        program,
        output,
        options,
        ExportAbi::Bare,
        None,
        Emission::Debug(&mut sites),
    )?;
    Ok((compiled, sites))
}

const DEBUG_MEMORY: &str = "__mb_debug_memory";

enum Emission<'a> {
    Baseline,
    Optimized,
    Training,
    Debug(&'a mut Vec<Span>),
}

fn compile_with_dispatch(
    program: &Program,
    output: Output<'_>,
    options: &CompileOptions,
    abi: ExportAbi,
    cache: Option<&mut BodyCache>,
    emission: Emission<'_>,
) -> Result<Compiled, Vec<Diagnostic>> {
    let session = matches!(output, Output::Session(_));
    if session && abi != ExportAbi::Package {
        return Err(vec![diagnostic(
            "session exports require standalone Core output",
            None,
        )]);
    }
    let entry_exports;
    let (exports, application) = match output {
        Output::Application(entry) => {
            entry_exports = BTreeMap::from([(entry_abi::ENTRY_EXPORT.into(), entry)]);
            (&entry_exports, true)
        }
        Output::Library(exports) | Output::Session(exports) => (exports, false),
    };
    let component_abi = abi == ExportAbi::Component;
    let package_abi = abi == ExportAbi::Package;
    let stack_size = options.stack_size;
    let Some(mut static_layout) = StaticLayout::new(stack_size) else {
        return Err(vec![diagnostic(
            format!(
                "invalid stack size {stack_size}: it must be a non-zero multiple of 16 bytes that fits a 32-bit memory"
            ),
            None,
        )]);
    };
    let validated = validated_emission(program)?;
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
    let heap_strings = validated.strings();
    let erased = function_values::erase(program);
    #[cfg(debug_assertions)]
    function_values::verify_erasure(program, &erased);
    let calls = erased.calls;
    let program = erased.program.as_ref();
    let structs = core_layouts(&program.types)?;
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
            if session {
                let valid = |ty: &Type| match ty {
                    Type::Struct(id) => {
                        program.borrowed_string_option_count(ty) == 0
                            && structs.get(id.0 as usize).is_some_and(|s| s.size != 0)
                    }
                    Type::Primitive(
                        Primitive::I32 | Primitive::U32 | Primitive::F32 | Primitive::F64,
                    ) => true,
                    Type::List(element) | Type::Array { element, .. } => matches!(
                        element.as_ref(),
                        Type::Primitive(Primitive::U8 | Primitive::U32 | Primitive::F64)
                    ),
                    _ => false,
                };
                let sig = &function.signature;
                if sig.borrowed_result_source.is_some()
                    || sig.parameters.iter().any(|p| !valid(&p.ty))
                    || !matches!(sig.result.as_ref(), Type::Primitive(Primitive::Unit))
                        && !valid(&sig.result)
                {
                    errors.push(diagnostic(
                        "unsupported session signature or borrowed result",
                        Some(function.span),
                    ));
                }
                continue;
            }
            if application
                && !component_abi
                && function.signature.parameters.is_empty()
                && function.signature.borrowed_result_source.is_none()
                && !matches!(*function.signature.result, Type::Primitive(_))
            {
                let encoded = if *function.signature.result == Type::String {
                    let metadata = entry_abi::Metadata::owned_string();
                    Some((
                        metadata.size,
                        metadata.encode().expect("valid string entry"),
                    ))
                } else {
                    entry_adapter::aggregate_entry_layout(
                        program,
                        &structs,
                        &function.signature.result,
                        0,
                    )
                    .and_then(|layout| Some((layout.size, layout.encode()?)))
                };
                if let Some((size, metadata)) = encoded {
                    let Ok(address) =
                        static_layout.reserve_aligned(size, entry_abi::RESULT_ALIGNMENT)
                    else {
                        errors.push(diagnostic(
                            "Application result exceeds guest memory",
                            Some(function.span),
                        ));
                        continue;
                    };
                    entry = Some(EntryAdapter {
                        address,
                        size,
                        metadata,
                        static_layout,
                    });
                    continue;
                }
            }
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
            let unsupported_list = |ty: &Type| {
                matches!(ty, Type::List(_))
                    && !(component_abi
                        && (component_list_supported(ty) || abi::row_list(program, ty))
                        || package_abi && !application && package_list_supported(program, ty))
            };
            if function
                .signature
                .parameters
                .iter()
                .any(|p| unsupported_list(&p.ty))
                || unsupported_list(&function.signature.result)
            {
                errors.push(diagnostic(
                    if component_abi {
                        "Component list exports require supported primitive, String or public record elements"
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
                    if package_abi && !application {
                        package_record_error(program, function.signature.parameters.iter().map(|p| &p.ty), "take")
                    } else {
                        "Wasm exported signatures cannot take structs or struct references; the external struct ABI is not defined".into()
                    },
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
                    if package_abi && !application {
                        package_record_error(program, [function.signature.result.as_ref()], "return")
                    } else {
                        "Wasm exported signatures cannot return structs; the external struct ABI is not defined".into()
                    },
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
                            || package_abi
                                && !application
                                && package_list_supported(program, &p.ty)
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
                                    || abi::row_list(program, &p.ty)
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
                            || package_list_supported(program, &function.signature.result)
                            || package_record_supported(program, &function.signature.result)
                            || package_enum_supported(program, &function.signature.result)
                            || function.signature.borrowed_result_source.is_some()
                            || package_array_supported(program, &function.signature.result)))
                    && !(component_abi
                        && (*function.signature.result == Type::String
                            || component_list_supported(&function.signature.result)
                            || abi::row_list(program, &function.signature.result)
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
        if let Some((module, operation)) = host_import(function) {
            let parameters = &function.signature.parameters;
            let owned = |index: usize, ty: Type| {
                parameters.get(index).is_some_and(|parameter| {
                    parameter.access == memobits_ir::Access::Owned && parameter.ty == ty
                })
            };
            let matches_capability = match console_import(function) {
                Some(ConsoleImport::WriteI32) => {
                    parameters.len() == 1
                        && owned(0, Type::Primitive(Primitive::I32))
                        && function.signature.result.as_ref() == &Type::Primitive(Primitive::Unit)
                }
                Some(ConsoleImport::ReadScalar | ConsoleImport::Granted) => {
                    parameters.is_empty()
                        && function.signature.result.as_ref() == &Type::Primitive(Primitive::U32)
                }
                Some(ConsoleImport::IsTerminal) => {
                    parameters.len() == 1
                        && owned(0, Type::Primitive(Primitive::U32))
                        && function.signature.result.as_ref() == &Type::Primitive(Primitive::U32)
                }
                Some(
                    ConsoleImport::WriteScalar | ConsoleImport::WriteByte | ConsoleImport::Flush,
                ) => {
                    parameters.len() == 1
                        && owned(0, Type::Primitive(Primitive::U32))
                        && function.signature.result.as_ref() == &Type::Primitive(Primitive::Unit)
                }
                Some(ConsoleImport::WriteStr | ConsoleImport::WriteError) => {
                    parameters.len() == 1
                        && parameters[0].ty == Type::String
                        && matches!(
                            parameters[0].access,
                            memobits_ir::Access::Owned | memobits_ir::Access::Borrow
                        )
                        && function.signature.result.as_ref() == &Type::Primitive(Primitive::Unit)
                }
                Some(
                    capability @ (ConsoleImport::ReadInto
                    | ConsoleImport::ReadLineInto
                    | ConsoleImport::WriteBytes),
                ) => {
                    let result = if capability != ConsoleImport::ReadLineInto {
                        Primitive::U32
                    } else {
                        Primitive::I32
                    };
                    parameters.len() == 1
                        && parameters[0].access
                            == if capability == ConsoleImport::WriteBytes {
                                memobits_ir::Access::Borrow
                            } else {
                                memobits_ir::Access::Share
                            }
                        && matches!(&parameters[0].ty, Type::Array { element, .. }
                                if **element == Type::Primitive(Primitive::U8))
                        && function.signature.result.as_ref() == &Type::Primitive(result)
                }
                Some(ConsoleImport::ReadLine) => {
                    parameters.is_empty()
                        && matches!(function.signature.result.as_ref(),
                                Type::Enum(id) if program.types.get(id.0 as usize)
                                    .is_some_and(|definition| definition.is_string_option()))
                }
                None => {
                    use memobits_core::host::{
                        ARGS_MODULE, ENV_MODULE, MONOTONIC_MODULE, RANDOM_MODULE, READ_MODULE,
                        WALL_MODULE, WRITE_MODULE,
                    };
                    let optional_text = matches!(function.signature.result.as_ref(),
                        Type::Enum(id) if program.types.get(id.0 as usize).is_some_and(|d|d.is_string_option()));
                    match (module, operation) {
                        (WALL_MODULE, "unix_ms") | (MONOTONIC_MODULE, "elapsed_ns") => {
                            parameters.is_empty()
                                && *function.signature.result == Type::Primitive(Primitive::I64)
                        }
                        (RANDOM_MODULE, "next_u32")
                        | (
                            memobits_core::host::HTTP_MODULE
                            | memobits_core::host::CUSTOM_MODULE
                            | ARGS_MODULE
                            | ENV_MODULE
                            | READ_MODULE
                            | WRITE_MODULE
                            | WALL_MODULE
                            | MONOTONIC_MODULE
                            | RANDOM_MODULE,
                            "granted",
                        )
                        | (ARGS_MODULE, "count") => {
                            parameters.is_empty()
                                && *function.signature.result == Type::Primitive(Primitive::U32)
                        }
                        (memobits_core::host::CUSTOM_MODULE, _) => {
                            let scalar = |ty: &Type| {
                                matches!(
                                    ty,
                                    Type::Primitive(
                                        Primitive::I32
                                            | Primitive::I64
                                            | Primitive::F32
                                            | Primitive::F64
                                    )
                                )
                            };
                            parameters.len() <= 16
                                && parameters.iter().all(|p| {
                                    p.access == memobits_ir::Access::Owned && scalar(&p.ty)
                                })
                                && (scalar(&function.signature.result)
                                    || *function.signature.result
                                        == Type::Primitive(Primitive::Unit))
                        }
                        (memobits_core::host::HTTP_MODULE, "start" | "poll" | "close") => {
                            parameters.len() == 1
                                && owned(0, Type::Primitive(Primitive::U32))
                                && *function.signature.result == Type::Primitive(Primitive::U32)
                        }
                        (memobits_core::host::HTTP_MODULE, "body") | (ARGS_MODULE, "get") => {
                            optional_text
                                && parameters.len() == 1
                                && owned(0, Type::Primitive(Primitive::U32))
                        }
                        (WRITE_MODULE, op @ ("create" | "rename" | "move" | "delete")) => {
                            parameters.len() == if op == "delete" { 1 } else { 2 }
                                && parameters.iter().all(|p| {
                                    p.ty == Type::String && p.access == memobits_ir::Access::Borrow
                                })
                                && *function.signature.result == Type::Primitive(Primitive::U32)
                        }
                        (ENV_MODULE | READ_MODULE, "get") => {
                            optional_text
                                && parameters.len() == 1
                                && parameters[0].ty == Type::String
                                && parameters[0].access == memobits_ir::Access::Borrow
                        }
                        _ => false,
                    }
                }
            };
            let matches_binary_package = is_package_module(module)
                && module.len() > host_imports::PACKAGE_MODULE_PREFIX.len()
                && parameters.iter().all(|parameter| {
                    (parameter.access == memobits_ir::Access::Owned
                        && (parameter.ty == Type::String
                            || package_list_supported(program, &parameter.ty)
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
                    || package_list_supported(program, &function.signature.result)
                    || package_record_supported(program, &function.signature.result)
                    || package_enum_supported(program, &function.signature.result)
                    || function.signature.borrowed_result_source.is_some()
                    || package_array_supported(program, &function.signature.result)
                    || matches!(function.signature.result.as_ref(), Type::Primitive(primitive) if *primitive != Primitive::Unit));
            if !matches_capability && !matches_binary_package {
                errors.push(diagnostic(
                    "unsupported typed host import; expected a declared Memobits package function or a supported provider operation",
                    Some(function.span),
                ));
            }
        }
        let uses = value_use_counts(function);
        validate_string_struct_borrows(program, function, &structs, &uses, &mut errors);
        let aliases = construction_aliases(function, |index| uses[index]);
        if let Err(error) =
            FrameLayout::with_aliases(&program.types, &structs, function, stack_size, &aliases)
        {
            errors.push(diagnostic(error.message, error.span));
        }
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
                            && (!matches!(
                                access,
                                memobits_ir::Access::Borrow | memobits_ir::Access::Share
                            ) || !field_addr_rooted_at_local(
                                function,
                                base.source,
                                *access,
                            )) =>
                    {
                        errors.push(diagnostic(
                            "a String struct field reference must be rooted in a compatible local owner",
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
        heap_strings,
        component_abi,
        package_abi,
        options.fixed_heap_pages,
        emission,
        cache,
    )
    .map(|(bytes, trap_sites)| Compiled { bytes, trap_sites })
    .map_err(|message| vec![diagnostic(message, None)])
}

/// String field references must stay rooted in an owner with compatible
/// access, including through nested aggregate projections.
fn field_addr_rooted_at_local(
    function: &Function,
    source: Source,
    access: memobits_ir::Access,
) -> bool {
    fn rooted(
        function: &Function,
        source: Source,
        access: memobits_ir::Access,
        producers: &HashMap<memobits_ir::ValueId, &Instruction>,
        visited: &mut HashSet<memobits_ir::ValueId>,
    ) -> bool {
        match source {
            Source::Local(local) => function.locals.get(local.0 as usize).is_some_and(|value| {
                access == memobits_ir::Access::Borrow
                    || value.mutable
                    || matches!(
                        &value.ty,
                        Type::Reference {
                            access: memobits_ir::Access::Share,
                            ..
                        }
                    )
            }),
            Source::Value(value) if visited.insert(value) => {
                let result = producers.get(&value).is_some_and(|instruction| {
                    let (InstructionKind::FieldAddr {
                        base,
                        access: actual,
                        ..
                    }
                    | InstructionKind::ElementAddr {
                        base,
                        access: actual,
                        ..
                    }
                    | InstructionKind::VariantAddr {
                        base,
                        access: actual,
                        ..
                    }) = &instruction.kind
                    else {
                        return false;
                    };
                    *actual == access && rooted(function, base.source, access, producers, visited)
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
    rooted(function, source, access, &producers, &mut HashSet::new())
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
        Type::Reference { inner, .. } => match inner.as_ref() {
            Type::Array { element, len } if **element == Type::Primitive(Primitive::U8) => {
                Some(*len)
            }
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

fn align_up(value: u32, align: u32) -> Option<u32> {
    debug_assert!(align.is_power_of_two());
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
}

fn wasm_type(ty: &Type) -> ValType {
    match ty {
        // Unit has no exported slot but occupies an internal i32 sentinel.
        Type::Primitive(p) => abi::primitive_abi(*p).core.unwrap_or(ValType::I32),
        Type::Function(_) => unreachable!("unsupported function type checked before encoding"),
        Type::Reference { .. } | Type::EmbeddedBytes => ValType::I32,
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

#[cfg(test)]
mod tests;
