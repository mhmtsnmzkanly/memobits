//! Wasm section encoding, static string table, and traced compilation.
use super::*;

pub(super) fn encode(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    stack_size: u32,
    entry: Option<EntryAdapter>,
    library_adapters: Vec<LibraryAdapter>,
    calls: &[BTreeMap<u32, memobits_ir::Signature>],
    heap_strings: &[memobits_ir::HeapStrings],
    component_abi: bool,
    package_abi: bool,
    fixed_heap_pages: Option<u32>,
    emission: Emission<'_>,
    cache: Option<&mut BodyCache>,
) -> Result<(Vec<u8>, Vec<Span>), String> {
    memobits_diagnostics::compiler_phase!(Encode);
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
        structs,
        false,
        component_abi,
        stack_size,
        entry,
        library_adapters,
        calls,
        heap_strings,
        package_abi,
        fixed_heap_pages,
        emission,
        cache,
    )
}

// Tests may override frame sizes to exercise allocation and restoration
// independently of owner layout.
#[cfg(test)]
pub(super) fn encode_with_frame_sizes(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    sizes: &[u32],
    stack_size: u32,
) -> Result<Vec<u8>, String> {
    encode_frames(program, exports, sizes, true, stack_size)
}

#[cfg(test)]
pub(super) fn encode_frames(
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
        struct_layouts(&program.types)?,
        observe,
        false,
        stack_size,
        None,
        Vec::new(),
        &[],
        &program.heap_strings(),
        false,
        None,
        Emission::Baseline,
        None,
    )
    .map(|(bytes, _)| bytes)
}

/// A pooled static descriptor followed by its payload. Text is validated
/// before emission. Binary handles point at the same layout without claiming
/// UTF-8. Guest code may copy the handle but cannot write the payload.
pub(super) struct StringData<'a> {
    start: Option<u32>,
    offsets: BTreeMap<&'a [u8], u32>,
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
                let mut append = |text: &'a [u8]| -> Result<(), String> {
                    let std::collections::btree_map::Entry::Vacant(entry) =
                        data.offsets.entry(text)
                    else {
                        return Ok(());
                    };
                    let layout_error = match &instruction.kind {
                        InstructionKind::Constant(Constant::Bytes(_)) => {
                            "Embedded bytes exceed the supported Wasm memory size"
                        }
                        _ => "String literals exceed the supported Wasm memory size",
                    };
                    let len = u32::try_from(text.len()).map_err(|_| layout_error)?;
                    let size = string_descriptor::SIZE
                        .checked_add(len)
                        .ok_or(layout_error)?;
                    let descriptor = layout.reserve(size).map_err(|_| layout_error)?;
                    let address = descriptor + string_descriptor::SIZE;
                    data.start.get_or_insert(descriptor);
                    entry.insert(descriptor);
                    data.bytes.extend(string_descriptor::encode(address, len));
                    data.bytes.extend_from_slice(text);
                    Ok(())
                };
                match &instruction.kind {
                    InstructionKind::Constant(Constant::String(text)) => append(text.as_bytes())?,
                    InstructionKind::Constant(Constant::Bytes(bytes)) => append(bytes.as_ref())?,
                    InstructionKind::InitInterpolatedString { parts, .. } => {
                        for part in parts.iter() {
                            if let memobits_ir::InterpolationPart::Text(text) = part {
                                append(text.as_bytes())?;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(data)
    }
}

pub(super) fn encode_frames_traced(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    sizes: &[u32],
    structs: Vec<StructLayout>,
    observe: bool,
    component_abi: bool,
    stack_size: u32,
    entry: Option<EntryAdapter>,
    library_adapters: Vec<LibraryAdapter>,
    calls: &[BTreeMap<u32, memobits_ir::Signature>],
    heap_strings: &[memobits_ir::HeapStrings],
    package_abi: bool,
    fixed_heap_pages: Option<u32>,
    emission: Emission<'_>,
    cache: Option<&mut BodyCache>,
) -> Result<(Vec<u8>, Vec<Span>), String> {
    let optimize_dispatch = matches!(emission, Emission::Optimized);
    let training = matches!(emission, Emission::Training);
    let mut debug_sites = match emission {
        Emission::Debug(sites) => Some(sites),
        _ => None,
    };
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
    if debug_sites.is_some() && selected.iter().any(|f| host_import(f).is_some()) {
        return Err("debug tracing does not support reachable guest imports".into());
    }
    // Optional text uses a length probe followed by a guest-allocated copy.
    use memobits_core::host::{ARGS_MODULE, ENV_MODULE, READ_MODULE};
    let string_input = |function: &Function| match host_import(function) {
        Some((memobits_core::host::HTTP_MODULE, "body")) | Some((ARGS_MODULE, "get")) => Some(1u32),
        Some((ENV_MODULE | READ_MODULE, "get")) => Some(2),
        _ if console_import(function) == Some(ConsoleImport::ReadLine) => Some(0),
        _ => None,
    };
    // `read_into`, `read_line_into` and `write_bytes`: the wrapper passes the array address and
    // its declared byte length to a `(ptr, len) -> i32` import.
    let is_buffer_io =
        |function: &Function| console_import(function).is_some_and(ConsoleImport::is_buffer_io);
    // The virtual console and legacy declarations can reach the same raw
    // operation. Components require unique import names. Keep distinct
    // wrappers for different ownership modes and concrete buffer sizes.
    let mut function_names = cache
        .as_ref()
        .filter(|cache| cache.function_names)
        .map(|_| BTreeMap::<u32, String>::new());
    let mut indices = BTreeMap::new();
    let mut raw_console = BTreeMap::new();
    // Reserve function index zero before assigning any definition,
    // adapter, helper or indirect-call thunk indices.
    let mut import_count = u32::from(debug_sites.is_some());
    if debug_sites.is_some() {
        if let Some(names) = &mut function_names {
            names.insert(0, "memobits:debug::site".into());
        }
    }
    let mut emit_import = BTreeSet::new();
    for (&id, function) in reachable.iter().zip(&selected) {
        let Some((_, name)) = host_import(function) else {
            continue;
        };
        if console_import(function).is_some() {
            if let Some(&index) = raw_console.get(name) {
                indices.insert(id, index);
                continue;
            }
            raw_console.insert(name, import_count);
        }
        emit_import.insert(id);
        indices.insert(id, import_count);
        import_count += if string_input(function).is_some() {
            2
        } else {
            1
        };
    }
    let mut adapter_base = import_count;
    for (&id, function) in reachable.iter().zip(&selected) {
        if host_import(function).is_none() {
            indices.insert(id, adapter_base);
            adapter_base += 1;
        }
    }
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
    let (mut signatures, function_types) = direct_signatures(selected.iter().map(|f| &f.signature));
    // The borrowed erasure path has no indirect calls or per-function rows.
    let mut call_types = vec![HashMap::new(); calls.len()];
    for id in &reachable {
        for (value, signature) in calls.get(*id as usize).into_iter().flatten() {
            let signature = function_values::with_environment(signature);
            let index = signatures
                .iter()
                .position(|known| known == &signature)
                .unwrap_or_else(|| {
                    signatures.push(signature);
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
                signatures.push(signature);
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
            None
        } else {
            Some(wasm_type(&signature.result))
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
        .map(|(index, item)| (&item.alias, adapter_base + index as u32))
        .collect();
    let mut export_section = ExportSection::new();
    for (name, function) in exports {
        let index = if let Some(&index) = adapter_indices.get(name) {
            index
        } else if entry.is_some() && name == entry_abi::ENTRY_EXPORT {
            adapter_base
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
    let export_plans = || {
        exports
            .values()
            .map(|id| abi::ExportPlan::new(&program.functions[id.0 as usize].signature))
    };
    let component_owned_values =
        component_abi && export_plans().any(|plan| plan.component_hooks(program));
    const PACKAGE_MEMORY_EXPORT: &str = "__memobits_package_memory_v1";
    const PACKAGE_RELEASE_EXPORT: &str = "__memobits_package_release_v1";
    const PACKAGE_RESERVE_EXPORT: &str = "__memobits_package_reserve_v1";
    let package_owned_values = (package_abi
        && export_plans().any(|plan| plan.package_hooks(program)))
        || ((component_abi || package_abi)
            && program.functions.iter().any(|function| {
                host_import(function).is_some_and(|(module, _)| is_package_module(module))
                    && abi::ExportPlan::new(&function.signature).package_hooks(program)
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
    let file_output = selected.iter().any(|f| {
        matches!(
            host_import(f),
            Some((
                memobits_core::host::WRITE_MODULE,
                "create" | "delete" | "move" | "rename"
            ))
        )
    });
    let console_text_output = selected
        .iter()
        .any(|function| console_import(function).is_some_and(ConsoleImport::is_text_output));
    let has_string_input = selected
        .iter()
        .any(|function| string_input(function).is_some());
    let console_buffer_io = selected.iter().any(|function| is_buffer_io(function));
    if entry.is_some()
        || !library_adapters.is_empty()
        || component_owned_values
        || package_owned_values
        || file_output
        || console_text_output
        || has_string_input
        || console_buffer_io
    {
        export_section.export(entry_abi::MEMORY_EXPORT, ExportKind::Memory, 0);
    }
    let mut has_list_push = false;
    let mut has_string_append = false;
    let mut has_list_reserve = false;
    let mut has_list_shrink = false;
    let mut needs = interpolation::Needs::default();
    let mut has_interpolation = false;
    let mut has_copy = false;
    for id in &reachable {
        let function = &program.functions[*id as usize];
        for inst in function.blocks.iter().flat_map(|block| &block.instructions) {
            match &inst.kind {
                InstructionKind::ListPush { .. } | InstructionKind::ListInsert { .. } => {
                    has_list_push = true
                }
                InstructionKind::AppendString { .. } => has_string_append = true,
                InstructionKind::ListReserve { .. } | InstructionKind::ListTryReserve { .. } => {
                    has_list_reserve = true
                }
                InstructionKind::ListShrink { .. } => has_list_shrink = true,
                InstructionKind::InitConcatString { .. }
                | InstructionKind::StringSlice { .. }
                | InstructionKind::ValidateUtf8 {
                    construct_string: true,
                    ..
                } => has_copy = true,
                InstructionKind::InitInterpolatedString { parts, .. } => {
                    has_interpolation = true;
                    needs.include(function, parts)?;
                }
                _ => {}
            }
        }
    }
    let use_heap = component_owned_values
        || package_owned_values
        || has_string_input
        || has_list_push
        || has_list_reserve
        || has_list_shrink
        || has_string_append
        || has_interpolation
        || has_copy
        || reachable.iter().any(|id| {
            let facts = &heap_strings[*id as usize];
            !facts.locals.is_empty() || facts.returns_heap_ok
        });
    let heap_helpers = use_heap.then(|| {
        let mut declare = |arity: usize, returns_value: bool| {
            let index = import_count + functions.len();
            functions.function(types.len());
            types.ty().function(
                std::iter::repeat_n(ValType::I32, arity),
                returns_value.then_some(ValType::I32),
            );
            index
        };
        string_heap::Helpers {
            release: declare(1, false),
            reserve: declare(1, true),
            copy: has_copy.then(|| declare(5, true)),
            list_push: has_list_push.then(|| declare(2, true)),
            string_append: has_string_append.then(|| declare(2, true)),
            list_reserve: has_list_reserve.then(|| declare(3, true)),
            list_shrink: has_list_shrink.then(|| declare(2, true)),
        }
    });
    if package_owned_values {
        let heap = heap_helpers.expect("package String signatures require the guest allocator");
        export_section.export(PACKAGE_MEMORY_EXPORT, ExportKind::Memory, 0);
        export_section.export(PACKAGE_RELEASE_EXPORT, ExportKind::Func, heap.release);
        export_section.export(PACKAGE_RESERVE_EXPORT, ExportKind::Func, heap.reserve);
    }
    if component_owned_values {
        let heap = heap_helpers.expect("component String signatures require the guest allocator");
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
        export_section.export(
            "__memobits_component_release",
            ExportKind::Func,
            heap.release,
        );
        export_section.export(
            "__memobits_component_reserve",
            ExportKind::Func,
            heap.reserve,
        );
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
            let index = import_count + functions.len();
            functions.function(types.len());
            types.ty().function([ValType::I32; 3], [ValType::I64]);
            (index, program)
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
    let float_scratch = if needs.float {
        Some(
            static_layout
                .reserve(float_format::SCRATCH_BYTES)
                .map_err(|_| "float formatting scratch exceeds the supported memory size")?,
        )
    } else {
        None
    };
    let mut fmt = interpolation::Helpers::default();
    if needs.integer {
        fmt.integer = Some(import_count + functions.len());
        let first_type = types.len();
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
        functions.function(first_type);
        functions.function(first_type + 1);
    }
    if needs.character {
        fmt.character = Some(import_count + functions.len());
        functions.function(types.len());
        types
            .ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]); // char_write
    }
    if needs.fill {
        fmt.fill = Some(import_count + functions.len());
        functions.function(types.len());
        types.ty().function([ValType::I32; 3], []); // fill_write
    }
    if needs.float {
        fmt.float = Some(import_count + functions.len());
        for (params, results) in float_format::signatures() {
            functions.function(types.len());
            types.ty().function(params, results);
        }
    }
    let has_frames = heap_helpers.is_some()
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
    // Thunks follow the formatters and precede the cleanup helpers.
    let mut thunk_indices: BTreeMap<u32, u32> = BTreeMap::new();
    for (target, type_index) in &thunk_types {
        thunk_indices.insert(*target, import_count + functions.len());
        functions.function(*type_index);
    }
    // Give cyclic and shared owners one release and one move-clear function.
    let cleanup_ids = if heap_helpers.is_some() {
        recursive::cleanup_types(&program.types, &structs)
    } else {
        Vec::new()
    };
    let cleanup_base = import_count + functions.len();
    if !cleanup_ids.is_empty() {
        let type_index = types.len();
        types.ty().function([ValType::I32], []);
        for _ in &cleanup_ids {
            functions.function(type_index);
            functions.function(type_index);
        }
        // The shared drain function takes nothing.
        functions.function(types.len());
        types.ty().function([], []);
    }
    // Worklist kinds are not all known until after drain emission. Place
    // the fixed set of training counters before their dynamic globals.
    let counter_count = if training {
        selected.iter().filter(|f| host_import(f).is_none()).count() as u32
    } else {
        0
    };
    let _recursive_table = recursive::install(cleanup_ids.clone(), cleanup_base, counter_count);
    // `memobits:console.write_str` imports `(ptr: i32, len: i32) -> ()` so the
    // host ABI does not expose Memobits's internal String descriptor layout.
    // Guest callers (direct and indirect) invoke a tiny wrapper that unpacks
    // `(address, length)` from the descriptor and releases owned heap storage
    // after the host call when the allocator is present.
    let write_str_import_type = console_text_output.then(|| {
        let index = types.len();
        types.ty().function([ValType::I32, ValType::I32], []);
        index
    });
    let mut import_section = ImportSection::new();
    if debug_sites.is_some() {
        let index = types.len();
        types.ty().function([ValType::I32], []);
        import_section.import("memobits:debug", "site", EntityType::Function(index));
    }
    // Wrapper bodies must follow the order of their function-section entries:
    // `WriteStr(raw import, owned)` or `StringInput(length import, copy import,
    // payload offset, probe arity)`.
    enum HostWrapper {
        WriteStr(u32, bool),
        FileChange(u32, u32),
        StringInput(u32, u32, u32, u32),
        BufferIo(u32, u32),
    }
    let buffer_io_type = console_buffer_io.then(|| {
        let index = types.len();
        types
            .ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]);
        index
    });
    let mut host_wrappers: Vec<HostWrapper> = Vec::new();

    for ((id, function), type_index) in reachable.iter().zip(&selected).zip(&function_types) {
        if let Some((module, name)) = host_import(function) {
            let emit = emit_import.contains(id);
            // Save the physical import names before wrappers redirect calls.
            if let Some(names) = function_names.as_mut().filter(|_| emit) {
                let raw = indices[id];
                if string_input(function).is_some() {
                    names.insert(raw, format!("{module}::{name}_len"));
                    names.insert(raw + 1, format!("{module}::{name}_copy"));
                } else {
                    names.insert(raw, format!("{module}::{name}"));
                }
            }
            if is_buffer_io(function) {
                let Some(Type::Array { len, .. }) = function
                    .signature
                    .parameters
                    .first()
                    .map(|parameter| &parameter.ty)
                else {
                    return Err("buffer import needs an array parameter".into());
                };
                let raw_import = indices[id];
                if emit {
                    import_section.import(
                        module,
                        name,
                        EntityType::Function(buffer_io_type.unwrap()),
                    );
                }
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                host_wrappers.push(HostWrapper::BufferIo(raw_import, *len));
            } else if let Some(arity) = string_input(function) {
                let length_type = types.len();
                types
                    .ty()
                    .function(vec![ValType::I32; arity as usize], [ValType::I32]);
                let copy_type = types.len();
                types
                    .ty()
                    .function(vec![ValType::I32; arity as usize + 2], []);
                let raw_length = indices[id];
                if emit {
                    import_section.import(
                        module,
                        &format!("{name}_len"),
                        EntityType::Function(length_type),
                    );
                    import_section.import(
                        module,
                        &format!("{name}_copy"),
                        EntityType::Function(copy_type),
                    );
                }
                let Type::Enum(option) = function.signature.result.as_ref() else {
                    return Err("host text input must return string?".into());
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
                host_wrappers.push(HostWrapper::StringInput(
                    raw_length,
                    raw_length + 1,
                    payload,
                    arity,
                ));
            } else if module == memobits_core::host::WRITE_MODULE
                && matches!(name, "create" | "delete" | "move" | "rename")
            {
                let arity = if name == "delete" { 1 } else { 2 };
                let raw = indices[id];
                if emit {
                    let physical = types.len();
                    types
                        .ty()
                        .function(std::iter::repeat_n(ValType::I32, arity * 2), [ValType::I32]);
                    import_section.import(module, name, EntityType::Function(physical));
                }
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                host_wrappers.push(HostWrapper::FileChange(raw, arity as u32));
            } else if console_import(function).is_some_and(ConsoleImport::is_text_output) {
                let raw_import = indices[id];
                if emit {
                    import_section.import(
                        module,
                        name,
                        EntityType::Function(write_str_import_type.unwrap()),
                    );
                }
                let wrapper_index = import_count + functions.len();
                functions.function(*type_index);
                indices.insert(*id, wrapper_index);
                let owned_param = function
                    .signature
                    .parameters
                    .first()
                    .is_some_and(|parameter| parameter.access == memobits_ir::Access::Owned);
                host_wrappers.push(HostWrapper::WriteStr(raw_import, owned_param));
            } else if emit {
                import_section.import(module, name, EntityType::Function(*type_index));
            }
        }
    }
    if let Some(names) = &mut function_names {
        for (&id, &index) in &indices {
            if index >= import_count {
                let path = &program.functions[id as usize].path;
                let name = qualified(&path.package, &path.module, &path.name);
                names.insert(index, name);
            }
        }
        if entry.is_some() {
            names.insert(adapter_base, "adapter::entry".into());
        }
        for (alias, &index) in &adapter_indices {
            names.insert(index, format!("adapter::{alias}"));
        }
        if let Some(heap) = heap_helpers {
            names.insert(heap.release, "heap::release".into());
            names.insert(heap.reserve, "heap::reserve".into());
            for (index, label) in [
                (heap.copy, "heap::copy_ranges"),
                (heap.list_push, "list::push"),
                (heap.string_append, "string::append"),
                (heap.list_reserve, "list::reserve"),
                (heap.list_shrink, "list::shrink"),
            ] {
                if let Some(index) = index {
                    names.insert(index, label.into());
                }
            }
        }
        if let Some((index, _)) = utf8 {
            names.insert(index, "utf8::validate".into());
        }
        if let Some(index) = fmt.integer {
            names.insert(index, "format::int_len".into());
            names.insert(index + 1, "format::int_write".into());
        }
        if let Some(index) = fmt.character {
            names.insert(index, "format::char_write".into());
        }
        if let Some(index) = fmt.fill {
            names.insert(index, "format::fill_write".into());
        }
        if let Some(first) = fmt.float {
            let labels: [&str; float_format::FUNCTION_COUNT as usize] = [
                "big_set",
                "big_mul",
                "big_cmp",
                "big_sub",
                "big_add",
                "big_pow10",
                "float_text",
                "float_write",
            ];
            for (index, label) in (first..).zip(labels) {
                names.insert(index, format!("format::{label}"));
            }
        }
        for (target, &index) in &thunk_indices {
            let name = format!("thunk::{}", names[&indices[target]]);
            names.insert(index, name);
        }
        let mut next = cleanup_base;
        for &id in &cleanup_ids {
            let path = &program.types[id as usize].path;
            let name = qualified(&path.package, &path.module, &path.name);
            names.insert(next, format!("release::{name}"));
            names.insert(next + 1, format!("clear::{name}"));
            next += 2;
        }
        if !cleanup_ids.is_empty() {
            names.insert(next, "cleanup::drain".into());
        }
        debug_assert!(names.keys().copied().eq(0..import_count + functions.len()));
    }
    let mut cache = cache.map(|cache| {
        cache.begin(&reachable, program);
        // Only immutable context read by compile_function is shared. Changing
        // any layout, import index, helper index or static offset invalidates
        // the generation. Body-specific data is checked below.
        let declarations = program
            .functions
            .iter()
            .map(|f| (&f.path, &f.signature))
            .collect::<Vec<_>>();
        let shared = cache::key((
            (
                &program.types,
                declarations,
                &indices,
                &slots,
                &strings.offsets,
            ),
            (
                stack_size,
                observe,
                optimize_dispatch,
                component_abi,
                package_abi,
                fixed_heap_pages,
                has_frames,
            ),
            (
                heap_helpers,
                utf8.map(|(index, _)| index),
                fmt,
                // Float helpers and thunks can shift cleanup calls without
                // changing the index of the first integer formatter.
                (!cleanup_ids.is_empty()).then_some((cleanup_base, &cleanup_ids)),
            ),
        ));
        (cache, shared)
    });
    let mut code = CodeSection::new();
    let mut traps = Traps {
        global: if has_frames { TRAP_GLOBAL } else { 0 },
        spans: Vec::new(),
    };
    // Training always reserves the trap slot, even for trap-free bodies.
    // This fixes the first counter index before trap sites are discovered.
    let mut counters = Vec::with_capacity(counter_count as usize);
    let counter_base = traps.global + 1 + if heap_helpers.is_some() { 2 } else { 0 };
    let mut scratch = EmissionScratch::default();
    let empty_calls = BTreeMap::new();
    let empty_types = HashMap::new();
    for id in &reachable {
        if host_import(&program.functions[*id as usize]).is_some() {
            continue;
        }
        let function = &program.functions[*id as usize];
        let indirect_calls = calls.get(*id as usize).unwrap_or(&empty_calls);
        let local_types = call_types.get(*id as usize).unwrap_or(&empty_types);
        let borrowed_result_calls = borrowed_result_calls(program, function, indirect_calls);
        let first_site = traps.spans.len();
        let fingerprint = cache.as_ref().map(|(_, shared)| {
            let ordered_calls = local_types.iter().collect::<BTreeMap<_, _>>();
            let mut borrowed = borrowed_result_calls.iter().copied().collect::<Vec<_>>();
            borrowed.sort_unstable();
            let mut heap = heap_strings[*id as usize]
                .locals
                .iter()
                .map(|v| v.0)
                .collect::<Vec<_>>();
            heap.sort_unstable();
            cache::key((
                shared,
                *id,
                function,
                ordered_calls,
                borrowed,
                heap,
                sizes[*id as usize],
                first_site,
                traps.global,
            ))
        });
        if let (Some((store, _)), Some(key)) = (&mut cache, fingerprint) {
            if store.replay(*id, key, &mut code, &mut traps) {
                continue;
            }
        }
        let body = compile_function(
            &mut scratch,
            program,
            function,
            &indices,
            &FunctionValues {
                slots: &slots,
                calls: local_types,
                borrowed_result_calls: &borrowed_result_calls,
            },
            sizes[*id as usize],
            observe,
            optimize_dispatch,
            debug_sites.as_deref_mut(),
            training.then(|| {
                let index = counter_base + counters.len() as u32;
                counters.push((*id, index));
                index
            }),
            &structs,
            stack_size,
            &strings.offsets,
            &heap_strings[*id as usize].locals,
            heap_helpers,
            utf8,
            fmt,
            &mut traps,
        )?;
        if let (Some((store, _)), Some(key)) = (&mut cache, fingerprint) {
            let bytes = body.into_raw_body();
            code.raw(&bytes);
            store.record(*id, key, bytes, &traps.spans[first_site..]);
        } else {
            code.function(&body);
        }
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
    if let Some(heap) = heap_helpers {
        code.function(&string_heap::releaser(heap_table));
        code.function(&string_heap::reserve(
            heap_table,
            fixed_heap_pages.is_some(),
        ));
        if heap.copy.is_some() {
            code.function(&string_heap::copy_ranges(heap.reserve));
        }
        let list_heap = list_descriptor::Heap {
            reserve: heap.reserve,
            release: heap.release,
            header_bytes: string_heap::HEADER_BYTES,
            max_memory_bytes: (memory::MAX_PAGES * memory::PAGE_BYTES) as i64,
            load_capacity: string_heap::load_capacity,
        };
        if heap.list_push.is_some() {
            code.function(&list_descriptor::append(list_heap));
        }
        if heap.string_append.is_some() {
            code.function(&string_heap::append(heap.reserve, heap.release));
        }
        if heap.list_reserve.is_some() {
            code.function(&list_descriptor::reserve_with_tail_growth(
                list_heap,
                string_heap::extend_list_tail,
            ));
        }
        if heap.list_shrink.is_some() {
            code.function(&list_descriptor::shrink(list_heap));
        }
    }
    if utf8.is_some() {
        code.function(&utf8::validator());
    }
    if fmt.integer.is_some() {
        code.function(&interpolation::int_len());
        code.function(&interpolation::int_write());
    }
    if fmt.character.is_some() {
        code.function(&interpolation::char_write());
    }
    if fmt.fill.is_some() {
        code.function(&interpolation::fill_write());
    }
    if let (Some(first), Some(scratch)) = (fmt.float, float_scratch) {
        for function in float_format::functions(first, scratch) {
            code.function(&function);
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
    for id in &cleanup_ids {
        for release in [true, false] {
            code.function(&recursive::body(
                &program.types,
                &structs,
                *id,
                release,
                heap_helpers,
            )?);
        }
    }
    if !cleanup_ids.is_empty() {
        code.function(&recursive::drain(&program.types, &structs, heap_helpers)?);
    }
    for host_wrapper in host_wrappers {
        match host_wrapper {
            HostWrapper::StringInput(raw_length, raw_copy, payload, arity) => {
                // args and env take a single logical parameter before the
                // hidden result. The environment key is a borrowed descriptor.
                let result = u32::from(arity != 0);
                let length = result + 1;
                let block = result + 2;
                let reserve = heap_helpers
                    .ok_or("host text input requires the guest allocator")?
                    .reserve;
                let mut wrapper = WasmFunction::new([(2, ValType::I32)]);
                let tag_arg = memory_arg(Primitive::U8);
                let push_key = |wrapper: &mut wasm_encoder::Function| {
                    if arity != 0 {
                        wrapper.instruction(&WasmInstruction::LocalGet(0));
                        if arity == 2 {
                            string_descriptor::load_address(wrapper);
                            wrapper.instruction(&WasmInstruction::LocalGet(0));
                            string_descriptor::load_length(wrapper);
                        }
                    }
                };
                push_key(&mut wrapper);
                wrapper.instruction(&WasmInstruction::Call(raw_length));
                wrapper.instruction(&WasmInstruction::LocalTee(length));
                wrapper.instruction(&WasmInstruction::I32Const(0));
                wrapper.instruction(&WasmInstruction::I32LtS);
                wrapper.instruction(&WasmInstruction::If(BlockType::Empty));
                wrapper.instruction(&WasmInstruction::LocalGet(result));
                wrapper.instruction(&WasmInstruction::I32Const(1));
                wrapper.instruction(&WasmInstruction::I32Store8(tag_arg));
                wrapper.instruction(&WasmInstruction::Else);
                wrapper.instruction(&WasmInstruction::LocalGet(length));
                wrapper.instruction(&WasmInstruction::Call(reserve));
                wrapper.instruction(&WasmInstruction::LocalTee(block));
                wrapper.instruction(&WasmInstruction::I32Eqz);
                wrapper.instruction(&WasmInstruction::If(BlockType::Empty));
                wrapper.instruction(&WasmInstruction::Unreachable);
                wrapper.instruction(&WasmInstruction::End);
                push_key(&mut wrapper);
                wrapper.instruction(&WasmInstruction::LocalGet(block));
                wrapper.instruction(&WasmInstruction::I32Const(string_heap::HEADER_BYTES));
                wrapper.instruction(&WasmInstruction::I32Add);
                wrapper.instruction(&WasmInstruction::LocalGet(length));
                wrapper.instruction(&WasmInstruction::Call(raw_copy));
                for (store, value) in [(0, 0u32), (1, 1), (2, 2)] {
                    // Descriptor fields: address, byte length, allocation (block header).
                    wrapper.instruction(&WasmInstruction::LocalGet(result));
                    wrapper.instruction(&WasmInstruction::I32Const(payload as i32));
                    wrapper.instruction(&WasmInstruction::I32Add);
                    match value {
                        0 => {
                            wrapper.instruction(&WasmInstruction::LocalGet(block));
                            wrapper
                                .instruction(&WasmInstruction::I32Const(string_heap::HEADER_BYTES));
                            wrapper.instruction(&WasmInstruction::I32Add);
                            string_descriptor::store_address(&mut wrapper);
                        }
                        1 => {
                            wrapper.instruction(&WasmInstruction::LocalGet(length));
                            string_descriptor::store_length(&mut wrapper);
                        }
                        _ => {
                            wrapper.instruction(&WasmInstruction::LocalGet(block));
                            string_descriptor::store_allocation(&mut wrapper);
                        }
                    }
                    let _ = store;
                }
                wrapper.instruction(&WasmInstruction::LocalGet(result));
                wrapper.instruction(&WasmInstruction::I32Const(0));
                wrapper.instruction(&WasmInstruction::I32Store8(tag_arg));
                wrapper.instruction(&WasmInstruction::End);
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
            HostWrapper::BufferIo(raw_import, len) => {
                let mut wrapper = WasmFunction::new([]);
                wrapper.instruction(&WasmInstruction::LocalGet(0));
                wrapper.instruction(&WasmInstruction::I32Const(len as i32));
                wrapper.instruction(&WasmInstruction::Call(raw_import));
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
            HostWrapper::FileChange(raw, arity) => {
                let mut wrapper = WasmFunction::new([]);
                for i in 0..arity {
                    wrapper.instruction(&WasmInstruction::LocalGet(i));
                    string_descriptor::load_address(&mut wrapper);
                    wrapper.instruction(&WasmInstruction::LocalGet(i));
                    string_descriptor::load_length(&mut wrapper);
                }
                wrapper.instruction(&WasmInstruction::Call(raw));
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
                    if let Some(heap) = heap_helpers {
                        wrapper.instruction(&WasmInstruction::LocalGet(0));
                        string_descriptor::load_allocation(&mut wrapper);
                        wrapper.instruction(&WasmInstruction::Call(heap.release));
                    }
                }
                wrapper.instruction(&WasmInstruction::End);
                code.function(&wrapper);
            }
        }
    }
    // Check sites may exist without any frame (pure arithmetic), so the trap
    // record needs a global of its own then.
    let has_traps = training || heap_helpers.is_some() || !traps.spans.is_empty();
    if has_traps {
        export_section.export(TRAP_EXPORT, ExportKind::Global, traps.global);
    }
    let mut memories = MemorySection::new();
    let mut globals = GlobalSection::new();
    let has_memory = has_frames
        || entry.is_some()
        || !library_adapters.is_empty()
        || strings.start.is_some()
        || file_output
        || console_text_output
        || has_string_input;
    let import_memory = component_abi
        && (file_output || console_text_output || has_string_input || console_buffer_io);
    let static_pages = static_layout.pages();
    let memory_pages = if heap_helpers.is_some() {
        if let Some(heap_pages) = fixed_heap_pages {
            if heap_pages == 0 {
                return Err("fixed heap capacity must reserve at least one 64 KiB page when the program allocates".into());
            }
            static_pages
                .checked_add(u64::from(heap_pages))
                .filter(|pages| *pages <= memory::MAX_PAGES)
                .ok_or("fixed heap capacity exceeds the supported Wasm memory size")?
        } else {
            memory::MAX_PAGES
        }
    } else {
        static_pages
    };
    if has_memory {
        if debug_sites.is_some() {
            export_section.export(DEBUG_MEMORY, ExportKind::Memory, 0);
        }
        let initial_pages = if fixed_heap_pages.is_some() {
            memory_pages
        } else {
            static_pages
        };
        let ty = MemoryType {
            minimum: initial_pages,
            maximum: Some(memory_pages),
            memory64: false,
            shared: false,
            page_size_log2: None,
        };
        if import_memory {
            import_section.import("memobits:adapter", "memory", EntityType::Memory(ty));
        } else {
            memories.memory(ty);
        }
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
    let heap_global = GlobalType {
        val_type: ValType::I32,
        mutable: true,
        shared: false,
    };
    if heap_helpers.is_some() {
        // Concat always has a String frame cell and an allocation trap site.
        debug_assert!(has_frames && has_traps);
        let heap_start = if fixed_heap_pages.is_some() {
            (static_pages * memory::PAGE_BYTES) as u32
        } else {
            align_up(static_layout.end(), string_heap::BLOCK_ALIGN)
                .ok_or("heap start exceeds Wasm32 address space")?
        };
        globals.global(heap_global, &ConstExpr::i32_const(heap_start as i32));
        globals.global(heap_global, &ConstExpr::i32_const(0));
    }
    debug_assert_eq!(counters.len(), counter_count as usize);
    for (id, index) in counters {
        debug_assert_eq!(globals.len(), index);
        export_section.export(&training_counter(FunctionId(id)), ExportKind::Global, index);
        globals.global(
            GlobalType {
                val_type: ValType::I64,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i64_const(0),
        );
    }
    if heap_helpers.is_some() {
        // One worklist head per deferred container and element type.
        for _ in 0..recursive::head_count() {
            globals.global(heap_global, &ConstExpr::i32_const(0));
        }
    }
    #[cfg(test)]
    if observe && use_heap {
        export_section.export(
            "__test_cursor",
            ExportKind::Global,
            string_heap::CURSOR_GLOBAL,
        );
        export_section.export("__test_large", ExportKind::Global, string_heap::FREE_GLOBAL);
        export_section.export("__test_classes", ExportKind::Global, globals.len());
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: false,
                shared: false,
            },
            &ConstExpr::i32_const(heap_table as i32),
        );
    }
    let mut module = Module::new();
    module.section(&types);
    if !import_section.is_empty() {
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
    if has_memory && !import_memory {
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
    if let Some(names) = function_names {
        let mut map = wasm_encoder::NameMap::new();
        for (index, name) in names {
            map.append(index, &name);
        }
        let mut section = wasm_encoder::NameSection::new();
        section.functions(&map);
        module.section(&section);
    }
    Ok((module.finish(), traps.spans))
}

fn qualified(package: &str, module: &[String], name: &str) -> String {
    std::iter::once(package)
        .chain(module.iter().map(String::as_str))
        .chain(std::iter::once(name))
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join("::")
        .replace('\0', "$")
}

// Keep the common small table linear. For diverse signatures the auxiliary
// index borrows the IR and never determines the order of emitted types.
fn direct_signatures<'a>(
    input: impl ExactSizeIterator<Item = &'a memobits_ir::Signature>,
) -> (Vec<memobits_ir::Signature>, Vec<u32>) {
    const LINEAR_LIMIT: usize = 16;
    let mut distinct = Vec::new();
    let mut ids = Vec::with_capacity(input.len());
    let mut index = HashMap::new();
    for signature in input {
        let existing = if distinct.len() < LINEAR_LIMIT {
            distinct
                .iter()
                .position(|known| *known == signature)
                .map(|i| i as u32)
        } else {
            index.get(signature).copied()
        };
        let id = existing.unwrap_or_else(|| {
            let id = distinct.len() as u32;
            distinct.push(signature);
            if distinct.len() == LINEAR_LIMIT {
                index.extend(distinct.iter().enumerate().map(|(i, s)| (*s, i as u32)));
            } else if distinct.len() > LINEAR_LIMIT {
                index.insert(signature, id);
            }
            id
        });
        ids.push(id);
    }
    (distinct.into_iter().cloned().collect(), ids)
}

#[test]
fn signature_indices_follow_first_encounter_across_the_lookup_transition() {
    let inputs = (0..40)
        .chain((0..40).rev())
        .map(|id| memobits_ir::Signature {
            parameters: Vec::new(),
            result: Box::new(Type::Struct(memobits_ir::TypeId(id))),
            borrowed_result_source: None,
        })
        .collect::<Vec<_>>();
    for n in [0, 1, 15, 16, 17, 80] {
        let (types, ids) = direct_signatures(inputs[..n].iter());
        assert_eq!(types, inputs[..n.min(40)]);
        for (i, id) in ids.into_iter().enumerate() {
            assert_eq!(
                id as usize,
                inputs.iter().position(|v| *v == inputs[i]).unwrap()
            );
        }
    }
}
