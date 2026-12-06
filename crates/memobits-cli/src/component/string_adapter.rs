//! Core adapter for owned Memobits String values at a canonical WIT boundary.

use memobits_ir::{Function, Primitive, Type, TypeDef, TypeDefKind};
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function as WasmFunction, FunctionSection,
    ImportSection, Instruction as I, MemArg, MemoryType, Module, TypeSection, ValType,
};

const MAIN_IMPORT: u32 = 0;
const RELEASE_IMPORT: u32 = 1;
const RESERVE_IMPORT: u32 = 2;
const HEADER_BYTES: i32 = 8;
const STRING_DESCRIPTOR_BYTES: i32 = 12;

pub(super) struct Adapter {
    pub bytes: Vec<u8>,
    pub has_string_parameter: bool,
    pub has_string_result: bool,
}

pub(super) fn encode(
    function: &Function,
    memory: MemoryType,
    types: &[TypeDef],
) -> Result<Adapter, String> {
    let borrowed_source = function.signature.borrowed_result_source;
    if function
        .signature
        .parameters
        .iter()
        .enumerate()
        .any(|(index, parameter)| {
            parameter.access != memobits_ir::Access::Owned
                && !(borrowed_source == Some(index) && parameter.ty == Type::String)
        })
    {
        return Err("component String parameters must be owned, except for the declared borrowed String result source".into());
    }

    let has_string_parameter = function
        .signature
        .parameters
        .iter()
        .any(|parameter| parameter.ty == Type::String);
    let borrowed_string_result = borrowed_source.is_some();
    let borrowed_result_depth = if borrowed_string_result {
        borrowed_string_option_depth(types, &function.signature.result)
            .ok_or("borrowed String result is not a nested Option chain")?
    } else {
        0
    };
    let has_string_result = *function.signature.result == Type::String || borrowed_string_result;

    let core_parameters = function
        .signature
        .parameters
        .iter()
        .map(|parameter| core_type(&parameter.ty))
        .collect::<Result<Vec<_>, _>>()?;
    let mut imported_parameters = core_parameters.clone();
    if *function.signature.result == Type::String {
        imported_parameters.push(ValType::I32);
    } else if borrowed_string_result {
        imported_parameters.extend([ValType::I32; 2]);
    }
    let imported_results = match function.signature.result.as_ref() {
        Type::Primitive(Primitive::Unit) | Type::String => Vec::new(),
        Type::Enum(_) if borrowed_string_result => Vec::new(),
        ty => vec![core_type(ty)?],
    };

    let mut parameters = Vec::new();
    for parameter in &function.signature.parameters {
        if parameter.ty == Type::String {
            parameters.extend([ValType::I32, ValType::I32]);
        } else {
            parameters.push(core_type(&parameter.ty)?);
        }
    }
    let results = match function.signature.result.as_ref() {
        Type::String | Type::Enum(_) if has_string_result => vec![ValType::I32],
        Type::Primitive(Primitive::Unit) => Vec::new(),
        ty => vec![core_type(ty)?],
    };

    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function(imported_parameters, imported_results); // inner.main
    types.ty().function([ValType::I32], []); // inner.release
    types.ty().function([ValType::I32], [ValType::I32]); // inner.reserve
    types.ty().function(parameters.clone(), results.clone()); // adapter.main
    if has_string_parameter {
        types.ty().function([ValType::I32; 4], [ValType::I32]); // cabi_realloc
    }
    if has_string_result {
        types.ty().function([ValType::I32], []); // post-return
    }
    module.section(&types);

    let mut imports = ImportSection::new();
    imports.import("inner", "memory", EntityType::Memory(memory));
    imports.import("inner", "main", EntityType::Function(0));
    imports.import("inner", "release", EntityType::Function(1));
    imports.import("inner", "reserve", EntityType::Function(2));
    module.section(&imports);

    let mut functions = FunctionSection::new();
    let mut next_type = 3;
    functions.function(next_type);
    next_type += 1;
    if has_string_parameter {
        functions.function(next_type);
        next_type += 1;
    }
    if has_string_result {
        functions.function(next_type);
    }
    module.section(&functions);

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("main", ExportKind::Func, 3);
    if has_string_parameter {
        exports.export("cabi_realloc", ExportKind::Func, 4);
    }
    if has_string_result {
        exports.export(
            "post-return",
            ExportKind::Func,
            3 + u32::from(has_string_parameter) + 1,
        );
    }
    module.section(&exports);

    let mut code = CodeSection::new();
    code.function(&adapter_body(
        function,
        has_string_result,
        borrowed_string_result,
        borrowed_result_depth,
    )?);
    if has_string_parameter {
        code.function(&realloc_body());
    }
    if has_string_result {
        code.function(&post_return_body(
            borrowed_string_result,
            borrowed_result_depth,
        ));
    }
    module.section(&code);

    let bytes = module.finish();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .map_err(|error| format!("invalid String adapter core module: {error}"))?;
    Ok(Adapter {
        bytes,
        has_string_parameter,
        has_string_result,
    })
}

fn adapter_body(
    function: &Function,
    has_string_result: bool,
    borrowed_result: bool,
    borrowed_result_depth: u32,
) -> Result<WasmFunction, String> {
    if borrowed_result {
        return borrowed_result_body(function, borrowed_result_depth);
    }
    let string_parameters: Vec<_> = function
        .signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| (parameter.ty == Type::String).then_some(index))
        .collect();
    let mut flat_parameter = 0u32;
    let mut string_parameter_flat = Vec::new();
    for parameter in &function.signature.parameters {
        if parameter.ty == Type::String {
            string_parameter_flat.push((flat_parameter, flat_parameter + 1));
            flat_parameter += 2;
        } else {
            flat_parameter += 1;
        }
    }
    let parameter_count = function
        .signature
        .parameters
        .iter()
        .map(|parameter| if parameter.ty == Type::String { 2 } else { 1 })
        .sum::<u32>();
    let descriptor_locals = string_parameters.len() as u32;
    let descriptor_base = parameter_count;
    let data_block_local = descriptor_base + descriptor_locals;
    let result_block_local = data_block_local + 1;
    let result_value_local = result_block_local + 1;

    let mut locals = Vec::new();
    if descriptor_locals > 0 {
        locals.push((descriptor_locals, ValType::I32));
    }
    locals.push((2, ValType::I32));
    let result_type = function.signature.result.as_ref();
    if let Type::Primitive(primitive) = result_type {
        if *primitive != Primitive::Unit {
            locals.push((1, core_type(result_type)?));
        }
    }
    let mut body = WasmFunction::new(locals);

    // Convert each canonical (pointer, length) pair into an owned Memobits
    // String descriptor. The guest allocator owns the copied bytes.
    let mut string_ordinal = 0u32;
    for (parameter_index, parameter) in function.signature.parameters.iter().enumerate() {
        if parameter.ty != Type::String {
            continue;
        }
        let (source, length) = string_parameter_flat[parameter_index];
        body.instructions()
            .i32_const(STRING_DESCRIPTOR_BYTES)
            .call(RESERVE_IMPORT)
            .local_tee(descriptor_base + string_ordinal)
            .i32_eqz()
            .if_(wasm_encoder::BlockType::Empty)
            .unreachable()
            .end();

        body.instructions()
            .local_get(length)
            .call(RESERVE_IMPORT)
            .local_tee(data_block_local)
            .i32_eqz()
            .if_(wasm_encoder::BlockType::Empty)
            .unreachable()
            .end();

        body.instructions()
            .local_get(data_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .local_get(source)
            .local_get(length)
            .memory_copy(0, 0);

        // descriptor.address = block + header, descriptor.length = len,
        // descriptor.allocation = block.
        for (offset, value) in [
            (0, (data_block_local, HEADER_BYTES)),
            (4, (length, 0)),
            (8, (data_block_local, 0)),
        ] {
            body.instructions()
                .local_get(descriptor_base + string_ordinal)
                .i32_const(HEADER_BYTES)
                .i32_add();
            body.instructions().local_get(value.0);
            if value.1 != 0 {
                body.instructions().i32_const(value.1).i32_add();
            }
            body.instruction(&I::I32Store(memarg(offset)));
        }
        string_ordinal += 1;
    }

    if has_string_result {
        body.instructions()
            .i32_const(STRING_DESCRIPTOR_BYTES)
            .call(RESERVE_IMPORT)
            .local_tee(result_block_local)
            .i32_eqz()
            .if_(wasm_encoder::BlockType::Empty)
            .unreachable()
            .end();
    }

    let mut flat_parameter = 0u32;
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        if parameter.ty == Type::String {
            body.instructions()
                .local_get(descriptor_base + index_of_string(&string_parameters, index) as u32)
                .i32_const(HEADER_BYTES)
                .i32_add();
            flat_parameter += 2;
        } else {
            body.instruction(&I::LocalGet(flat_parameter));
            flat_parameter += 1;
        }
    }
    if has_string_result {
        body.instructions()
            .local_get(result_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add();
    }
    body.instruction(&I::Call(MAIN_IMPORT));

    if has_string_result {
        // The canonical ABI represents the flattened `(ptr, len)` result
        // indirectly. Return the address of the first two descriptor fields;
        // post-return receives this address for cleanup.
    } else if !matches!(result_type, Type::Primitive(Primitive::Unit)) {
        body.instruction(&I::LocalSet(result_value_local));
    }

    // The callee owns the copied Memobits strings. The adapter releases the
    // canonical input buffers and its temporary descriptor cells.
    for (source, _) in &string_parameter_flat {
        body.instructions()
            .local_get(*source)
            .if_(wasm_encoder::BlockType::Empty)
            .local_get(*source)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end();
    }
    for local in 0..string_parameters.len() as u32 {
        body.instructions()
            .local_get(descriptor_base + local)
            .call(RELEASE_IMPORT);
    }

    match result_type {
        Type::String => {
            body.instructions()
                .local_get(result_block_local)
                .i32_const(HEADER_BYTES)
                .i32_add();
        }
        Type::Primitive(Primitive::Unit) => {}
        _ => {
            body.instruction(&I::LocalGet(result_value_local));
        }
    };
    body.instruction(&I::End);
    Ok(body)
}

fn index_of_string(strings: &[usize], parameter: usize) -> usize {
    strings
        .iter()
        .position(|index| *index == parameter)
        .expect("String parameter has a descriptor local")
}

fn realloc_body() -> WasmFunction {
    const OLD_PTR: u32 = 0;
    const OLD_SIZE: u32 = 1;
    const ALIGN: u32 = 2;
    const NEW_SIZE: u32 = 3;
    const BLOCK: u32 = 4;
    const NEW_PTR: u32 = 5;
    const COPY_LEN: u32 = 6;
    let mut body = WasmFunction::new([(3, ValType::I32)]);

    body.instructions()
        .local_get(ALIGN)
        .i32_eqz()
        .local_get(ALIGN)
        .i32_const(4)
        .i32_gt_u()
        .i32_or()
        .if_(wasm_encoder::BlockType::Empty)
        .unreachable()
        .end();

    body.instructions()
        .local_get(NEW_SIZE)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Result(ValType::I32));
    body.instructions()
        .local_get(OLD_PTR)
        .if_(wasm_encoder::BlockType::Empty)
        .local_get(OLD_PTR)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .i32_const(0)
        .else_()
        .local_get(NEW_SIZE)
        .call(RESERVE_IMPORT)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_set(NEW_PTR)
        .local_get(OLD_SIZE)
        .local_get(NEW_SIZE)
        .i32_lt_u()
        .if_(wasm_encoder::BlockType::Result(ValType::I32))
        .local_get(OLD_SIZE)
        .else_()
        .local_get(NEW_SIZE)
        .end()
        .local_set(COPY_LEN)
        .local_get(OLD_PTR)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Empty)
        .else_()
        .local_get(NEW_PTR)
        .local_get(OLD_PTR)
        .local_get(COPY_LEN)
        .memory_copy(0, 0)
        .local_get(OLD_PTR)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(NEW_PTR)
        .end();
    body.instruction(&I::End);
    body
}

fn post_return_body(borrowed_result: bool, borrowed_depth: u32) -> WasmFunction {
    if borrowed_result {
        let mut body = WasmFunction::new([(1, ValType::I32)]);
        for depth in 0..borrowed_depth {
            body.instructions()
                .local_get(0)
                .i32_load8_u(byte_memarg((depth * 4) as u64))
                .if_(wasm_encoder::BlockType::Empty);
        }
        body.instructions()
            .local_get(0)
            .i32_load(memarg((borrowed_depth * 4) as u64))
            .local_tee(1)
            .if_(wasm_encoder::BlockType::Empty)
            .local_get(1)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end();
        for _ in 0..borrowed_depth {
            body.instruction(&I::End);
        }
        body.instructions()
            .local_get(0)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end();
        return body;
    }
    const STRING_BLOCK: u32 = 2;
    let mut body = WasmFunction::new([(2, ValType::I32)]);
    body.instructions()
        .local_get(0)
        .i32_load(memarg(8))
        .local_tee(STRING_BLOCK)
        .if_(wasm_encoder::BlockType::Empty)
        .local_get(STRING_BLOCK)
        .call(RELEASE_IMPORT)
        .end()
        .local_get(0)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end();
    body
}

fn borrowed_result_body(function: &Function, borrowed_depth: u32) -> Result<WasmFunction, String> {
    let source_index = function
        .signature
        .borrowed_result_source
        .ok_or("borrowed result adapter lacks its source parameter")?;
    let string_parameters = function
        .signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| (parameter.ty == Type::String).then_some(index))
        .collect::<Vec<_>>();
    let mut flat_parameter = 0u32;
    let mut string_parameter_flat = vec![None; function.signature.parameters.len()];
    let mut parameter_starts = vec![0u32; function.signature.parameters.len()];
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        parameter_starts[index] = flat_parameter;
        if parameter.ty == Type::String {
            string_parameter_flat[index] = Some((flat_parameter, flat_parameter + 1));
            flat_parameter += 2;
        } else {
            flat_parameter += 1;
        }
    }
    let parameter_count = flat_parameter;
    let local_base = parameter_count;
    let descriptor_count = string_parameters.len() as u32;
    let temp_block = local_base + descriptor_count;
    let enum_block = temp_block + 1;
    let view_block = temp_block + 2;
    let canonical_block = temp_block + 3;
    let string_block = temp_block + 4;
    let source_pointer = temp_block + 5;
    let source_length = temp_block + 6;
    let tag_some = temp_block + 7;
    let mut body = WasmFunction::new([(descriptor_count + 8, ValType::I32)]);

    for (ordinal, parameter_index) in string_parameters.iter().copied().enumerate() {
        let (source, length) = string_parameter_flat[parameter_index].unwrap();
        let descriptor = local_base + ordinal as u32;
        reserve(&mut body, descriptor, STRING_DESCRIPTOR_BYTES);
        reserve_for_value(&mut body, temp_block, length);
        body.instructions()
            .local_get(temp_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .local_get(source)
            .local_get(length)
            .memory_copy(0, 0);
        for (offset, value, add_header) in [
            (0, temp_block, true),
            (4, length, false),
            (8, temp_block, false),
        ] {
            body.instructions()
                .local_get(descriptor)
                .i32_const(HEADER_BYTES)
                .i32_add()
                .local_get(value);
            if add_header {
                body.instructions().i32_const(HEADER_BYTES).i32_add();
            }
            body.instruction(&I::I32Store(memarg(offset as u64)));
        }
    }

    reserve(&mut body, enum_block, (borrowed_depth * 4 + 4) as i32);
    reserve(&mut body, view_block, STRING_DESCRIPTOR_BYTES);

    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        if parameter.ty == Type::String {
            body.instructions()
                .local_get(local_base + index_of_string(&string_parameters, index) as u32)
                .i32_const(HEADER_BYTES)
                .i32_add();
        } else {
            body.instruction(&I::LocalGet(parameter_starts[index]));
        }
    }
    body.instructions()
        .local_get(enum_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(view_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .call(MAIN_IMPORT);

    reserve(&mut body, canonical_block, (borrowed_depth * 4 + 8) as i32);
    let canonical = canonical_block;
    if borrowed_depth == 1 {
        body.instructions()
            .local_get(enum_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_load8_u(byte_memarg(0))
            .i32_eqz()
            .if_(wasm_encoder::BlockType::Empty);
        body.instructions()
            .local_get(view_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_load(memarg(0))
            .local_set(source_pointer)
            .local_get(view_block)
            .i32_const(HEADER_BYTES + 4)
            .i32_add()
            .i32_load(memarg(0))
            .local_set(source_length);
        reserve_for_value(&mut body, string_block, source_length);
        body.instructions()
            .local_get(source_length)
            .if_(wasm_encoder::BlockType::Empty)
            .local_get(string_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .local_get(source_pointer)
            .local_get(source_length)
            .memory_copy(0, 0)
            .end()
            .local_get(canonical)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_const(1)
            .i32_store8(byte_memarg(0))
            .local_get(canonical)
            .i32_const(HEADER_BYTES + 4)
            .i32_add()
            .local_get(source_length)
            .if_(wasm_encoder::BlockType::Result(ValType::I32))
            .local_get(string_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .else_()
            .i32_const(0)
            .end()
            .i32_store(memarg(0))
            .local_get(canonical)
            .i32_const(HEADER_BYTES + 8)
            .i32_add()
            .local_get(source_length)
            .i32_store(memarg(0))
            .else_()
            .local_get(canonical)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_const(0)
            .i32_store8(byte_memarg(0))
            .local_get(canonical)
            .i32_const(HEADER_BYTES + 4)
            .i32_add()
            .i32_const(0)
            .i32_store(memarg(0))
            .local_get(canonical)
            .i32_const(HEADER_BYTES + 8)
            .i32_add()
            .i32_const(0)
            .i32_store(memarg(0))
            .end();
    } else {
        for depth in 0..borrowed_depth {
            body.instructions()
                .local_get(enum_block)
                .i32_const(HEADER_BYTES + (depth * 4) as i32)
                .i32_add()
                .i32_load8_u(byte_memarg(0))
                .i32_eqz()
                .local_set(tag_some)
                .local_get(canonical)
                .i32_const(HEADER_BYTES + (depth * 4) as i32)
                .i32_add()
                .local_get(tag_some)
                .i32_store8(byte_memarg(0))
                .local_get(tag_some)
                .if_(wasm_encoder::BlockType::Empty);
        }
        body.instructions()
            .local_get(view_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_load(memarg(0))
            .local_set(source_pointer)
            .local_get(view_block)
            .i32_const(HEADER_BYTES + 4)
            .i32_add()
            .i32_load(memarg(0))
            .local_set(source_length);
        reserve_for_value(&mut body, string_block, source_length);
        body.instructions()
            .local_get(source_length)
            .if_(wasm_encoder::BlockType::Empty)
            .local_get(string_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .local_get(source_pointer)
            .local_get(source_length)
            .memory_copy(0, 0)
            .end()
            .local_get(canonical)
            .i32_const(HEADER_BYTES + (borrowed_depth * 4) as i32)
            .i32_add()
            .local_get(source_length)
            .if_(wasm_encoder::BlockType::Result(ValType::I32))
            .local_get(string_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .else_()
            .i32_const(0)
            .end()
            .i32_store(memarg(0))
            .local_get(canonical)
            .i32_const(HEADER_BYTES + (borrowed_depth * 4 + 4) as i32)
            .i32_add()
            .local_get(source_length)
            .i32_store(memarg(0));
        for _ in 0..borrowed_depth {
            body.instruction(&I::End);
        }
    }

    // Canonical input buffers are transferred into these temporary descriptors.
    for (parameter_index, (source, _)) in string_parameter_flat
        .iter()
        .enumerate()
        .filter_map(|(i, pair)| pair.map(|pair| (i, pair)))
    {
        body.instructions()
            .local_get(source)
            .if_(wasm_encoder::BlockType::Empty)
            .local_get(source)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end();
        let descriptor = local_base + index_of_string(&string_parameters, parameter_index) as u32;
        if parameter_index == source_index {
            body.instructions()
                .local_get(descriptor)
                .i32_const(HEADER_BYTES + 8)
                .i32_add()
                .i32_load(memarg(0))
                .if_(wasm_encoder::BlockType::Empty)
                .local_get(descriptor)
                .i32_const(HEADER_BYTES + 8)
                .i32_add()
                .i32_load(memarg(0))
                .call(RELEASE_IMPORT)
                .end();
        }
        body.instructions()
            .local_get(descriptor)
            .call(RELEASE_IMPORT);
    }
    body.instructions()
        .local_get(enum_block)
        .call(RELEASE_IMPORT)
        .local_get(view_block)
        .call(RELEASE_IMPORT)
        .local_get(canonical)
        .i32_const(HEADER_BYTES)
        .i32_add();
    body.instruction(&I::End);
    Ok(body)
}

fn reserve(body: &mut WasmFunction, local: u32, bytes: i32) {
    body.instructions()
        .i32_const(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(local)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Empty)
        .unreachable()
        .end();
}

fn reserve_for_value(body: &mut WasmFunction, local: u32, size_local: u32) {
    body.instructions()
        .local_get(size_local)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Empty)
        .i32_const(0)
        .local_set(local)
        .else_()
        .local_get(size_local)
        .call(RESERVE_IMPORT)
        .local_tee(local)
        .i32_eqz()
        .if_(wasm_encoder::BlockType::Empty)
        .unreachable()
        .end()
        .end();
}

fn borrowed_string_option_depth(types: &[TypeDef], ty: &Type) -> Option<u32> {
    let Type::Enum(id) = ty else { return None };
    let definition = types.get(id.0 as usize)?;
    if !definition.path.name.ends_with('?') || definition.error_ancestry.is_some() {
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
        Type::Enum(_) => borrowed_string_option_depth(types, payload).map(|depth| depth + 1),
        _ => None,
    }
}

fn core_type(ty: &Type) -> Result<ValType, String> {
    Ok(match ty {
        Type::String => ValType::I32,
        Type::Primitive(
            Primitive::Bool
            | Primitive::Char
            | Primitive::I8
            | Primitive::I16
            | Primitive::I32
            | Primitive::U8
            | Primitive::U16
            | Primitive::U32,
        ) => ValType::I32,
        Type::Primitive(Primitive::I64 | Primitive::U64) => ValType::I64,
        Type::Primitive(Primitive::F32) => ValType::F32,
        Type::Primitive(Primitive::F64) => ValType::F64,
        Type::Primitive(Primitive::Unit) => {
            return Err("component parameters cannot use Unit".into());
        }
        _ => {
            return Err(
                "component String adapters support only scalar and String signatures".into(),
            );
        }
    })
}

fn memarg(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 2,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

fn byte_memarg(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}
