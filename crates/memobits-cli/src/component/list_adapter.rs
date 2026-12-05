//! Canonical ABI adapter for owned Memobits lists of primitives and strings.

use memobits_ir::{Function, Primitive, Type};
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function as WasmFunction,
    FunctionSection, ImportSection, Instruction as I, MemArg, MemoryType, Module, TypeSection,
    ValType,
};

const MAIN_IMPORT: u32 = 0;
const RELEASE_IMPORT: u32 = 1;
const RESERVE_IMPORT: u32 = 2;
const HEADER_BYTES: i32 = 8;
const LIST_DESCRIPTOR_BYTES: i32 = 12;
const STRING_DESCRIPTOR_BYTES: i32 = 12;
const MAX_WASM_BYTES: i64 = 0xffff_fff7;
const MAX_COMPONENT_LIST_DEPTH: usize = 16;

pub(super) struct Adapter {
    pub bytes: Vec<u8>,
    pub has_list_parameter: bool,
    pub has_list_result: bool,
}

pub(super) fn supports_list(ty: &Type) -> bool {
    let Type::List(element) = ty else {
        return false;
    };
    let depth = list_depth(ty);
    is_supported_element(element)
        && depth <= MAX_COMPONENT_LIST_DEPTH
        && (depth <= 3
            || list_leaf(ty).is_some_and(primitive_supported)
            || list_leaf(ty) == Some(&Type::String))
}

fn primitive_supported(ty: &Type) -> bool {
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

fn is_supported_element(ty: &Type) -> bool {
    *ty == Type::String
        || primitive_supported(ty)
        || matches!(ty, Type::List(element) if is_supported_element(element))
}

fn element_type(ty: &Type) -> Result<&Primitive, String> {
    let Type::List(element) = ty else {
        return Err("expected a List type".into());
    };
    let Type::Primitive(primitive) = element.as_ref() else {
        return Err("Component lists currently support primitive or String elements only".into());
    };
    if *primitive == Primitive::Unit {
        return Err("Component lists cannot contain Unit".into());
    }
    Ok(primitive)
}

fn width(primitive: &Primitive) -> i32 {
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => 1,
        Primitive::I16 | Primitive::U16 => 2,
        Primitive::I32 | Primitive::U32 | Primitive::Char | Primitive::F32 => 4,
        Primitive::I64 | Primitive::U64 | Primitive::F64 => 8,
        Primitive::Unit => unreachable!("Unit list elements are rejected"),
    }
}

fn is_string_list(ty: &Type) -> bool {
    matches!(ty, Type::List(element) if **element == Type::String)
}

fn is_nested_list(ty: &Type) -> bool {
    list_depth(ty) >= 2 && is_supported_element(ty)
}

fn is_nested_string_list(ty: &Type) -> bool {
    list_depth(ty) == 2 && list_leaf(ty) == Some(&Type::String)
}

fn list_depth(ty: &Type) -> usize {
    let mut depth = 0;
    let mut current = ty;
    while let Type::List(element) = current {
        depth += 1;
        current = element;
    }
    depth
}

fn list_leaf(ty: &Type) -> Option<&Type> {
    let mut current = ty;
    while let Type::List(element) = current {
        current = element;
    }
    Some(current)
}

fn is_deep_primitive_list(ty: &Type) -> bool {
    list_depth(ty) == 3 && is_nested_list(ty) && list_leaf(ty).is_some_and(primitive_supported)
}

fn is_deep_string_list(ty: &Type) -> bool {
    list_depth(ty) == 3 && is_nested_list(ty) && list_leaf(ty) == Some(&Type::String)
}

fn is_recursive_list(ty: &Type) -> bool {
    list_depth(ty) >= 2 && is_supported_element(ty)
}

fn nested_primitive(ty: &Type) -> Option<Primitive> {
    match ty {
        Type::List(element) => match element.as_ref() {
            Type::List(inner) => match inner.as_ref() {
                Type::Primitive(primitive) => Some(*primitive),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn core_type(ty: &Type) -> Result<ValType, String> {
    Ok(match ty {
        Type::List(_) => ValType::I32,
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
            return Err("Component parameters cannot use Unit".into());
        }
        _ => {
            return Err(
                "Component list adapters support scalar and primitive or String List signatures"
                    .into(),
            );
        }
    })
}

pub(super) fn encode(function: &Function, memory: MemoryType) -> Result<Adapter, String> {
    if function
        .signature
        .parameters
        .iter()
        .any(|parameter| parameter.access != memobits_ir::Access::Owned)
    {
        return Err("Component list parameters must be owned".into());
    }
    for parameter in &function.signature.parameters {
        if matches!(parameter.ty, Type::List(_))
            && !is_string_list(&parameter.ty)
            && !is_nested_list(&parameter.ty)
        {
            element_type(&parameter.ty)?;
        }
    }
    let has_list_parameter = function
        .signature
        .parameters
        .iter()
        .any(|parameter| matches!(parameter.ty, Type::List(_)));
    let has_list_result = matches!(function.signature.result.as_ref(), Type::List(_));
    let has_recursive_lists = function
        .signature
        .parameters
        .iter()
        .any(|parameter| is_recursive_list(&parameter.ty))
        || is_recursive_list(&function.signature.result);
    let helper_function_base = 4 + u32::from(has_list_parameter);
    let copy_list_function = helper_function_base;
    let release_input_function = helper_function_base + 1;
    let normalize_result_function = helper_function_base + 2;
    let cleanup_result_function = helper_function_base + 3;
    let post_return_function = if has_recursive_lists {
        helper_function_base + 4
    } else {
        4 + u32::from(has_list_parameter)
    };
    if has_list_result {
        if !is_string_list(&function.signature.result)
            && !is_nested_list(&function.signature.result)
        {
            element_type(&function.signature.result)?;
        }
    }

    let mut imported_parameters = function
        .signature
        .parameters
        .iter()
        .map(|parameter| core_type(&parameter.ty))
        .collect::<Result<Vec<_>, _>>()?;
    if has_list_result {
        // Aggregate results use the final caller-provided descriptor address.
        imported_parameters.push(ValType::I32);
    }
    let imported_results = match function.signature.result.as_ref() {
        Type::Primitive(Primitive::Unit) | Type::List(_) => Vec::new(),
        ty => vec![core_type(ty)?],
    };

    let mut parameters = Vec::new();
    for parameter in &function.signature.parameters {
        if matches!(parameter.ty, Type::List(_)) {
            parameters.extend([ValType::I32, ValType::I32]);
        } else {
            parameters.push(core_type(&parameter.ty)?);
        }
    }
    let results = match function.signature.result.as_ref() {
        Type::List(_) => vec![ValType::I32],
        Type::Primitive(Primitive::Unit) => Vec::new(),
        ty => vec![core_type(ty)?],
    };

    let mut types = TypeSection::new();
    types.ty().function(imported_parameters, imported_results);
    types.ty().function([ValType::I32], []); // inner.release
    types.ty().function([ValType::I32], [ValType::I32]); // inner.reserve
    types.ty().function(parameters.clone(), results);
    if has_list_parameter {
        types.ty().function([ValType::I32; 4], [ValType::I32]); // cabi_realloc
    }
    if has_recursive_lists {
        types.ty().function([ValType::I32; 6], []); // recursive guest List copy
        types.ty().function([ValType::I32; 5], []); // recursive canonical input release
        types.ty().function([ValType::I32; 4], []); // recursive result normalization
        types.ty().function([ValType::I32; 5], []); // recursive canonical result cleanup
    }
    if has_list_result {
        types.ty().function([ValType::I32], []); // post-return
    }

    let mut module = Module::new();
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
    if has_list_parameter {
        functions.function(next_type);
        next_type += 1;
    }
    if has_recursive_lists {
        for _ in 0..4 {
            functions.function(next_type);
            next_type += 1;
        }
    }
    if has_list_result {
        functions.function(next_type);
    }
    module.section(&functions);

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("main", ExportKind::Func, 3);
    if has_list_parameter {
        exports.export("cabi_realloc", ExportKind::Func, 4);
    }
    if has_list_result {
        exports.export("post-return", ExportKind::Func, post_return_function);
    }
    module.section(&exports);

    let mut code = CodeSection::new();
    code.function(&adapter_body(
        function,
        has_list_result,
        has_recursive_lists.then_some(copy_list_function),
        has_recursive_lists.then_some(release_input_function),
        has_recursive_lists.then_some(normalize_result_function),
    )?);
    if has_list_parameter {
        code.function(&realloc_body());
    }
    if has_recursive_lists {
        code.function(&recursive_copy_list_body(copy_list_function));
        code.function(&recursive_release_input_body(release_input_function));
        code.function(&recursive_normalize_result_body(normalize_result_function));
        code.function(&recursive_cleanup_result_body(cleanup_result_function));
    }
    if has_list_result {
        if is_recursive_list(&function.signature.result) {
            code.function(&recursive_post_return_body(
                list_depth(&function.signature.result) as i32,
                list_leaf(&function.signature.result) == Some(&Type::String),
                cleanup_result_function,
            ));
        } else {
            code.function(&post_return_body(
                is_string_list(&function.signature.result),
                is_nested_list(&function.signature.result),
                is_nested_string_list(&function.signature.result),
                is_deep_primitive_list(&function.signature.result),
                is_deep_string_list(&function.signature.result),
            ));
        }
    }
    module.section(&code);

    let bytes = module.finish();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .map_err(|error| {
            let offset = error.offset();
            let ranges = wasmparser::Parser::new(0)
                .parse_all(&bytes)
                .filter_map(Result::ok)
                .filter_map(|payload| match payload {
                    wasmparser::Payload::CodeSectionEntry(body) => Some(body.range()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let function = ranges
                .iter()
                .position(|range| range.contains(&offset))
                .or_else(|| ranges.iter().rposition(|range| range.start <= offset))
                .map(|index| index + 3);
            format!(
                "invalid List adapter core module: {error}{}",
                function
                    .map(|index| format!(" (defined function index {index})"))
                    .unwrap_or_default()
            )
        })?;
    Ok(Adapter {
        bytes,
        has_list_parameter,
        has_list_result,
    })
}

fn adapter_body(
    function: &Function,
    has_list_result: bool,
    copy_list_function: Option<u32>,
    release_input_function: Option<u32>,
    normalize_result_function: Option<u32>,
) -> Result<WasmFunction, String> {
    let list_parameters = function
        .signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| matches!(parameter.ty, Type::List(_)).then_some(index))
        .collect::<Vec<_>>();
    let mut flat_parameters = Vec::new();
    let mut flat = 0u32;
    for parameter in &function.signature.parameters {
        if matches!(parameter.ty, Type::List(_)) {
            flat_parameters.push((flat, flat + 1));
            flat += 2;
        } else {
            flat += 1;
        }
    }
    let parameter_count = flat;
    let descriptor_base = parameter_count;
    let mut next_local = descriptor_base + list_parameters.len() as u32;
    let has_list_parameter = !list_parameters.is_empty();
    let data_block_local = next_local;
    if has_list_parameter {
        next_local += 1;
    }
    let byte_count_wide_local = next_local;
    if has_list_parameter {
        next_local += 1;
    }
    let byte_count_local = next_local;
    if has_list_parameter {
        next_local += 1;
    }
    let result_block_local = next_local;
    if has_list_result {
        next_local += 1;
    }
    let result_value_local = next_local;
    let string_index_local = result_value_local
        + u32::from(
            !has_list_result
                && !matches!(
                    function.signature.result.as_ref(),
                    Type::Primitive(Primitive::Unit)
                ),
        );
    let string_pointer_local = string_index_local + 1;
    let string_length_local = string_pointer_local + 1;
    let string_block_local = string_length_local + 1;

    let mut locals = Vec::new();
    if !list_parameters.is_empty() {
        locals.push((list_parameters.len() as u32, ValType::I32));
        locals.push((1, ValType::I32)); // data block
        locals.push((1, ValType::I64)); // checked byte count
        locals.push((1, ValType::I32)); // byte count
    }
    if has_list_result {
        locals.push((1, ValType::I32));
    }
    if !has_list_result
        && !matches!(
            function.signature.result.as_ref(),
            Type::Primitive(Primitive::Unit)
        )
    {
        locals.push((1, core_type(&function.signature.result)?));
    }
    locals.push((4, ValType::I32)); // owned list copy/cleanup loop state
    locals.push((1, ValType::I64)); // checked nested-list byte count
    locals.push((1, ValType::I32)); // nested-list byte count
    locals.push((4, ValType::I32)); // nested string copy/cleanup loop state
    locals.push((4, ValType::I32)); // third-level list loop and descriptor state
    locals.push((1, ValType::I64)); // checked third-level byte count
    locals.push((1, ValType::I32)); // third-level byte count
    let nested_bytes_wide_local = string_block_local + 1;
    let nested_bytes_local = nested_bytes_wide_local + 1;
    let nested_string_index_local = nested_bytes_local + 1;
    let nested_string_pointer_local = nested_string_index_local + 1;
    let nested_string_length_local = nested_string_pointer_local + 1;
    let nested_string_block_local = nested_string_length_local + 1;
    let deep_index_local = nested_string_block_local + 1;
    let deep_source_local = deep_index_local + 1;
    let deep_length_local = deep_source_local + 1;
    let deep_block_local = deep_length_local + 1;
    let deep_bytes_wide_local = deep_block_local + 1;
    let deep_bytes_local = deep_bytes_wide_local + 1;
    let mut body = WasmFunction::new(locals);

    let mut ordinal = 0u32;
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        let Type::List(_) = parameter.ty else {
            continue;
        };
        let string_list = is_string_list(&parameter.ty);
        let nested_list = is_nested_list(&parameter.ty);
        let deep_primitive_list = is_deep_primitive_list(&parameter.ty);
        let deep_string_list = is_deep_string_list(&parameter.ty);
        let primitive = if string_list || nested_list {
            None
        } else {
            Some(element_type(&parameter.ty)?)
        };
        let (source, length) = flat_parameters[index];
        let descriptor_local = descriptor_base + ordinal;
        ordinal += 1;

        body.instructions()
            .i32_const(LIST_DESCRIPTOR_BYTES)
            .call(RESERVE_IMPORT)
            .local_tee(descriptor_local)
            .i32_eqz()
            .if_(BlockType::Empty)
            .unreachable()
            .end();

        if is_recursive_list(&parameter.ty) {
            body.instructions()
                .local_get(source)
                .local_get(length)
                .i32_const(list_depth(&parameter.ty) as i32)
                .i32_const(match list_leaf(&parameter.ty) {
                    Some(Type::Primitive(primitive)) => width(primitive),
                    _ => 0,
                })
                .i32_const(i32::from(list_leaf(&parameter.ty) == Some(&Type::String)))
                .local_get(descriptor_local)
                .i32_const(HEADER_BYTES)
                .i32_add()
                .call(copy_list_function.expect("recursive List copy helper"));
            continue;
        }

        body.instructions()
            .local_get(length)
            .i64_extend_i32_u()
            .i64_const(i64::from(if string_list {
                8
            } else if nested_list {
                12
            } else {
                width(primitive.expect("primitive list"))
            }))
            .i64_mul()
            .local_tee(byte_count_wide_local)
            .i64_const(MAX_WASM_BYTES)
            .i64_gt_u()
            .if_(BlockType::Empty)
            .unreachable()
            .end()
            .local_get(byte_count_wide_local)
            .i32_wrap_i64()
            .local_set(byte_count_local);

        body.instructions()
            .local_get(byte_count_local)
            .if_(BlockType::Result(ValType::I32))
            .local_get(byte_count_local)
            .call(RESERVE_IMPORT)
            .local_tee(data_block_local)
            .i32_eqz()
            .if_(BlockType::Empty)
            .unreachable()
            .end()
            .local_get(data_block_local)
            .else_()
            .i32_const(0)
            .end()
            .local_set(data_block_local);

        if string_list {
            copy_string_list_elements(
                &mut body,
                source,
                length,
                data_block_local,
                string_index_local,
                string_pointer_local,
                string_length_local,
                string_block_local,
            );
        } else if deep_string_list {
            copy_deep_string_list_elements(
                &mut body,
                source,
                length,
                data_block_local,
                string_index_local,
                string_pointer_local,
                string_length_local,
                string_block_local,
                nested_bytes_wide_local,
                nested_bytes_local,
                deep_index_local,
                deep_source_local,
                deep_length_local,
                deep_block_local,
                deep_bytes_wide_local,
                deep_bytes_local,
                nested_string_index_local,
                nested_string_pointer_local,
                nested_string_length_local,
                nested_string_block_local,
            );
        } else if deep_primitive_list {
            copy_deep_primitive_list_elements(
                &mut body,
                source,
                length,
                data_block_local,
                nested_primitive(&parameter.ty).or_else(|| match list_leaf(&parameter.ty) {
                    Some(Type::Primitive(primitive)) => Some(*primitive),
                    _ => None,
                }),
                string_index_local,
                string_pointer_local,
                string_length_local,
                string_block_local,
                nested_bytes_wide_local,
                nested_bytes_local,
                deep_index_local,
                deep_source_local,
                deep_length_local,
                deep_block_local,
                deep_bytes_wide_local,
                deep_bytes_local,
            );
        } else if nested_list {
            copy_nested_list_elements(
                &mut body,
                source,
                length,
                data_block_local,
                nested_primitive(&parameter.ty),
                is_nested_string_list(&parameter.ty),
                string_index_local,
                string_pointer_local,
                string_length_local,
                string_block_local,
                nested_bytes_wide_local,
                nested_bytes_local,
                nested_string_index_local,
                nested_string_pointer_local,
                nested_string_length_local,
                nested_string_block_local,
            );
        } else {
            body.instructions()
                .local_get(byte_count_local)
                .if_(BlockType::Empty)
                .local_get(data_block_local)
                .i32_const(HEADER_BYTES)
                .i32_add()
                .local_get(source)
                .local_get(byte_count_local)
                .memory_copy(0, 0)
                .end();
        }

        // Fill the private three-word Memobits List descriptor.
        for (offset, value) in [
            (0, Some((data_block_local, HEADER_BYTES))),
            (4, None),
            (8, Some((data_block_local, 0))),
        ] {
            body.instructions()
                .local_get(descriptor_local)
                .i32_const(HEADER_BYTES)
                .i32_add();
            if offset == 4 {
                body.instructions().local_get(length);
            } else if let Some((local, add)) = value {
                body.instructions().local_get(local);
                if add != 0 {
                    body.instructions().i32_const(add).i32_add();
                }
            }
            body.instruction(&I::I32Store(memarg(offset)));
        }
    }

    if has_list_result {
        body.instructions()
            .i32_const(LIST_DESCRIPTOR_BYTES)
            .call(RESERVE_IMPORT)
            .local_tee(result_block_local)
            .i32_eqz()
            .if_(BlockType::Empty)
            .unreachable()
            .end();
    }

    let mut flat = 0u32;
    let mut ordinal = 0u32;
    for parameter in &function.signature.parameters {
        if matches!(parameter.ty, Type::List(_)) {
            body.instructions()
                .local_get(descriptor_base + ordinal)
                .i32_const(HEADER_BYTES)
                .i32_add();
            ordinal += 1;
            flat += 2;
        } else {
            body.instruction(&I::LocalGet(flat));
            flat += 1;
        }
    }
    if has_list_result {
        body.instructions()
            .local_get(result_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add();
    }
    body.instruction(&I::Call(MAIN_IMPORT));
    if is_recursive_list(&function.signature.result) {
        body.instructions()
            .local_get(result_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .i32_const(list_depth(&function.signature.result) as i32)
            .i32_const(i32::from(
                list_leaf(&function.signature.result) == Some(&Type::String),
            ))
            .local_get(result_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .call(normalize_result_function.expect("recursive List result normalizer"));
    } else if is_deep_string_list(&function.signature.result) {
        normalize_deep_string_list_result(
            &mut body,
            result_block_local,
            string_index_local,
            string_pointer_local,
            string_length_local,
            string_block_local,
            nested_bytes_wide_local,
            nested_bytes_local,
            nested_string_index_local,
            nested_string_pointer_local,
            nested_string_length_local,
            nested_string_block_local,
            deep_source_local,
            byte_count_local,
            deep_bytes_local,
            deep_index_local,
            deep_block_local,
            deep_length_local,
            deep_bytes_local,
        );
    } else if is_deep_primitive_list(&function.signature.result) {
        normalize_deep_primitive_list_result(
            &mut body,
            result_block_local,
            string_index_local,
            string_pointer_local,
            string_length_local,
            string_block_local,
            nested_bytes_wide_local,
            nested_bytes_local,
            deep_index_local,
            deep_source_local,
            deep_length_local,
            deep_block_local,
        );
    } else if is_nested_list(&function.signature.result) {
        normalize_nested_list_result(
            &mut body,
            result_block_local,
            string_index_local,
            string_pointer_local,
            string_length_local,
            string_block_local,
            nested_bytes_wide_local,
            nested_bytes_local,
        );
    }
    if !has_list_result
        && !matches!(
            function.signature.result.as_ref(),
            Type::Primitive(Primitive::Unit)
        )
    {
        body.instruction(&I::LocalSet(result_value_local));
    }

    // The callee takes ownership of the copied list data. Release only the
    // canonical caller buffer and the temporary descriptor cell here.
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        if is_string_list(&parameter.ty) {
            let (source, length) = flat_parameters[index];
            release_string_list_elements(
                &mut body,
                source,
                length,
                string_index_local,
                string_pointer_local,
            );
        }
        if is_recursive_list(&parameter.ty) {
            let (source, length) = flat_parameters[index];
            body.instructions()
                .local_get(source)
                .local_get(length)
                .i32_const(list_depth(&parameter.ty) as i32)
                .i32_const(i32::from(list_leaf(&parameter.ty) == Some(&Type::String)))
                .i32_const(0)
                .call(release_input_function.expect("recursive List input releaser"));
        } else if is_deep_string_list(&parameter.ty) {
            let (source, length) = flat_parameters[index];
            release_deep_string_list_input_elements(
                &mut body,
                source,
                length,
                string_index_local,
                string_pointer_local,
                nested_string_index_local,
                nested_string_pointer_local,
                nested_string_length_local,
                deep_index_local,
                deep_source_local,
                deep_length_local,
            );
        } else if is_deep_primitive_list(&parameter.ty) {
            let (source, length) = flat_parameters[index];
            release_deep_primitive_list_input_elements(
                &mut body,
                source,
                length,
                string_index_local,
                string_pointer_local,
                nested_string_index_local,
                nested_string_pointer_local,
                nested_string_length_local,
            );
        } else if is_nested_list(&parameter.ty) {
            let (source, length) = flat_parameters[index];
            release_nested_list_input_elements(
                &mut body,
                source,
                length,
                string_index_local,
                string_pointer_local,
                string_length_local,
                is_nested_string_list(&parameter.ty),
                nested_string_index_local,
                nested_string_pointer_local,
            );
        }
    }
    for (source, _) in &flat_parameters {
        body.instructions()
            .local_get(*source)
            .if_(BlockType::Empty)
            .local_get(*source)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end();
    }
    for ordinal in 0..list_parameters.len() as u32 {
        body.instructions()
            .local_get(descriptor_base + ordinal)
            .call(RELEASE_IMPORT);
    }

    if has_list_result {
        body.instructions()
            .local_get(result_block_local)
            .i32_const(HEADER_BYTES)
            .i32_add();
    } else if !matches!(
        function.signature.result.as_ref(),
        Type::Primitive(Primitive::Unit)
    ) {
        body.instruction(&I::LocalGet(result_value_local));
    }
    body.instruction(&I::End);
    Ok(body)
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
        .i32_const(8)
        .i32_gt_u()
        .i32_or()
        .if_(BlockType::Empty)
        .unreachable()
        .end();
    body.instructions()
        .local_get(NEW_SIZE)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_PTR)
        .if_(BlockType::Empty)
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
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_set(NEW_PTR)
        .local_get(OLD_SIZE)
        .local_get(NEW_SIZE)
        .i32_lt_u()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_SIZE)
        .else_()
        .local_get(NEW_SIZE)
        .end()
        .local_set(COPY_LEN)
        .local_get(OLD_PTR)
        .i32_eqz()
        .if_(BlockType::Empty)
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
        .end()
        .end();
    body
}

pub(super) fn recursive_copy_list_body(function_index: u32) -> WasmFunction {
    const SOURCE: u32 = 0;
    const LENGTH: u32 = 1;
    const DEPTH: u32 = 2;
    const WIDTH: u32 = 3;
    const STRINGS: u32 = 4;
    const DESCRIPTOR: u32 = 5;
    const BLOCK: u32 = 6;
    const WIDE: u32 = 7;
    const BYTES: u32 = 8;
    const INDEX: u32 = 9;
    const CHILD_SOURCE: u32 = 10;
    const CHILD_LENGTH: u32 = 11;
    const STRING_SOURCE: u32 = 12;
    const STRING_BLOCK: u32 = 13;
    const STRIDE: u32 = 14;
    let mut body = WasmFunction::new([(1, ValType::I32), (1, ValType::I64), (7, ValType::I32)]);
    body.instructions()
        .local_get(DEPTH)
        .i32_const(1)
        .i32_gt_u()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .else_()
        .local_get(STRINGS)
        .if_(BlockType::Result(ValType::I32))
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .else_()
        .local_get(WIDTH)
        .end()
        .end()
        .local_set(STRIDE)
        .local_get(LENGTH)
        .i64_extend_i32_u()
        .local_get(STRIDE)
        .i64_extend_i32_u()
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_set(BYTES)
        .local_get(BYTES)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BYTES)
        .call(RESERVE_IMPORT)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .else_()
        .i32_const(0)
        .end()
        .local_set(BLOCK)
        .local_get(DESCRIPTOR)
        .local_get(BLOCK)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(DESCRIPTOR)
        .i32_const(4)
        .i32_add()
        .local_get(LENGTH)
        .i32_store(memarg(0))
        .local_get(DESCRIPTOR)
        .i32_const(8)
        .i32_add()
        .local_get(BLOCK)
        .i32_store(memarg(0))
        .local_get(DEPTH)
        .i32_const(1)
        .i32_gt_u()
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(CHILD_SOURCE)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(CHILD_LENGTH)
        .local_get(CHILD_SOURCE)
        .local_get(CHILD_LENGTH)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_sub()
        .local_get(WIDTH)
        .local_get(STRINGS)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(INDEX)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .call(function_index)
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .else_()
        .local_get(STRINGS)
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(STRING_SOURCE)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(CHILD_LENGTH)
        .local_get(CHILD_LENGTH)
        .call(RESERVE_IMPORT)
        .local_set(STRING_BLOCK)
        .local_get(CHILD_LENGTH)
        .i32_eqz()
        .i32_eqz()
        .local_get(STRING_BLOCK)
        .i32_eqz()
        .i32_and()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(CHILD_LENGTH)
        .if_(BlockType::Empty)
        .local_get(STRING_BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(STRING_SOURCE)
        .local_get(CHILD_LENGTH)
        .memory_copy(0, 0)
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(INDEX)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(STRING_BLOCK)
        .if_(BlockType::Result(ValType::I32))
        .local_get(STRING_BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(INDEX)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(CHILD_LENGTH)
        .i32_store(memarg(0))
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(INDEX)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(STRING_BLOCK)
        .i32_store(memarg(0))
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .else_()
        .local_get(BYTES)
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(SOURCE)
        .local_get(BYTES)
        .memory_copy(0, 0)
        .end()
        .end()
        .end()
        .end();
    body
}

pub(super) fn recursive_release_input_body(function_index: u32) -> WasmFunction {
    recursive_release_input_body_with_header(function_index, HEADER_BYTES)
}

pub(super) fn recursive_release_input_record_body(function_index: u32) -> WasmFunction {
    // Record adapter realloc stores its block pointer at `ptr - 4` to preserve
    // the requested canonical alignment; direct List adapters use `ptr - 8`.
    recursive_release_input_body_with_header(function_index, 4)
}

fn recursive_release_input_body_with_header(
    function_index: u32,
    header_bytes: i32,
) -> WasmFunction {
    const SOURCE: u32 = 0;
    const LENGTH: u32 = 1;
    const DEPTH: u32 = 2;
    const STRINGS: u32 = 3;
    const FREE_SELF: u32 = 4;
    const INDEX: u32 = 5;
    const CHILD_SOURCE: u32 = 6;
    const CHILD_LENGTH: u32 = 7;
    let mut body = WasmFunction::new([(3, ValType::I32)]);
    body.instructions()
        .local_get(DEPTH)
        .i32_const(1)
        .i32_gt_u()
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(CHILD_SOURCE)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(CHILD_LENGTH)
        .local_get(CHILD_SOURCE)
        .local_get(CHILD_LENGTH)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_sub()
        .local_get(STRINGS)
        .i32_const(1)
        .call(function_index)
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .else_()
        .local_get(STRINGS)
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(CHILD_SOURCE)
        .if_(BlockType::Empty)
        .local_get(CHILD_SOURCE)
        .i32_const(header_bytes)
        .i32_sub();
    if header_bytes == 4 {
        body.instruction(&I::I32Load(memarg(0)));
    }
    body.instructions()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .end()
        .end()
        .local_get(FREE_SELF)
        .if_(BlockType::Empty)
        .local_get(SOURCE)
        .if_(BlockType::Empty)
        .local_get(SOURCE)
        .i32_const(header_bytes)
        .i32_sub();
    if header_bytes == 4 {
        body.instruction(&I::I32Load(memarg(0)));
    }
    body.instructions().call(RELEASE_IMPORT).end().end().end();
    body
}

pub(super) fn recursive_normalize_result_body(function_index: u32) -> WasmFunction {
    const DESCRIPTOR: u32 = 0;
    const DEPTH: u32 = 1;
    const STRINGS: u32 = 2;
    const OUTPUT: u32 = 3;
    const DATA: u32 = 4;
    const LENGTH: u32 = 5;
    const BLOCK: u32 = 6;
    const BYTES: u32 = 8;
    const INDEX: u32 = 9;
    const CHILD_DESCRIPTOR: u32 = 10;
    const CHILD_OUTPUT: u32 = 11;
    const STRING_POINTER: u32 = 12;
    const STRING_LENGTH: u32 = 13;
    let mut body = WasmFunction::new([(10, ValType::I32), (1, ValType::I64)]);
    const WIDE: u32 = 14;
    body.instructions()
        .local_get(DESCRIPTOR)
        .i32_load(memarg(0))
        .local_set(DATA)
        .local_get(DESCRIPTOR)
        .i32_load(memarg(4))
        .local_set(LENGTH)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_eq()
        .local_get(STRINGS)
        .i32_eqz()
        .i32_and()
        .if_(BlockType::Empty)
        .local_get(OUTPUT)
        .local_get(DATA)
        .i32_store(memarg(0))
        .local_get(OUTPUT)
        .i32_const(4)
        .i32_add()
        .local_get(LENGTH)
        .i32_store(memarg(0))
        .return_()
        .end()
        .local_get(LENGTH)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_set(BYTES)
        .local_get(BYTES)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BYTES)
        .call(RESERVE_IMPORT)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .else_()
        .i32_const(0)
        .end()
        .local_set(BLOCK)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_set(CHILD_OUTPUT)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_gt_u()
        .if_(BlockType::Empty)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_set(CHILD_DESCRIPTOR)
        .local_get(CHILD_DESCRIPTOR)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_sub()
        .local_get(STRINGS)
        .local_get(CHILD_OUTPUT)
        .call(function_index)
        .else_()
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(STRING_POINTER)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(STRING_LENGTH)
        .local_get(CHILD_OUTPUT)
        .local_get(STRING_POINTER)
        .i32_store(memarg(0))
        .local_get(CHILD_OUTPUT)
        .i32_const(4)
        .i32_add()
        .local_get(STRING_LENGTH)
        .i32_store(memarg(0))
        .end()
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .local_get(DESCRIPTOR)
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(DESCRIPTOR)
        .i32_load(memarg(8))
        .call(RELEASE_IMPORT)
        .end()
        .local_get(OUTPUT)
        .local_get(BLOCK)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(OUTPUT)
        .i32_const(4)
        .i32_add()
        .local_get(LENGTH)
        .i32_store(memarg(0))
        .end();
    body
}

pub(super) fn recursive_cleanup_result_body(function_index: u32) -> WasmFunction {
    const DATA: u32 = 0;
    const LENGTH: u32 = 1;
    const DEPTH: u32 = 2;
    const STRINGS: u32 = 3;
    const FREE_SELF: u32 = 4;
    const INDEX: u32 = 5;
    const CHILD_DATA: u32 = 6;
    const CHILD_LENGTH: u32 = 7;
    let mut body = WasmFunction::new([(3, ValType::I32)]);
    body.instructions()
        .local_get(DEPTH)
        .i32_const(1)
        .i32_gt_u()
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(CHILD_DATA)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(CHILD_LENGTH)
        .local_get(CHILD_DATA)
        .local_get(CHILD_LENGTH)
        .local_get(DEPTH)
        .i32_const(1)
        .i32_sub()
        .local_get(STRINGS)
        .i32_const(1)
        .call(function_index)
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .else_()
        .local_get(STRINGS)
        .if_(BlockType::Empty)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(CHILD_DATA)
        .if_(BlockType::Empty)
        .local_get(CHILD_DATA)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .end()
        .end()
        .local_get(FREE_SELF)
        .if_(BlockType::Empty)
        .local_get(DATA)
        .if_(BlockType::Empty)
        .local_get(DATA)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .end()
        .end();
    body
}

fn recursive_post_return_body(depth: i32, strings: bool, cleanup_function: u32) -> WasmFunction {
    let mut body = WasmFunction::new([]);
    body.instructions()
        .local_get(0)
        .i32_load(memarg(0))
        .local_get(0)
        .i32_load(memarg(4))
        .i32_const(depth)
        .i32_const(i32::from(strings))
        .i32_const(1)
        .call(cleanup_function)
        .local_get(0)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end();
    body
}

fn post_return_body(
    string_elements: bool,
    nested_lists: bool,
    nested_string_lists: bool,
    deep_primitive_lists: bool,
    deep_string_lists: bool,
) -> WasmFunction {
    const DATA_BLOCK: u32 = 1;
    const LENGTH: u32 = 2;
    const INDEX: u32 = 3;
    const ELEMENT: u32 = 4;
    const INNER_LENGTH: u32 = 5;
    const INNER_INDEX: u32 = 6;
    const STRING_POINTER: u32 = 7;
    if deep_string_lists {
        return post_return_deep_string_list_body();
    }
    if deep_primitive_lists {
        const MIDDLE_DATA: u32 = 8;
        const MIDDLE_INDEX: u32 = 9;
        const LEAF_POINTER: u32 = 10;
        let mut body = WasmFunction::new([(10, ValType::I32)]);
        body.instructions()
            .local_get(0)
            .i32_load(memarg(0))
            .local_set(DATA_BLOCK)
            .local_get(0)
            .i32_load(memarg(4))
            .local_set(LENGTH)
            .i32_const(0)
            .local_set(INDEX)
            .block(BlockType::Empty)
            .loop_(BlockType::Empty)
            .local_get(INDEX)
            .local_get(LENGTH)
            .i32_ge_u()
            .br_if(1)
            .local_get(DATA_BLOCK)
            .local_get(INDEX)
            .i32_const(8)
            .i32_mul()
            .i32_add()
            .i32_load(memarg(0))
            .local_set(MIDDLE_DATA)
            .local_get(DATA_BLOCK)
            .local_get(INDEX)
            .i32_const(8)
            .i32_mul()
            .i32_add()
            .i32_load(memarg(4))
            .local_set(INNER_LENGTH)
            .i32_const(0)
            .local_set(MIDDLE_INDEX)
            .block(BlockType::Empty)
            .loop_(BlockType::Empty)
            .local_get(MIDDLE_INDEX)
            .local_get(INNER_LENGTH)
            .i32_ge_u()
            .br_if(1)
            .local_get(MIDDLE_DATA)
            .local_get(MIDDLE_INDEX)
            .i32_const(8)
            .i32_mul()
            .i32_add()
            .i32_load(memarg(0))
            .local_tee(LEAF_POINTER)
            .if_(BlockType::Empty)
            .local_get(LEAF_POINTER)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end()
            .local_get(MIDDLE_INDEX)
            .i32_const(1)
            .i32_add()
            .local_set(MIDDLE_INDEX)
            .br(0)
            .end()
            .end()
            .local_get(MIDDLE_DATA)
            .if_(BlockType::Empty)
            .local_get(MIDDLE_DATA)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end()
            .local_get(INDEX)
            .i32_const(1)
            .i32_add()
            .local_set(INDEX)
            .br(0)
            .end()
            .end()
            .local_get(DATA_BLOCK)
            .if_(BlockType::Empty)
            .local_get(DATA_BLOCK)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end()
            .end();
        return body;
    }
    let release_elements = string_elements || nested_lists;
    let locals = if nested_string_lists {
        vec![(7, ValType::I32)]
    } else if release_elements {
        vec![(4, ValType::I32)]
    } else {
        vec![(1, ValType::I32)]
    };
    let mut body = WasmFunction::new(locals);
    if release_elements {
        body.instructions()
            .local_get(0)
            .i32_load(memarg(0))
            .local_set(DATA_BLOCK)
            .local_get(0)
            .i32_load(memarg(4))
            .local_set(LENGTH)
            .i32_const(0)
            .local_set(INDEX)
            .block(BlockType::Empty)
            .loop_(BlockType::Empty)
            .local_get(INDEX)
            .local_get(LENGTH)
            .i32_ge_u()
            .br_if(1)
            .local_get(DATA_BLOCK)
            .local_get(INDEX)
            .i32_const(8)
            .i32_mul()
            .i32_add()
            .i32_load(memarg(0))
            .local_set(ELEMENT)
            .local_get(ELEMENT)
            .if_(BlockType::Empty);
        if nested_string_lists {
            body.instructions()
                .local_get(DATA_BLOCK)
                .local_get(INDEX)
                .i32_const(8)
                .i32_mul()
                .i32_add()
                .i32_load(memarg(4))
                .local_set(INNER_LENGTH)
                .i32_const(0)
                .local_set(INNER_INDEX)
                .block(BlockType::Empty)
                .loop_(BlockType::Empty)
                .local_get(INNER_INDEX)
                .local_get(INNER_LENGTH)
                .i32_ge_u()
                .br_if(1)
                .local_get(ELEMENT)
                .local_get(INNER_INDEX)
                .i32_const(8)
                .i32_mul()
                .i32_add()
                .i32_load(memarg(0))
                .local_tee(STRING_POINTER)
                .if_(BlockType::Empty)
                .local_get(STRING_POINTER)
                .i32_const(HEADER_BYTES)
                .i32_sub()
                .call(RELEASE_IMPORT)
                .end()
                .local_get(INNER_INDEX)
                .i32_const(1)
                .i32_add()
                .local_set(INNER_INDEX)
                .br(0)
                .end()
                .end();
        }
        body.instructions()
            .local_get(ELEMENT)
            .i32_const(HEADER_BYTES)
            .i32_sub()
            .call(RELEASE_IMPORT)
            .end()
            .local_get(INDEX)
            .i32_const(1)
            .i32_add()
            .local_set(INDEX)
            .br(0)
            .end()
            .end();
    }
    body.instructions()
        .local_get(0)
        .i32_load(memarg(8))
        .local_tee(DATA_BLOCK)
        .if_(BlockType::Empty)
        .local_get(DATA_BLOCK)
        .call(RELEASE_IMPORT)
        .end()
        .local_get(0)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end();
    body
}

fn post_return_deep_string_list_body() -> WasmFunction {
    const OUTER_DATA: u32 = 1;
    const OUTER_LENGTH: u32 = 2;
    const OUTER_INDEX: u32 = 3;
    const MIDDLE_DATA: u32 = 4;
    const MIDDLE_LENGTH: u32 = 5;
    const MIDDLE_INDEX: u32 = 6;
    const LEAF_DATA: u32 = 7;
    const LEAF_LENGTH: u32 = 8;
    const LEAF_INDEX: u32 = 9;
    const STRING_POINTER: u32 = 10;
    let mut body = WasmFunction::new([(10, ValType::I32)]);
    body.instructions()
        .local_get(0)
        .i32_load(memarg(0))
        .local_set(OUTER_DATA)
        .local_get(0)
        .i32_load(memarg(4))
        .local_set(OUTER_LENGTH)
        .i32_const(0)
        .local_set(OUTER_INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(OUTER_INDEX)
        .local_get(OUTER_LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(OUTER_DATA)
        .local_get(OUTER_INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(MIDDLE_DATA)
        .local_get(OUTER_DATA)
        .local_get(OUTER_INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(MIDDLE_LENGTH)
        .i32_const(0)
        .local_set(MIDDLE_INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(MIDDLE_INDEX)
        .local_get(MIDDLE_LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(MIDDLE_DATA)
        .local_get(MIDDLE_INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(LEAF_DATA)
        .local_get(MIDDLE_DATA)
        .local_get(MIDDLE_INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(LEAF_LENGTH)
        .i32_const(0)
        .local_set(LEAF_INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(LEAF_INDEX)
        .local_get(LEAF_LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(LEAF_DATA)
        .local_get(LEAF_INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(STRING_POINTER)
        .if_(BlockType::Empty)
        .local_get(STRING_POINTER)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(LEAF_INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(LEAF_INDEX)
        .br(0)
        .end()
        .end()
        .local_get(LEAF_DATA)
        .if_(BlockType::Empty)
        .local_get(LEAF_DATA)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(MIDDLE_INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(MIDDLE_INDEX)
        .br(0)
        .end()
        .end()
        .local_get(MIDDLE_DATA)
        .if_(BlockType::Empty)
        .local_get(MIDDLE_DATA)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(OUTER_INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(OUTER_INDEX)
        .br(0)
        .end()
        .end()
        .local_get(OUTER_DATA)
        .if_(BlockType::Empty)
        .local_get(OUTER_DATA)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(0)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end();
    body
}

fn copy_string_list_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    data_block: u32,
    index: u32,
    source_pointer: u32,
    string_length: u32,
    string_block: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(source_pointer)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(string_length)
        .local_get(string_length)
        .if_(BlockType::Empty)
        .local_get(string_length)
        .call(RESERVE_IMPORT)
        .local_tee(string_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(string_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_store(memarg(0))
        .local_get(string_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(source_pointer)
        .local_get(string_length)
        .memory_copy(0, 0)
        .else_()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(0)
        .i32_store(memarg(0))
        .end()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(string_length)
        .i32_store(memarg(0))
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end();
}

fn copy_nested_list_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    data_block: u32,
    primitive: Option<Primitive>,
    string_elements: bool,
    index: u32,
    source_pointer: u32,
    inner_length: u32,
    inner_block: u32,
    bytes_wide: u32,
    bytes: u32,
    string_index: u32,
    string_pointer: u32,
    string_length: u32,
    string_block: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(source_pointer)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(inner_length)
        .local_get(inner_length)
        .i64_extend_i32_u()
        .i64_const(i64::from(if string_elements {
            8
        } else {
            width(&primitive.expect("primitive nested list"))
        }))
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(inner_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(inner_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(inner_block);
    if string_elements {
        copy_string_list_elements(
            body,
            source_pointer,
            inner_length,
            inner_block,
            string_index,
            string_pointer,
            string_length,
            string_block,
        );
    } else {
        body.instructions()
            .local_get(bytes)
            .if_(BlockType::Empty)
            .local_get(inner_block)
            .i32_const(HEADER_BYTES)
            .i32_add()
            .local_get(source_pointer)
            .local_get(bytes)
            .memory_copy(0, 0)
            .end();
    }
    body.instructions()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(inner_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_length)
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(inner_block)
        .i32_store(memarg(0))
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end();
}

#[allow(clippy::too_many_arguments)]
fn copy_deep_primitive_list_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    data_block: u32,
    primitive: Option<Primitive>,
    index: u32,
    source_pointer: u32,
    inner_length: u32,
    inner_block: u32,
    bytes_wide: u32,
    bytes: u32,
    deep_index: u32,
    deep_source: u32,
    deep_length: u32,
    deep_block: u32,
    deep_bytes_wide: u32,
    deep_bytes: u32,
) {
    let width = width(&primitive.expect("deep primitive list"));
    body.instructions()
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(source_pointer)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(inner_length)
        .local_get(inner_length)
        .i64_extend_i32_u()
        .i64_const(12)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(inner_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(inner_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(inner_block)
        .i32_const(0)
        .local_set(deep_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(deep_index)
        .local_get(inner_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source_pointer)
        .local_get(deep_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(deep_source)
        .local_get(source_pointer)
        .local_get(deep_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(deep_length)
        .local_get(deep_length)
        .i64_extend_i32_u()
        .i64_const(i64::from(width))
        .i64_mul()
        .local_tee(deep_bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(deep_bytes_wide)
        .i32_wrap_i64()
        .local_set(deep_bytes)
        .local_get(deep_bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(deep_bytes)
        .call(RESERVE_IMPORT)
        .local_tee(deep_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(deep_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(deep_block)
        .local_get(deep_bytes)
        .if_(BlockType::Empty)
        .local_get(deep_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(deep_source)
        .local_get(deep_bytes)
        .memory_copy(0, 0)
        .end()
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(deep_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(deep_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(deep_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(deep_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(deep_length)
        .i32_store(memarg(0))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(deep_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(deep_block)
        .i32_store(memarg(0))
        .local_get(deep_index)
        .i32_const(1)
        .i32_add()
        .local_set(deep_index)
        .br(0)
        .end()
        .end()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(inner_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_length)
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(inner_block)
        .i32_store(memarg(0))
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end();
}

#[allow(clippy::too_many_arguments)]
fn copy_deep_string_list_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    data_block: u32,
    outer_index: u32,
    middle_source: u32,
    middle_length: u32,
    middle_block: u32,
    middle_bytes_wide: u32,
    middle_bytes: u32,
    inner_index: u32,
    inner_source: u32,
    inner_length: u32,
    inner_block: u32,
    inner_bytes_wide: u32,
    inner_bytes: u32,
    string_index: u32,
    string_source: u32,
    string_length: u32,
    string_block: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(outer_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(outer_index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(middle_source)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(middle_length)
        .local_get(middle_length)
        .i64_extend_i32_u()
        .i64_const(i64::from(LIST_DESCRIPTOR_BYTES))
        .i64_mul()
        .local_tee(middle_bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(middle_bytes_wide)
        .i32_wrap_i64()
        .local_set(middle_bytes)
        .local_get(middle_bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(middle_bytes)
        .call(RESERVE_IMPORT)
        .local_tee(middle_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(middle_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(middle_block)
        .i32_const(0)
        .local_set(inner_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(inner_index)
        .local_get(middle_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(middle_source)
        .local_get(inner_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(inner_source)
        .local_get(middle_source)
        .local_get(inner_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(inner_length)
        .local_get(inner_length)
        .i64_extend_i32_u()
        .i64_const(i64::from(STRING_DESCRIPTOR_BYTES))
        .i64_mul()
        .local_tee(inner_bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(inner_bytes_wide)
        .i32_wrap_i64()
        .local_set(inner_bytes)
        .local_get(inner_bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(inner_bytes)
        .call(RESERVE_IMPORT)
        .local_tee(inner_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(inner_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(inner_block)
        .i32_const(0)
        .local_set(string_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(string_index)
        .local_get(inner_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(inner_source)
        .local_get(string_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(string_source)
        .local_get(inner_source)
        .local_get(string_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(string_length)
        .local_get(string_length)
        .call(RESERVE_IMPORT)
        .local_tee(string_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(string_length)
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .end()
        .local_get(string_length)
        .if_(BlockType::Empty)
        .local_get(string_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(string_source)
        .local_get(string_length)
        .memory_copy(0, 0)
        .end()
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(string_index)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(string_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(string_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(string_index)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(string_length)
        .i32_store(memarg(0))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(string_index)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(string_block)
        .i32_store(memarg(0))
        .local_get(string_index)
        .i32_const(1)
        .i32_add()
        .local_set(string_index)
        .br(0)
        .end()
        .end()
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(inner_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(inner_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(inner_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_length)
        .i32_store(memarg(0))
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(inner_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(inner_block)
        .i32_store(memarg(0))
        .local_get(inner_index)
        .i32_const(1)
        .i32_add()
        .local_set(inner_index)
        .br(0)
        .end()
        .end()
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(outer_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .local_get(middle_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(outer_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(middle_length)
        .i32_store(memarg(0))
        .local_get(data_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(outer_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(middle_block)
        .i32_store(memarg(0))
        .local_get(outer_index)
        .i32_const(1)
        .i32_add()
        .local_set(outer_index)
        .br(0)
        .end()
        .end();
}

fn normalize_nested_list_result(
    body: &mut WasmFunction,
    descriptor_block: u32,
    index: u32,
    old_data: u32,
    inner_length: u32,
    output_block: u32,
    bytes_wide: u32,
    bytes: u32,
) {
    body.instructions()
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(0))
        .local_set(old_data)
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(4))
        .local_set(inner_length)
        .local_get(inner_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(output_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(output_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(output_block)
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(inner_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .i32_store(memarg(0))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .i32_store(memarg(0))
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end()
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(8))
        .call(RELEASE_IMPORT)
        .end()
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(output_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_length)
        .i32_store(memarg(0))
        .local_get(descriptor_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(output_block)
        .i32_store(memarg(0));
}

#[allow(clippy::too_many_arguments)]
fn normalize_deep_primitive_list_result(
    body: &mut WasmFunction,
    descriptor: u32,
    index: u32,
    old_data: u32,
    outer_length: u32,
    output_block: u32,
    bytes_wide: u32,
    bytes: u32,
    inner_index: u32,
    inner_data: u32,
    inner_length: u32,
    inner_block: u32,
) {
    body.instructions()
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(0))
        .local_set(old_data)
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(4))
        .local_set(outer_length)
        .local_get(outer_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(output_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(output_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(output_block)
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(outer_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(inner_data)
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(inner_length)
        .local_get(inner_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(inner_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(inner_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(inner_block)
        .i32_const(0)
        .local_set(inner_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(inner_index)
        .local_get(inner_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(inner_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(inner_data)
        .local_get(inner_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .i32_store(memarg(0))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(inner_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_data)
        .local_get(inner_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .i32_store(memarg(0))
        .local_get(inner_index)
        .i32_const(1)
        .i32_add()
        .local_set(inner_index)
        .br(0)
        .end()
        .end()
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(inner_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(inner_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(inner_length)
        .i32_store(memarg(0))
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end()
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(output_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(outer_length)
        .i32_store(memarg(0))
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(output_block)
        .i32_store(memarg(0));
}

#[allow(clippy::too_many_arguments)]
fn normalize_deep_string_list_result(
    body: &mut WasmFunction,
    descriptor: u32,
    index: u32,
    old_data: u32,
    outer_length: u32,
    output_block: u32,
    bytes_wide: u32,
    bytes: u32,
    middle_index: u32,
    middle_data: u32,
    middle_length: u32,
    middle_block: u32,
    string_data: u32,
    string_length: u32,
    string_block: u32,
    leaf_index: u32,
    leaf_block: u32,
    leaf_length: u32,
    leaf_bytes: u32,
) {
    body.instructions()
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(0))
        .local_set(old_data)
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(4))
        .local_set(outer_length)
        .local_get(outer_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(output_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(output_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(output_block)
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(outer_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(middle_data)
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(middle_length)
        .local_get(middle_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(bytes)
        .local_get(bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(middle_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(middle_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(middle_block)
        .i32_const(0)
        .local_set(middle_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(middle_index)
        .local_get(middle_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(middle_data)
        .local_get(middle_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(string_data)
        .local_get(middle_data)
        .local_get(middle_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(leaf_length)
        .local_get(leaf_length)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(bytes_wide)
        .i64_const(MAX_WASM_BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(bytes_wide)
        .i32_wrap_i64()
        .local_set(leaf_bytes)
        .local_get(leaf_bytes)
        .if_(BlockType::Result(ValType::I32))
        .local_get(leaf_bytes)
        .call(RESERVE_IMPORT)
        .local_tee(leaf_block)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(leaf_block)
        .else_()
        .i32_const(0)
        .end()
        .local_set(leaf_block)
        .i32_const(0)
        .local_set(leaf_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(leaf_index)
        .local_get(leaf_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(string_data)
        .local_get(leaf_index)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(string_block)
        .local_get(string_data)
        .local_get(leaf_index)
        .i32_const(STRING_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(string_length);
    body.instructions()
        .local_get(leaf_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(leaf_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(string_block)
        .i32_store(memarg(0))
        .local_get(leaf_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(leaf_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(string_length)
        .i32_store(memarg(0))
        .local_get(leaf_index)
        .i32_const(1)
        .i32_add()
        .local_set(leaf_index)
        .br(0)
        .end()
        .end()
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(middle_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(leaf_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(leaf_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(middle_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(leaf_length)
        .i32_store(memarg(0))
        .local_get(middle_data)
        .local_get(middle_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(middle_data)
        .local_get(middle_index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(8))
        .call(RELEASE_IMPORT)
        .end()
        .local_get(middle_index)
        .i32_const(1)
        .i32_add()
        .local_set(middle_index)
        .br(0)
        .end()
        .end()
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(middle_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(middle_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(middle_length)
        .i32_store(memarg(0))
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(old_data)
        .local_get(index)
        .i32_const(LIST_DESCRIPTOR_BYTES)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(8))
        .call(RELEASE_IMPORT)
        .end()
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end()
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_load(memarg(8))
        .call(RELEASE_IMPORT)
        .end()
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(output_block)
        .if_(BlockType::Result(ValType::I32))
        .local_get(output_block)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(outer_length)
        .i32_store(memarg(0))
        .local_get(descriptor)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(output_block)
        .i32_store(memarg(0));
}

fn release_nested_list_input_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    index: u32,
    pointer: u32,
    inner_length: u32,
    string_elements: bool,
    string_index: u32,
    string_pointer: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(pointer)
        .if_(BlockType::Empty);
    if string_elements {
        body.instructions()
            .local_get(source)
            .local_get(index)
            .i32_const(8)
            .i32_mul()
            .i32_add()
            .i32_load(memarg(4))
            .local_set(inner_length);
        release_string_list_elements(body, pointer, inner_length, string_index, string_pointer);
    }
    body.instructions()
        .local_get(pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end();
}

fn release_deep_primitive_list_input_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    outer_index: u32,
    middle_pointer: u32,
    middle_index: u32,
    leaf_pointer: u32,
    middle_length: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(outer_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(outer_index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(middle_pointer)
        .if_(BlockType::Empty)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(middle_length)
        .i32_const(0)
        .local_set(middle_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(middle_index)
        .local_get(middle_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(middle_pointer)
        .local_get(middle_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(leaf_pointer)
        .if_(BlockType::Empty)
        .local_get(leaf_pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(middle_index)
        .i32_const(1)
        .i32_add()
        .local_set(middle_index)
        .br(0)
        .end()
        .end()
        .local_get(middle_pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(outer_index)
        .i32_const(1)
        .i32_add()
        .local_set(outer_index)
        .br(0)
        .end()
        .end();
}

#[allow(clippy::too_many_arguments)]
fn release_deep_string_list_input_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    outer_index: u32,
    middle_pointer: u32,
    middle_index: u32,
    leaf_pointer: u32,
    leaf_length: u32,
    string_index: u32,
    string_pointer: u32,
    leaf_index: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(outer_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(outer_index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(middle_pointer)
        .if_(BlockType::Empty)
        .local_get(source)
        .local_get(outer_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(middle_index)
        .i32_const(0)
        .local_set(string_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(string_index)
        .local_get(middle_index)
        .i32_ge_u()
        .br_if(1)
        .local_get(middle_pointer)
        .local_get(string_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(leaf_pointer)
        .if_(BlockType::Empty)
        .local_get(middle_pointer)
        .local_get(string_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(leaf_length)
        .i32_const(0)
        .local_set(leaf_index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(leaf_index)
        .local_get(leaf_length)
        .i32_ge_u()
        .br_if(1)
        .local_get(leaf_pointer)
        .local_get(leaf_index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(string_pointer)
        .if_(BlockType::Empty)
        .local_get(string_pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(leaf_index)
        .i32_const(1)
        .i32_add()
        .local_set(leaf_index)
        .br(0)
        .end()
        .end()
        .local_get(leaf_pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(string_index)
        .i32_const(1)
        .i32_add()
        .local_set(string_index)
        .br(0)
        .end()
        .end()
        .local_get(middle_pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(outer_index)
        .i32_const(1)
        .i32_add()
        .local_set(outer_index)
        .br(0)
        .end()
        .end();
}

#[allow(clippy::too_many_arguments)]
fn release_string_list_elements(
    body: &mut WasmFunction,
    source: u32,
    length: u32,
    index: u32,
    pointer: u32,
) {
    body.instructions()
        .i32_const(0)
        .local_set(index)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(index)
        .local_get(length)
        .i32_ge_u()
        .br_if(1)
        .local_get(source)
        .local_get(index)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(pointer)
        .if_(BlockType::Empty)
        .local_get(pointer)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(index)
        .i32_const(1)
        .i32_add()
        .local_set(index)
        .br(0)
        .end()
        .end();
}

fn memarg(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 2,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}
