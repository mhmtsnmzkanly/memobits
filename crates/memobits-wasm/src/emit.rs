//! Wasm function body and instruction emission.
use super::*;

pub(super) fn emit_string_boundary_test(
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

pub(super) fn emit_string_range_test(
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

#[allow(clippy::too_many_arguments)]
/// What a function body needs to create and call function values: the table
/// slot of each function used as a value, and the Wasm type of each indirect
/// call (by output value).
pub(super) struct FunctionValues<'a> {
    pub(super) slots: &'a BTreeMap<u32, u32>,
    pub(super) calls: &'a HashMap<u32, u32>,
    pub(super) borrowed_result_calls: &'a HashSet<u32>,
}

pub(super) fn borrowed_result_calls(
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

pub(super) fn compile_function(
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
    list_reserve_index: Option<u32>,
    list_shrink_index: Option<u32>,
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
                list_reserve_index,
                list_shrink_index,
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
pub(super) fn emit_address(body: &mut WasmFunction, frame: FrameState, offset: u32) {
    body.instruction(&WasmInstruction::LocalGet(frame.base));
    body.instruction(&WasmInstruction::I32Const(offset as i32));
    body.instruction(&WasmInstruction::I32Add);
}

/// Unaligned-safe memory argument: the hint is the weakest, so any struct
/// offset validates.
pub(super) fn swap_arg(offset: u32, _natural: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

pub(super) fn memory_arg(kind: Primitive) -> MemArg {
    let (_, align) = storage_layout(kind).expect("validated reference primitive");
    MemArg {
        offset: 0,
        align: align.trailing_zeros(),
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

// Call only inside the branch where offset is below the descriptor length.
pub(super) fn emit_string_byte(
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

pub(super) fn emit_string_byte_at_local(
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

pub(super) fn emit_string_byte_address(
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
pub(super) fn emit_string_scalar(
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

pub(super) fn emit_load(body: &mut WasmFunction, kind: Primitive) {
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

pub(super) fn emit_store(body: &mut WasmFunction, kind: Primitive) {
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

pub(super) fn reference_primitive(
    function: &Function,
    operand: &Operand,
) -> Result<Primitive, String> {
    match value_type(function, operand)? {
        Type::Reference { inner, .. } => match *inner {
            Type::Primitive(kind) if kind != Primitive::Unit => Ok(kind),
            Type::Reference { .. } => Ok(Primitive::U32),
            _ => Err("unsupported reference pointee".into()),
        },
        _ => Err("expected primitive reference".into()),
    }
}

pub(super) fn emit_operand(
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

pub(super) fn release_string_local(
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

pub(super) fn release_string_at(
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
pub(super) fn release_list_cell(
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

pub(super) fn max_string_array_depth(
    types: &[TypeDef],
    ty: &Type,
    visited: &mut HashSet<u32>,
) -> usize {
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

pub(super) fn emit_relative_address(body: &mut WasmFunction, base: u32, offset: u32) {
    body.instruction(&WasmInstruction::LocalGet(base));
    if offset != 0 {
        body.instruction(&WasmInstruction::I32Const(offset as i32));
        body.instruction(&WasmInstruction::I32Add);
    }
}

/// Release every initialized element of the List whose descriptor sits at
/// `base_local + offset`. The block itself is released by the caller.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_list_elements_cleanup(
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
pub(super) fn emit_string_storage_cleanup(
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

pub(super) fn emit_local_string_storage_cleanup(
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

pub(super) fn clear_moved_heap_source(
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

pub(super) fn refresh_operand(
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

pub(super) fn value_local(
    function: &Function,
    param_count: u32,
    value: memobits_ir::ValueId,
) -> u32 {
    param_count + function.locals.len() as u32 + value.0
}

pub(super) fn operand_local(
    function: &Function,
    param_count: u32,
    operand: &Operand,
) -> Result<u32, String> {
    match operand.source {
        Source::Local(local) => Ok(param_count + local.0),
        Source::Value(value) => Ok(value_local(function, param_count, value)),
        Source::Function(_) => {
            Err("function operands are only supported as direct call targets".into())
        }
    }
}

pub(super) fn value_type(function: &Function, operand: &Operand) -> Result<Type, String> {
    match operand.source {
        Source::Local(local) => Ok(function.locals[local.0 as usize].ty.clone()),
        Source::Value(value) => Ok(function.values[value.0 as usize].clone()),
        Source::Function(_) => Err("function references have no scalar value type".into()),
    }
}

pub(super) fn guard_parameter(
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

pub(super) fn arithmetic_reason(op: BinaryOp) -> TrapReason {
    match op {
        BinaryOp::Add => TrapReason::Add,
        BinaryOp::Subtract => TrapReason::Subtract,
        _ => TrapReason::Multiply,
    }
}

/// Trap when the condition on the stack is true, recording why and where.
pub(super) fn trap_if(body: &mut WasmFunction, site: Site, reason: TrapReason) {
    body.instruction(&WasmInstruction::If(BlockType::Empty));
    site.record(body, reason);
    body.instruction(&WasmInstruction::Unreachable);
    body.instruction(&WasmInstruction::End);
}

pub(super) fn emit_unary(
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

pub(super) fn emit_bit_pattern(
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

pub(super) fn emit_integer_bit_count(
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

pub(super) fn integer_bit_width(primitive: Primitive) -> Result<u32, String> {
    match primitive {
        Primitive::I8 | Primitive::U8 => Ok(8),
        Primitive::I16 | Primitive::U16 => Ok(16),
        Primitive::I32 | Primitive::U32 => Ok(32),
        Primitive::I64 | Primitive::U64 => Ok(64),
        _ => Err("bit counts require an integer type".into()),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_binary(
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

pub(super) fn primitive_eq(kind: Primitive) -> WasmInstruction<'static> {
    match kind {
        Primitive::I64 | Primitive::U64 => WasmInstruction::I64Eq,
        Primitive::F32 => WasmInstruction::F32Eq,
        Primitive::F64 => WasmInstruction::F64Eq,
        _ => WasmInstruction::I32Eq,
    }
}

pub(super) fn emit_compare(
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

pub(super) fn int_compare(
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
pub(super) fn emit_narrow_integer(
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

pub(super) fn emit_wide_integer(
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
pub(super) fn compile_instruction(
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
    list_reserve_index: Option<u32>,
    list_shrink_index: Option<u32>,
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
        InstructionKind::ListReserve { target, additional } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List reserve target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            emit_operand(body, function, param_count, additional, layout, frame)?;
            body.instructions()
                .call(list_reserve_index.ok_or("missing List reserve helper")?)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::ListShrink { target } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List shrink target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            body.instructions()
                .call(list_shrink_index.ok_or("missing List shrink helper")?)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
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
        InstructionKind::ListCapacity { source } => {
            let list = match &value_type(function, source)? {
                Type::Reference { inner, .. } => inner.as_ref().clone(),
                owner => owner.clone(),
            };
            let Type::List(element) = list else {
                return Err("List capacity source is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, &element)?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            if width == 0 {
                list_descriptor::load_length(body);
            } else {
                list_descriptor::load_allocation(body);
                body.instructions()
                    .local_tee(cleanup_base)
                    .i32_eqz()
                    .if_(BlockType::Result(ValType::I32))
                    .i32_const(0)
                    .else_()
                    .local_get(cleanup_base);
                string_heap::load_capacity(body);
                body.instructions()
                    .i32_const(width as i32)
                    .i32_div_u()
                    .end();
            }
            body.instructions()
                .local_set(output.ok_or("List capacity lacks an output")?);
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

pub(super) fn is_integer(ty: &Type) -> bool {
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

pub(super) fn emit_constant(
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

pub(super) fn integer_fits_signed(kind: Primitive, value: i128) -> bool {
    match kind {
        Primitive::I8 => i8::try_from(value).is_ok(),
        Primitive::I16 => i16::try_from(value).is_ok(),
        Primitive::I32 => i32::try_from(value).is_ok(),
        _ => false,
    }
}

pub(super) fn integer_fits_unsigned(kind: Primitive, value: u128) -> bool {
    match kind {
        Primitive::U8 => u8::try_from(value).is_ok(),
        Primitive::U16 => u16::try_from(value).is_ok(),
        Primitive::U32 => u32::try_from(value).is_ok(),
        _ => false,
    }
}

pub(super) fn compile_terminator(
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
pub(super) fn emit_edge(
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
