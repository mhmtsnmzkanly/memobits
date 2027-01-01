//! Function body compilation: locals, frame setup and the block loop.
use super::*;

#[allow(clippy::too_many_arguments)]
/// What a function body needs to create and call function values: the table
/// slot of each function used as a value, and the Wasm type of each indirect
/// call (by output value).
pub(crate) struct FunctionValues<'a> {
    pub(crate) slots: &'a BTreeMap<u32, u32>,
    pub(crate) calls: &'a HashMap<u32, u32>,
    pub(crate) borrowed_result_calls: &'a HashSet<u32>,
}

pub(crate) fn borrowed_result_calls(
    program: &Program,
    function: &Function,
    indirect: &BTreeMap<u32, memobits_ir::Signature>,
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

const MAX_LABELS: usize = 512;

// Only entry, self-loops and backward edges can set the dispatcher
// local. Count incoming edges in the same pass, including switch defaults.
fn routing(function: &Function, incoming: &mut [u8]) -> Option<u32> {
    let mut restart = (function.entry.0 == 0).then_some(0);
    for (i, block) in function.blocks.iter().enumerate() {
        let mut record = |edge: &memobits_ir::Edge| {
            let target = edge.target.0;
            let count = &mut incoming[target as usize];
            *count = count.saturating_add(1);
            if target != 0 && target <= i as u32 {
                restart = restart.filter(|&n| n == 0 || n == target).map(|_| target);
            }
        };
        match &block.terminator.kind {
            TerminatorKind::Goto(edge) => record(edge),
            TerminatorKind::Branch {
                then_edge,
                else_edge,
                ..
            } => {
                record(then_edge);
                record(else_edge);
            }
            TerminatorKind::Switch {
                targets, default, ..
            } => {
                for (_, edge) in targets {
                    record(edge);
                }
                if let Some(edge) = default {
                    record(edge);
                }
            }
            TerminatorKind::Return(_) | TerminatorKind::Unreachable => {}
        }
    }
    restart
}

// Fold a header followed by its sole-entry body into one native loop.
// The body label stays outside the loop, so no other edge may enter it.
// A forward exit skips that label and the extra loop label.
fn loop_header<'a>(
    function: &'a Function,
    i: usize,
    incoming: &[u8],
) -> Option<(&'a Operand, u32)> {
    let TerminatorKind::Branch {
        condition,
        then_edge,
        else_edge,
    } = &function.blocks[i].terminator.kind
    else {
        return None;
    };
    let next = i + 1;
    if then_edge.target.0 as usize != next
        || else_edge.target.0 as usize <= next
        || !then_edge.arguments.is_empty()
        || !else_edge.arguments.is_empty()
        || function.entry.0 as usize == next
        || incoming[next] != 1
    {
        return None;
    }
    let TerminatorKind::Goto(edge) = &function.blocks[next].terminator.kind else {
        return None;
    };
    (edge.target.0 as usize == i && edge.arguments.is_empty())
        .then_some((condition, else_edge.target.0 - i as u32))
}

pub(crate) fn compile_function(
    scratch: &mut EmissionScratch,
    program: &Program,
    function: &Function,
    indices: &BTreeMap<u32, u32>,
    values: &FunctionValues,
    frame_size: u32,
    observe: bool,
    optimize_dispatch: bool,
    mut debug_sites: Option<&mut Vec<Span>>,
    counter: Option<u32>,
    structs: &[StructLayout],
    stack_size: u32,
    strings: &BTreeMap<&[u8], u32>,
    heap_locals: &HashSet<LocalId>,
    heap_helpers: Option<crate::string_heap::Helpers>,
    utf8: Option<(u32, &Program)>,
    fmt: crate::interpolation::Helpers,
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
    let local_types = &mut scratch.types;
    local_types.clear();
    local_types.extend(function.locals.iter().map(|local| wasm_type(&local.ty)));
    local_types.extend(function.values.iter().map(wasm_type));
    let max_array_depth = function
        .locals
        .iter()
        .map(|local| max_string_array_depth(&program.types, &local.ty))
        .chain(
            function
                .values
                .iter()
                .map(|ty| max_string_array_depth(&program.types, ty)),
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
    let pc = param_count + function.locals.len() as u32 + function.values.len() as u32;
    let scratch64 = pc + 1;
    let power_count = scratch64 + 1;
    let search_scratch = power_count + 1;
    let cleanup_base =
        power_count + 1 + if has_string_search { 3 } else { 0 } + u32::from(frame_size != 0);
    // A compacted body gets its real local declarations only after allocation.
    let compact = debug_sites.is_none() && function.values.len() >= 2;
    let mut wasm = if compact {
        WasmFunction::new([])
    } else {
        WasmFunction::new_with_locals_types(local_types.iter().copied())
    };
    if let Some(index) = counter {
        wasm.instruction(&WasmInstruction::GlobalGet(index));
        wasm.instruction(&WasmInstruction::I64Const(1));
        wasm.instruction(&WasmInstruction::I64Add);
        wasm.instruction(&WasmInstruction::GlobalSet(index));
    }
    let body = &mut wasm;
    if let Some(sites) = debug_sites.as_deref_mut() {
        emit_probe(body, sites, function.span)?;
    }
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
            copy_cell(body, cell.size);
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
                    layout.structs,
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
    // Edge terminators branch to the dispatcher even for a self-loop. Only
    // a single terminal block can safely omit both enclosing control labels.
    let direct = matches!(function.blocks.as_slice(), [block] if function.entry.0 == 0
        && matches!(block.terminator.kind, TerminatorKind::Return(_) | TerminatorKind::Unreachable));
    // Bound structured nesting for large generated functions. In the table
    // path, exiting label i enters block i. The extra outer label traps
    // invalid PCs instead of selecting a valid block.
    let table = (2..=MAX_LABELS).contains(&function.blocks.len());
    let mut incoming = [0u8; MAX_LABELS];
    let route = if table {
        routing(function, &mut incoming)
    } else {
        None
    };
    // Some(0) excludes nonzero entries and nonzero backedge targets.
    // Also rule out jumps back to entry, including a self-loop. Forward
    // edges need only the successor labels, with unchanged branch depths.
    let forward = route == Some(0) && incoming[0] == 0;
    if !direct && !forward {
        // The dedicated dispatcher local starts at zero on every call.
        if function.entry.0 != 0 {
            body.instruction(&WasmInstruction::I32Const(function.entry.0 as i32));
            body.instruction(&WasmInstruction::LocalSet(pc));
        }
        body.instruction(&WasmInstruction::Loop(BlockType::Empty));
    }
    if table {
        let count = function.blocks.len() as u32;
        let labels = if forward { count - 1 } else { count + 1 };
        for _ in 0..labels {
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
        }
        match route {
            Some(0) => {}
            Some(target) => {
                body.instructions().local_get(pc).br_if(target);
            }
            None => {
                body.instruction(&WasmInstruction::LocalGet(pc));
                body.instruction(&WasmInstruction::BrTable(
                    std::borrow::Cow::Owned((0..count).collect()),
                    count,
                ));
            }
        }
    }
    let uses = debug_sites
        .is_none()
        .then(|| lifetimes(function, &mut scratch.uses));
    let mut in_loop_body = false;
    for (block_id, block) in function.blocks.iter().enumerate() {
        let header = if table && !in_loop_body {
            loop_header(function, block_id, &incoming)
        } else {
            None
        };
        if table {
            if !in_loop_body && !(forward && block_id == 0) {
                body.instruction(&WasmInstruction::End);
            }
            if header.is_some() {
                if let (Some((condition, _)), Some(frame), None) =
                    (header, frame, debug_sites.as_ref())
                {
                    bulk::emit(
                        body,
                        function,
                        block_id,
                        condition,
                        &layout,
                        frame,
                        param_count,
                        power_count,
                        cleanup_base,
                    );
                }
                body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            }
        } else if !direct {
            body.instruction(&WasmInstruction::LocalGet(pc));
            body.instruction(&WasmInstruction::I32Const(block_id as i32));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
        }
        // A repeated block entry must fire again, even on a back edge.
        let mut previous = None;
        let mut probe = |body: &mut WasmFunction, span: Option<Span>| -> Result<(), String> {
            if let (Some(sites), Some(span)) = (debug_sites.as_deref_mut(), span) {
                if previous != Some(span) {
                    emit_probe(body, sites, span)?;
                    previous = Some(span);
                }
            }
            Ok(())
        };
        // Reset at every block entry, including each loop iteration.
        // Spend the extra capacity-check bytes only on repeated straight-line
        // appends. Keep diagnostic probes and general push sites unchanged.
        let loop_latch = uses.is_some()
            && matches!(&block.terminator.kind,
            TerminatorKind::Goto(edge) if edge.target.0 <= block_id as u32);
        let mut bounds = CheckedIndex::default();
        let comparison = uses.as_ref().and_then(|counts| {
            branch_comparison(&block.instructions, &block.terminator.kind, counts)
        });
        let forwarded = uses
            .filter(|_| compact)
            .and_then(|lives| forwarded_return(block, function, lives));
        let prefix = comparison.as_ref().map_or(
            block.instructions.len() - usize::from(forwarded.is_some()),
            |c| c.start,
        );
        let mut instructions = block.instructions[..prefix].iter().peekable();
        while let Some(instruction) = instructions.next() {
            probe(body, instruction.span)?;
            let destination = uses.as_ref().and_then(|uses| {
                let next = instructions.peek()?;
                binding_destination(
                    instruction,
                    next,
                    function,
                    &layout,
                    uses,
                    optimize_dispatch,
                )
            });
            if destination.is_some() {
                instructions.next();
            }
            let redundant =
                uses.is_some() && bounds.observe(&instruction.kind, destination, function, &layout);
            compile_instruction(
                body,
                instruction,
                redundant,
                loop_latch,
                destination,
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
                heap_helpers,
                utf8,
                fmt,
                traps,
            )?;
        }
        probe(body, block.terminator.span)?;
        if let Some(c) = &comparison {
            for (operand, producer) in c.inputs {
                match producer {
                    Some(InstructionKind::Constant(value)) => {
                        emit_constant(body, value, value_type(function, operand)?.clone())?;
                    }
                    Some(InstructionKind::Copy { source }) => {
                        emit_operand(body, function, param_count, source, &layout, frame)?;
                    }
                    _ => emit_operand(body, function, param_count, operand, &layout, frame)?,
                }
            }
            emit_stack_compare(body, c.op, value_type(function, c.inputs[0].0)?)?;
        }
        if let Some((condition, exit_depth)) = header {
            if comparison.is_none() {
                emit_operand(body, function, param_count, condition, &layout, frame)?;
            }
            body.instructions().i32_eqz().br_if(exit_depth);
            in_loop_body = true;
            continue;
        }
        if in_loop_body {
            // The backedge takes no arguments. Close the loop and the
            // body's original block label, restoring the dispatch depths.
            body.instructions().br(0).end().end();
            in_loop_body = false;
            continue;
        }
        compile_terminator(
            body,
            forwarded.as_ref().unwrap_or(&block.terminator.kind),
            function,
            pc,
            table.then_some(block_id as u32),
            comparison.is_some(),
            optimize_dispatch,
            param_count,
            frame,
            &layout,
            &program.types,
        )?;
        if !direct && !table {
            body.instruction(&WasmInstruction::End);
        }
    }
    if table && !forward {
        body.instruction(&WasmInstruction::End);
    }
    if !direct && !forward {
        body.instruction(&WasmInstruction::Unreachable);
        body.instruction(&WasmInstruction::End);
        body.instruction(&WasmInstruction::Unreachable);
    }
    body.instruction(&WasmInstruction::End);
    // With fewer than two values there is no pair of temporary lifetimes
    // to coalesce. A larger threshold can undo compaction when an IR
    // pass removes a single copy (see return_copy_pass_cost).
    if compact {
        let first = param_count + function.locals.len() as u32;
        return compact::rewrite(wasm, local_types, param_count, first..pc, &mut scratch.plan);
    }
    Ok(wasm)
}

struct BranchComparison<'a> {
    start: usize,
    op: BinaryOp,
    inputs: [(&'a Operand, Option<&'a InstructionKind>); 2],
}

// Only peel an uninterrupted suffix of pure scalar producers. Never move
// a read across a store, a call, a trap or another control-flow edge.
fn branch_comparison<'a>(
    instructions: &'a [Instruction],
    terminator: &TerminatorKind,
    counts: &[IrLife],
) -> Option<BranchComparison<'a>> {
    let TerminatorKind::Branch { condition, .. } = terminator else {
        return None;
    };
    let (last, prefix) = instructions.split_last()?;
    let InstructionKind::Binary { op, left, right } = &last.kind else {
        return None;
    };
    let single = |inst: &Instruction, operand: &Operand| {
        inst.output.is_some_and(|id| {
            operand.source == Source::Value(id)
                && matches!(counts[id.0 as usize], IrLife::Next | IrLife::Single)
        })
    };
    if !single(last, condition)
        || !matches!(
            op,
            BinaryOp::Equal
                | BinaryOp::NotEqual
                | BinaryOp::Less
                | BinaryOp::LessEqual
                | BinaryOp::Greater
                | BinaryOp::GreaterEqual
        )
    {
        return None;
    }
    let mut start = prefix.len();
    let mut inputs = [(left, None), (right, None)];
    for (operand, producer) in inputs.iter_mut().rev() {
        let Some(inst) = instructions[..start].last() else {
            break;
        };
        if single(inst, operand)
            && matches!(
                inst.kind,
                InstructionKind::Copy { .. }
                    | InstructionKind::Constant(
                        Constant::Integer(_) | Constant::Bool(_) | Constant::Float(_)
                    )
            )
        {
            *producer = Some(&inst.kind);
            start -= 1;
        }
    }
    Some(BranchComparison {
        start,
        op: *op,
        inputs,
    })
}

// Only the shortest intervals can bypass materialization before lowering.
// Count edge arguments and unreachable uses too. A value with a later use
// can never become Next again, even across a loop or a different block.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum IrLife {
    Unused,
    Next,
    Single,
    Multiple,
}

fn lifetimes<'a>(function: &Function, lives: &'a mut Vec<IrLife>) -> &'a [IrLife] {
    lives.clear();
    lives.resize(function.values.len(), IrLife::Unused);
    for block in &function.blocks {
        let mut previous = None;
        let mut visit = |operand: &Operand, previous| {
            if let Source::Value(id) = operand.source {
                let life = &mut lives[id.0 as usize];
                *life = match *life {
                    IrLife::Unused if previous == Some(id) => IrLife::Next,
                    IrLife::Unused => IrLife::Single,
                    _ => IrLife::Multiple,
                };
            }
        };
        for inst in &block.instructions {
            inst.kind.for_each_operand(|op| visit(op, previous));
            previous = inst.output;
        }
        block
            .terminator
            .kind
            .for_each_operand(|op| visit(op, previous));
    }
    lives
}

fn forwarded_return(
    block: &memobits_ir::Block,
    function: &Function,
    lives: &[IrLife],
) -> Option<TerminatorKind> {
    let TerminatorKind::Return(Some(value)) = &block.terminator.kind else {
        return None;
    };
    let last = block.instructions.last()?;
    let id = last.output?;
    if value.source != Source::Value(id)
        || lives[id.0 as usize] != IrLife::Next
        || !matches!(function.values[id.0 as usize], Type::Primitive(p) if p != Primitive::Unit)
    {
        return None;
    }
    let InstructionKind::Copy { source } = last.kind else {
        return None;
    };
    Some(TerminatorKind::Return(Some(source)))
}

// Write a single-use scalar directly to the following assignment's Wasm
// local. Frame-backed assignments must still perform their memory store.
fn binding_destination(
    read: &Instruction,
    next: &Instruction,
    function: &Function,
    layout: &FrameLayout,
    counts: &[IrLife],
    optimize_dispatch: bool,
) -> Option<LocalId> {
    let InstructionKind::Assign {
        target,
        value,
        initialize,
    } = next.kind
    else {
        return None;
    };
    let id = read.output?;
    if value.source != Source::Value(id)
        || counts[id.0 as usize] != IrLife::Next
        || !matches!(function.locals[target.0 as usize].ty, Type::Primitive(_))
        || layout.slots.contains_key(&target.0)
        || layout.arrays.contains_key(&Slot::Local(target.0))
    {
        return None;
    }
    match &read.kind {
        // The copy's entire IR lifetime is this pair. A primitive read
        // completes before the destination is written, even for x = x.
        InstructionKind::Copy { .. } if function.values.len() >= 2 => Some(target),
        InstructionKind::Constant(
            Constant::Integer(_) | Constant::Float(_) | Constant::Bool(_),
        )
        | InstructionKind::Unary { .. }
        | InstructionKind::Cast { .. } => Some(target),
        // Narrow arithmetic consumes both inputs before storing the result.
        // Keep the u32 carry/borrow fast path, which rereads the left input.
        // Wide overflow checks and power loops also need distinct locals.
        InstructionKind::Binary { op, left, .. }
            if matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Subtract
                    | BinaryOp::Multiply
                    | BinaryOp::Divide
                    | BinaryOp::Remainder
            ) && matches!(
                function.locals[target.0 as usize].ty,
                Type::Primitive(
                    Primitive::I8
                        | Primitive::U8
                        | Primitive::I16
                        | Primitive::U16
                        | Primitive::I32
                        | Primitive::U32
                        | Primitive::F32
                        | Primitive::F64
                )
            ) && !(matches!(op, BinaryOp::Add | BinaryOp::Subtract)
                && function.locals[target.0 as usize].ty == Type::Primitive(Primitive::U32)
                && left.source == Source::Local(target)) =>
        {
            Some(target)
        }
        InstructionKind::Binary { op, left, right }
            if !numerics::is_checked(*op)
                && left.source != Source::Local(target)
                && right.source != Source::Local(target) =>
        {
            Some(target)
        }
        InstructionKind::VariantExtract { .. }
        | InstructionKind::Extract { .. }
        | InstructionKind::ListLen { .. }
        | InstructionKind::StringLen { .. }
        | InstructionKind::ListCapacity { .. }
            if optimize_dispatch && initialize =>
        {
            Some(target)
        }
        _ => None,
    }
}

fn emit_probe(body: &mut WasmFunction, sites: &mut Vec<Span>, span: Span) -> Result<(), String> {
    const MAX_DEBUG_SITES: usize = 1_000_000;
    if sites.len() >= MAX_DEBUG_SITES {
        return Err(format!("debug tracing exceeds {MAX_DEBUG_SITES} sites"));
    }
    let index = sites.len() as i32;
    sites.push(span);
    body.instruction(&WasmInstruction::I32Const(index));
    body.instruction(&WasmInstruction::Call(0));
    Ok(())
}

// A successful unsigned check against N proves the same register is
// in range for every fixed array of length >= N. Never infer anything
// about a list descriptor, a memory-backed index or another block.
#[derive(Default)]
pub(crate) struct CheckedIndex(Option<(LocalId, u32)>);

impl CheckedIndex {
    pub(crate) fn observe(
        &mut self,
        kind: &InstructionKind,
        destination: Option<LocalId>,
        function: &Function,
        layout: &FrameLayout,
    ) -> bool {
        use InstructionKind as I;
        if destination.is_some() {
            self.0 = None;
            return false;
        }
        match kind {
            I::ElementAddr {
                base,
                index,
                bounds_proven: false,
                ..
            } => {
                if let (Source::Local(id), Ok(ty)) = (index.source, value_type(function, base)) {
                    if let Type::Array { len, .. } = receiver_type(ty) {
                        if !layout.slots.contains_key(&id.0) {
                            if self.0.is_some_and(|(old, n)| old == id && n <= *len) {
                                return true;
                            }
                            self.0 = Some((id, *len));
                            return false;
                        }
                    }
                }
                self.0 = None;
            }
            I::Load { .. }
            | I::Copy { .. }
            | I::Capture(_)
            | I::Constant(_)
            | I::Binary { .. }
            | I::Unary { .. } => {}
            // Includes assignment, alias creation, stores, and calls.
            _ => self.0 = None,
        }
        false
    }
}
