//! Guarded prefill for a single, invariant primitive append in a counted loop.
use super::*;

enum Fill {
    Byte(u8),
    Local(u32),
}

// Only called for a native loop with an exclusive body and no edge arguments.
// Keep the last iteration scalar so all observable locals and SSA outputs
// (including the loop variable) are produced by their original instructions.
pub(super) fn emit(
    body: &mut WasmFunction,
    f: &Function,
    i: usize,
    condition: &Operand,
    layout: &FrameLayout,
    frame: FrameState,
    params: u32,
    count: u32,
    ptr: u32,
) {
    use InstructionKind as K;
    let [lhs, rhs, cmp] = f.blocks[i].instructions.as_slice() else {
        return;
    };
    let [capture, bind, one, prior, add, update, rest @ ..] =
        f.blocks[i + 1].instructions.as_slice()
    else {
        return;
    };
    let K::Capture(Operand {
        source: Source::Local(start),
        ..
    }) = lhs.kind
    else {
        return;
    };
    let K::Capture(Operand {
        source: Source::Local(end),
        ..
    }) = rhs.kind
    else {
        return;
    };
    let ty = |l: LocalId| &f.locals[l.0 as usize].ty;
    let plain = |l: LocalId| !layout.slots.contains_key(&l.0);
    if start == end
        || !plain(start)
        || !plain(end)
        || ty(start) != &Type::Primitive(Primitive::U32)
        || ty(start) != ty(end)
    {
        return;
    }
    let from = |o: &Operand, inst: &Instruction| matches!(o.source,Source::Value(v) if Some(v)==inst.output);
    let binary = |inst: &Instruction, expected, l, r| matches!(&inst.kind,K::Binary{op,left,right} if *op==expected && from(left,l)&&from(right,r));
    let is_start = |inst: &Instruction| matches!(inst.kind,K::Capture(Operand{source:Source::Local(l),..}) if l==start);
    let K::Assign {
        target: iter,
        value,
        initialize: true,
    } = &bind.kind
    else {
        return;
    };
    if !binary(cmp, BinaryOp::Less, lhs, rhs)
        || !from(condition, cmp)
        || !is_start(capture)
        || !from(value, capture)
        || *iter == start
        || *iter == end
        || !plain(*iter)
        || !matches!(&one.kind,K::Constant(Constant::Integer(n)) if n=="1")
        || !is_start(prior)
        || !binary(add, BinaryOp::Add, prior, one)
        || !matches!(&update.kind,K::Assign{target,value,initialize:false} if *target==start && from(value,add))
    {
        return;
    }
    let (literal, push, tail) = match rest {
        [literal, push, tail @ ..] if matches!(&literal.kind,K::Constant(Constant::Integer(n)) if n=="0") => {
            (Some(literal), push, tail)
        }
        [push, tail @ ..] => (None, push, tail),
        _ => return,
    };
    if !tail
        .iter()
        .all(|inst| matches!(inst.kind, K::Constant(Constant::Unit)))
    {
        return;
    }
    let K::ListPush { target, value } = &push.kind else {
        return;
    };
    let Type::List(element) = ty(*target) else {
        return;
    };
    let Type::Primitive(kind) = **element else {
        return;
    };
    let width = match kind {
        Primitive::U8 | Primitive::I8 => 1,
        Primitive::U16 | Primitive::I16 => 2,
        Primitive::U32 | Primitive::I32 => 4,
        _ => return,
    };
    let fill = match (&value.source, literal) {
        (_, Some(l)) if from(value, l) => Fill::Byte(0),
        (Source::Local(l), None)
            if *l != start && l != iter && plain(*l) && ty(*l) == element.as_ref() =>
        {
            Fill::Local(params + l.0)
        }
        _ => return,
    };
    let Some(cell) = layout.arrays.get(&Slot::Local(target.0)) else {
        return;
    };
    let desc = |body: &mut WasmFunction| emit_address(body, frame, cell.offset);
    let index = params + start.0;
    let limit = params + end.0;
    body.instructions()
        .local_get(index)
        .local_get(limit)
        .i32_lt_u()
        .if_(BlockType::Empty)
        .local_get(limit)
        .local_get(index)
        .i32_sub()
        .i32_const(1)
        .i32_sub()
        .local_tee(count)
        .if_(BlockType::Empty);
    // Widen before adding. Never reserve speculatively or change the
    // allocation failure site. A missing block has capacity zero.
    desc(body);
    list_descriptor::capacity(body, width, ptr, string_heap::load_capacity);
    body.instructions().i64_extend_i32_u();
    desc(body);
    list_descriptor::load_length(body);
    body.instructions()
        .i64_extend_i32_u()
        .local_get(count)
        .i64_extend_i32_u()
        .i64_add()
        .i64_ge_u()
        .if_(BlockType::Empty);
    desc(body);
    list_descriptor::load_address(body);
    desc(body);
    list_descriptor::load_length(body);
    body.instructions()
        .i32_const(width as i32)
        .i32_mul()
        .i32_add();
    // Keep the final length on the operand stack while consuming count.
    body.instructions().local_set(ptr);
    desc(body);
    desc(body);
    list_descriptor::load_length(body);
    body.instructions().local_get(count).i32_add();
    match fill {
        Fill::Local(local) if width > 1 => {
            body.instructions()
                .loop_(BlockType::Empty)
                .local_get(ptr)
                .local_get(local);
            emit_store(body, kind);
            body.instructions()
                .local_get(ptr)
                .i32_const(width as i32)
                .i32_add()
                .local_set(ptr)
                .local_get(count)
                .i32_const(1)
                .i32_sub()
                .local_tee(count)
                .br_if(0)
                .end();
        }
        other => {
            body.instructions().local_get(ptr);
            match other {
                Fill::Byte(byte) => {
                    body.instructions().i32_const(byte.into());
                }
                Fill::Local(local) => {
                    body.instructions().local_get(local);
                }
            }
            body.instructions()
                .local_get(count)
                .i32_const(width as i32)
                .i32_mul()
                .memory_fill(0);
        }
    }
    list_descriptor::store_length(body);
    body.instructions()
        .local_get(limit)
        .i32_const(1)
        .i32_sub()
        .local_set(index)
        .end()
        .end()
        .end();
}
