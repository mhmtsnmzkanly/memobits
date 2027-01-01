//! Shorten temporary lifetimes after lowering has introduced its last reads.
//! Only compiler-generated value locals are candidates. Keep parameters,
//! source locals, the dispatcher, frame base and scratch registers distinct.
use super::*;
use std::ops::Range;
use wasmparser::{BinaryReader, FunctionBody, Operator};

#[derive(Default)]
struct Lifetime {
    first: usize,
    last: usize,
    region: usize,
    reusable: bool,
    count: usize,
    slot: u32,
}

enum Action {
    Get(u32),
    Set(u32),
    Tee(u32),
    Replace(WasmInstruction<'static>),
    Skip,
}

struct Edit {
    range: Range<usize>,
    action: Action,
}

// Logical inversion is sound for integer predicates. An unordered floating
// point comparison is not equivalent to its opposite ordered predicate.
fn inverse(op: &Operator<'_>) -> Option<WasmInstruction<'static>> {
    use WasmInstruction as W;
    Some(match op {
        Operator::I32Eq => W::I32Ne,
        Operator::I32Ne => W::I32Eq,
        Operator::I32LtS => W::I32GeS,
        Operator::I32LtU => W::I32GeU,
        Operator::I32GtS => W::I32LeS,
        Operator::I32GtU => W::I32LeU,
        Operator::I32LeS => W::I32GtS,
        Operator::I32LeU => W::I32GtU,
        Operator::I32GeS => W::I32LtS,
        Operator::I32GeU => W::I32LtU,
        Operator::I64Eq => W::I64Ne,
        Operator::I64Ne => W::I64Eq,
        _ => return None,
    })
}

pub(super) fn rewrite(
    body: WasmFunction,
    types: &[ValType],
    params: u32,
    values: Range<u32>,
) -> Result<WasmFunction, String> {
    let bytes = body.into_raw_body();
    let parsed = FunctionBody::new(BinaryReader::new(&bytes, 0));
    let mut reader = parsed.get_operators_reader().map_err(|e| e.to_string())?;
    let start = reader.original_position() as usize;
    let mut edits = Vec::new();
    let mut lives: Vec<Lifetime> = types.iter().map(|_| Lifetime::default()).collect();
    let mut region = 0;
    let mut previous = None;
    while !reader.eof() {
        let (op, at) = reader.read_with_offset().map_err(|e| e.to_string())?;
        let at = at as usize;
        let end = reader.original_position() as usize;
        if let (Operator::I32Eqz, Some((from, inverted))) = (&op, previous.take()) {
            edits.push(Edit {
                range: from..end,
                action: Action::Replace(inverted),
            });
        }
        previous = inverse(&op).map(|inv| (at, inv));
        let (index, action) = match op {
            Operator::LocalGet { local_index: i } => (i, Action::Get(i)),
            Operator::LocalSet { local_index: i } => (i, Action::Set(i)),
            Operator::LocalTee { local_index: i } => (i, Action::Tee(i)),
            // No jump can enter a straight-line region. Split at every
            // structured label, even when the current block has no branches.
            Operator::Block { .. }
            | Operator::Loop { .. }
            | Operator::If { .. }
            | Operator::Else
            | Operator::End
            | Operator::Br { .. }
            | Operator::BrIf { .. }
            | Operator::BrTable { .. }
            | Operator::Return
            | Operator::Unreachable => {
                region += 1;
                continue;
            }
            _ => continue,
        };
        if index < values.start {
            continue;
        }
        let life = &mut lives[(index - params) as usize];
        if life.count == 0 {
            life.first = edits.len();
            life.region = region;
            life.reusable = values.contains(&index) && !matches!(action, Action::Get(_));
        }
        life.reusable &= life.region == region;
        life.last = edits.len();
        life.count += 1;
        edits.push(Edit {
            range: at..end,
            action,
        });
    }
    // With no intervening instruction the value is already on the stack.
    for i in values.clone() {
        let life = &mut lives[(i - params) as usize];
        if life.count == 2
            && edits[life.first].range.end == edits[life.last].range.start
            && matches!(edits[life.first].action, Action::Set(_))
            && matches!(edits[life.last].action, Action::Get(_))
        {
            edits[life.first].action = Action::Skip;
            edits[life.last].action = Action::Skip;
            life.count = 0;
        }
    }
    let mut compact = types[..(values.start - params) as usize].to_vec();
    let mut free: HashMap<ValType, Vec<u32>> = HashMap::new();
    for (position, edit) in edits.iter().enumerate() {
        let i = match edit.action {
            Action::Get(i) | Action::Set(i) | Action::Tee(i) => i,
            _ => continue,
        };
        let id = (i - params) as usize;
        let life = &mut lives[id];
        let ty = types[id];
        if position == life.first {
            let available = if life.reusable {
                free.get_mut(&ty).and_then(Vec::pop)
            } else {
                None
            };
            life.slot = available.unwrap_or_else(|| {
                compact.push(ty);
                params + compact.len() as u32 - 1
            });
        }
        if position == life.last && life.reusable {
            free.entry(ty).or_default().push(life.slot);
        }
    }
    let mut result = WasmFunction::new_with_locals_types(compact);
    let slot = |i: u32| lives[(i - params) as usize].slot;
    let mut cursor = start;
    for edit in edits {
        result.raw(bytes[cursor..edit.range.start].iter().copied());
        cursor = edit.range.end;
        result.instruction(&match edit.action {
            Action::Get(i) => WasmInstruction::LocalGet(slot(i)),
            Action::Set(i) => WasmInstruction::LocalSet(slot(i)),
            Action::Tee(i) => WasmInstruction::LocalTee(slot(i)),
            Action::Replace(op) => op,
            Action::Skip => continue,
        });
    }
    result.raw(bytes[cursor..].iter().copied());
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(types: &[ValType], input: WasmFunction, expected: WasmFunction) {
        let actual = rewrite(input, types, 0, 0..types.len() as u32).unwrap();
        assert_eq!(actual.into_raw_body(), expected.into_raw_body());
    }

    #[test]
    fn forwards_adjacent_single_use_and_keeps_float_ordering() {
        let types = [ValType::I32];
        let mut input = WasmFunction::new_with_locals_types(types);
        input
            .instructions()
            .i32_const(3)
            .local_set(0)
            .local_get(0)
            .i32_const(9)
            .i32_lt_s()
            .i32_eqz()
            .drop()
            .f32_const(f32::NAN.into())
            .f32_const(0.0.into())
            .f32_lt()
            .i32_eqz()
            .end();
        let mut expected = WasmFunction::new([]);
        expected
            .instructions()
            .i32_const(3)
            .i32_const(9)
            .i32_ge_s()
            .drop()
            .f32_const(f32::NAN.into())
            .f32_const(0.0.into())
            .f32_lt()
            .i32_eqz()
            .end();
        check(&types, input, expected);
    }

    #[test]
    fn branch_live_and_zero_initialized_values_have_private_slots() {
        let types = [ValType::I32; 4];
        let mut input = WasmFunction::new_with_locals_types(types);
        input
            .instructions()
            .i32_const(1)
            .local_set(0)
            .block(BlockType::Empty)
            .i32_const(2)
            .local_set(1)
            .nop()
            .local_get(1)
            .drop()
            .end()
            .i32_const(3)
            .local_set(2)
            .nop()
            .local_get(2)
            .local_get(0)
            .i32_add()
            .local_get(3)
            .i32_add()
            .end();
        let mut expected = WasmFunction::new_with_locals_types([ValType::I32; 3]);
        expected
            .instructions()
            .i32_const(1)
            .local_set(0)
            .block(BlockType::Empty)
            .i32_const(2)
            .local_set(1)
            .nop()
            .local_get(1)
            .drop()
            .end()
            .i32_const(3)
            .local_set(1)
            .nop()
            .local_get(1)
            .local_get(0)
            .i32_add()
            .local_get(2)
            .i32_add()
            .end();
        check(&types, input, expected);
    }

    #[test]
    fn overlapping_or_differently_typed_values_cannot_alias() {
        let types = [ValType::I32, ValType::I32, ValType::I64];
        let mut input = WasmFunction::new_with_locals_types(types);
        input
            .instructions()
            .i32_const(4)
            .local_set(0)
            .i32_const(5)
            .local_set(1)
            .local_get(0)
            .local_get(1)
            .i32_add()
            .drop()
            .i64_const(6)
            .local_tee(2)
            .local_get(2)
            .i64_add()
            .end();
        check(&types, input.clone(), input);
    }
}
