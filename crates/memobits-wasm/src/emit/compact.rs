//! Shorten temporary lifetimes after lowering has introduced its last reads.
//! Only compiler-generated value locals are candidates. Keep parameters,
//! source locals, the dispatcher, frame base and scratch registers distinct.
use super::*;
use std::ops::Range;
use wasmparser::{
    BinaryReader, FunctionBody, Operator, OperatorsReader, OperatorsReaderAllocations,
    VisitOperator,
};

// Per module, never shared between compilations or stored in the body cache.
#[derive(Default)]
pub(crate) struct EmissionScratch {
    pub(super) types: Vec<ValType>,
    pub(super) uses: Vec<super::function::IrLife>,
    pub(super) plan: Plan,
}

#[derive(Default)]
pub(super) struct Plan {
    allocations: OperatorsReaderAllocations,
    edits: Vec<Edit>,
    lives: Vec<Lifetime>,
    free: [Vec<u32>; 4],
    compact: Vec<ValType>,
    pub(super) runs: Vec<(u32, ValType)>,
}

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
    Replace(&'static WasmInstruction<'static>),
    Skip,
}

struct Edit {
    range: Range<usize>,
    action: Action,
}

// Logical inversion is sound for integer predicates. An unordered floating
// point comparison is not equivalent to its opposite ordered predicate.
fn inverse(op: &Operator<'_>) -> Option<&'static WasmInstruction<'static>> {
    use WasmInstruction as W;
    Some(match op {
        Operator::I32Eq => &W::I32Ne,
        Operator::I32Ne => &W::I32Eq,
        Operator::I32LtS => &W::I32GeS,
        Operator::I32LtU => &W::I32GeU,
        Operator::I32GtS => &W::I32LeS,
        Operator::I32GtU => &W::I32LeU,
        Operator::I32LeS => &W::I32GtS,
        Operator::I32LeU => &W::I32GtU,
        Operator::I32GeS => &W::I32LtS,
        Operator::I32GeU => &W::I32LtU,
        Operator::I64Eq => &W::I64Ne,
        Operator::I64Ne => &W::I64Eq,
        _ => return None,
    })
}

// Decode directly into the events used by the allocator. Most Wasm
// instructions have no local effect. Let wasmparser consume immediates
// and track control frames instead of parsing variable-length bytes here.
struct Scan;
enum Event {
    Local(u32, Action),
    Boundary,
    Invert(&'static WasmInstruction<'static>),
    Eqz,
    Other,
}

#[inline(always)]
fn classify(op: Operator<'_>) -> Event {
    match op {
        Operator::LocalGet { local_index: i } => Event::Local(i, Action::Get(i)),
        Operator::LocalSet { local_index: i } => Event::Local(i, Action::Set(i)),
        Operator::LocalTee { local_index: i } => Event::Local(i, Action::Tee(i)),
        Operator::Block { .. }
        | Operator::Loop { .. }
        | Operator::If { .. }
        | Operator::Else
        | Operator::End
        | Operator::Br { .. }
        | Operator::BrIf { .. }
        | Operator::BrTable { .. }
        | Operator::Return
        | Operator::Unreachable => Event::Boundary,
        Operator::I32Eqz => Event::Eqz,
        _ => inverse(&op).map_or(Event::Other, Event::Invert),
    }
}

macro_rules! visit {
    ($(@$proposal:ident $op:ident $({ $($arg:ident: $argty:ty),* })? => $method:ident ($($ann:tt)*))*) => {
        $(
            fn $method(&mut self $($(,$arg: $argty)*)?) -> Event {
                classify(Operator::$op $({ $($arg),* })?)
            }
        )*
    };
}

impl<'a> VisitOperator<'a> for Scan {
    type Output = Event;
    wasmparser::for_each_visit_operator!(visit);
}

// Preserve wasm-encoder's grouping of consecutive equal types, but reuse
// the declaration buffer across compacted and unmodified functions.
pub(super) fn declare_locals(types: &[ValType], runs: &mut Vec<(u32, ValType)>) -> WasmFunction {
    runs.clear();
    runs.extend(
        types
            .chunk_by(|a, b| a == b)
            .map(|run| (run.len() as u32, run[0])),
    );
    WasmFunction::new(runs.iter().copied())
}

pub(super) fn rewrite(
    body: WasmFunction,
    types: &[ValType],
    params: u32,
    values: Range<u32>,
    plan: &mut Plan,
) -> Result<WasmFunction, String> {
    let bytes = body.into_raw_body();
    let parsed = FunctionBody::new(BinaryReader::new(&bytes, 0));
    let input = parsed
        .get_binary_reader_for_operators()
        .map_err(|e| e.to_string())?;
    let mut reader = OperatorsReader::new_with_allocs(input, std::mem::take(&mut plan.allocations));
    let start = reader.original_position() as usize;
    let Plan {
        edits,
        lives,
        compact,
        free,
        ..
    } = plan;
    edits.clear();
    lives.clear();
    lives.resize_with(
        types.len() - (values.start - params) as usize,
        Lifetime::default,
    );
    compact.clear();
    compact.extend_from_slice(&types[..(values.start - params) as usize]);
    for pool in free.iter_mut() {
        pool.clear();
    }
    let mut region = 0;
    let mut previous = None;
    while !reader.eof() {
        let at = reader.original_position() as usize;
        let event = reader
            .visit_operator(&mut Scan)
            .map_err(|e| e.to_string())?;
        let end = reader.original_position() as usize;
        let preceding = previous.take();
        let (index, action) = match event {
            Event::Local(i, action) => (i, action),
            Event::Boundary => {
                region += 1;
                continue;
            }
            Event::Invert(op) => {
                previous = Some((at, op));
                continue;
            }
            Event::Eqz => {
                if let Some((from, op)) = preceding {
                    edits.push(Edit {
                        range: from..end,
                        action: Action::Replace(op),
                    });
                }
                continue;
            }
            Event::Other => continue,
        };
        if index < values.start {
            continue;
        }
        let life = &mut lives[(index - values.start) as usize];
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
    plan.allocations = reader.into_allocations();
    // With no intervening instruction the value is already on the stack.
    for i in values.clone() {
        let life = &mut lives[(i - values.start) as usize];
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
    for (position, edit) in edits.iter().enumerate() {
        let i = match edit.action {
            Action::Get(i) | Action::Set(i) | Action::Tee(i) => i,
            _ => continue,
        };
        let id = (i - params) as usize;
        let life = &mut lives[(i - values.start) as usize];
        let ty = types[id];
        let pool = match ty {
            ValType::I32 => &mut free[0],
            ValType::I64 => &mut free[1],
            ValType::F32 => &mut free[2],
            ValType::F64 => &mut free[3],
            _ => return Err("unsupported temporary local type".into()),
        };
        if position == life.first {
            let available = if life.reusable { pool.pop() } else { None };
            life.slot = available.unwrap_or_else(|| {
                compact.push(ty);
                params + compact.len() as u32 - 1
            });
        }
        if position == life.last && life.reusable {
            pool.push(life.slot);
        }
    }
    let mut result = declare_locals(compact, &mut plan.runs);
    let slot = |i: u32| lives[(i - values.start) as usize].slot;
    let mut cursor = start;
    for edit in edits.drain(..) {
        result.raw(bytes[cursor..edit.range.start].iter().copied());
        cursor = edit.range.end;
        result.instruction(&match edit.action {
            Action::Get(i) => WasmInstruction::LocalGet(slot(i)),
            Action::Set(i) => WasmInstruction::LocalSet(slot(i)),
            Action::Tee(i) => WasmInstruction::LocalTee(slot(i)),
            Action::Replace(op) => {
                result.instruction(op);
                continue;
            }
            Action::Skip => continue,
        });
    }
    result.raw(bytes[cursor..].iter().copied());
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reused_local_runs_match_encoder_across_function_boundaries() {
        let mut runs = Vec::new();
        let mixed = [ValType::I32, ValType::I64, ValType::I64, ValType::I32];
        for types in [mixed.as_slice(), &[], &[ValType::F32; 128], &mixed] {
            assert_eq!(
                declare_locals(types, &mut runs).into_raw_body(),
                WasmFunction::new_with_locals_types(types.iter().copied()).into_raw_body()
            );
        }
    }

    fn check(types: &[ValType], input: WasmFunction, expected: WasmFunction) {
        let actual = rewrite(input, types, 0, 0..types.len() as u32, &mut Plan::default()).unwrap();
        assert_eq!(actual.into_raw_body(), expected.into_raw_body());
    }

    #[test]
    fn scratch_reuse_preserves_parameter_offsets_and_resets_pools() {
        let mut plan = Plan::default();
        // Each input has a placeholder declaration vector, just like the
        // emitter. Index 0 is a parameter, 1 is a source local and the
        // final index is a private scratch register.
        for n in [130, 2, 65, 2] {
            let mut types = vec![ValType::I32; n + 1];
            types.push(ValType::I64);
            let mut input = WasmFunction::new([]);
            input.instructions().local_get(0).local_set(1);
            for i in 2..n as u32 + 2 {
                input
                    .instructions()
                    .local_get(1)
                    .local_set(i)
                    .nop()
                    .local_get(i)
                    .drop();
            }
            input
                .instructions()
                .i64_const(7)
                .local_set(n as u32 + 2)
                .end();
            let actual = rewrite(input, &types, 1, 2..n as u32 + 2, &mut plan).unwrap();
            let mut expected = WasmFunction::new([(2, ValType::I32), (1, ValType::I64)]);
            expected.instructions().local_get(0).local_set(1);
            for _ in 0..n {
                expected
                    .instructions()
                    .local_get(1)
                    .local_set(2)
                    .nop()
                    .local_get(2)
                    .drop();
            }
            expected.instructions().i64_const(7).local_set(3).end();
            assert_eq!(actual.into_raw_body(), expected.into_raw_body());
        }
    }

    #[test]
    fn consecutive_predicates_do_not_fold_across_boundaries() {
        let mut input = WasmFunction::new([]);
        input
            .instructions()
            .i32_const(1)
            .i32_const(2)
            .i32_ne()
            .nop()
            .i32_eqz()
            .drop()
            .i32_const(0)
            .if_(BlockType::Empty)
            .i32_const(2)
            .i32_const(3)
            .i32_ge_u()
            .i32_eqz()
            .drop()
            .end()
            .end();
        let mut expected = WasmFunction::new([]);
        expected
            .instructions()
            .i32_const(1)
            .i32_const(2)
            .i32_ne()
            .nop()
            .i32_eqz()
            .drop()
            .i32_const(0)
            .if_(BlockType::Empty)
            .i32_const(2)
            .i32_const(3)
            .i32_lt_u()
            .drop()
            .end()
            .end();
        check(&[], input, expected);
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
