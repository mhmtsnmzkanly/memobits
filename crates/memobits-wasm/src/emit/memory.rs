//! Frame addresses, memory arguments and typed loads and stores.
use super::*;

// Address-taken owners live exclusively in their frame cells. The arithmetic
// helpers use Wasm locals as instruction-scoped snapshots, refreshed on every
// operand use; assignments never update a second persistent owner copy.
pub(crate) fn emit_address(body: &mut WasmFunction, frame: FrameState, offset: u32) {
    emit_relative_address(body, frame.base, offset);
}

/// Unaligned-safe memory argument: the hint is the weakest, so any struct
/// offset validates.
pub(crate) fn swap_arg(offset: u32, _natural: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

pub(crate) fn memory_arg(kind: Primitive) -> MemArg {
    let (_, align) = storage_layout(kind).expect("validated reference primitive");
    MemArg {
        offset: 0,
        align: align.trailing_zeros(),
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

pub(crate) fn emit_load(body: &mut WasmFunction, kind: Primitive) {
    // References are created only from live owner cells and never cross the
    // export ABI. Private memory receives only validated typed stores, so Bool
    // cells remain 0/1 and reference addresses need no host-pointer checks.
    emit_load_at(body, kind, 0);
}

// Only use static offsets from validated layouts. Wasm effective addresses
// do not wrap like i32.add, so arbitrary dynamic offsets must stay explicit.
pub(crate) fn emit_load_at(body: &mut WasmFunction, kind: Primitive, offset: u32) {
    let mut arg = memory_arg(kind);
    arg.offset = u64::from(offset);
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

pub(crate) fn emit_store(body: &mut WasmFunction, kind: Primitive) {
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

pub(crate) fn reference_primitive(
    function: &Function,
    operand: &Operand,
) -> Result<Primitive, String> {
    match value_type(function, operand)? {
        Type::Reference { inner, .. } => match **inner {
            Type::Primitive(kind) if kind != Primitive::Unit => Ok(kind),
            Type::Reference { .. } => Ok(Primitive::U32),
            _ => Err("unsupported reference pointee".into()),
        },
        _ => Err("expected primitive reference".into()),
    }
}

pub(crate) fn emit_relative_address(body: &mut WasmFunction, base: u32, offset: u32) {
    body.instruction(&WasmInstruction::LocalGet(base));
    if offset != 0 {
        body.instruction(&WasmInstruction::I32Const(offset as i32));
        body.instruction(&WasmInstruction::I32Add);
    }
}

/// Stack: destination, source. A single load before the store also handles
/// overlap. Never split a larger transfer into partially committing stores.
pub(crate) fn copy_cell(body: &mut WasmFunction, bytes: u32) {
    let arg = swap_arg(0, 0);
    let mut ins = body.instructions();
    match bytes {
        1 => {
            ins.i32_load8_u(arg).i32_store8(arg);
        }
        2 => {
            ins.i32_load16_u(arg).i32_store16(arg);
        }
        4 => {
            ins.i32_load(arg).i32_store(arg);
        }
        8 => {
            ins.i64_load(arg).i64_store(arg);
        }
        _ => {
            ins.i32_const(bytes as i32).memory_copy(0, 0);
        }
    }
}

#[test]
fn cell_moves_preserve_overlap_and_fail_before_writing() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, FunctionSection, MemorySection, MemoryType, Module,
        TypeSection,
    };
    let engine = wasmi::Engine::default();
    for n in [1, 2, 3, 4, 8, 12] {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32; 2], []);
        module.section(&types);
        module.section(FunctionSection::new().function(0));
        module.section(MemorySection::new().memory(MemoryType {
            minimum: 1,
            maximum: Some(1),
            memory64: false,
            shared: false,
            page_size_log2: None,
        }));
        module.section(
            ExportSection::new()
                .export("move", ExportKind::Func, 0)
                .export("m", ExportKind::Memory, 0),
        );
        let mut f = WasmFunction::new([]);
        f.instructions().local_get(0).local_get(1);
        copy_cell(&mut f, n);
        f.instructions().end();
        module.section(CodeSection::new().function(&f));
        let wasm = wasmi::Module::new(&engine, &module.finish()[..]).unwrap();
        let mut store = wasmi::Store::new(&engine, ());
        let inst = wasmi::Linker::new(&engine)
            .instantiate_and_start(&mut store, &wasm)
            .unwrap();
        let mv = inst
            .get_typed_func::<(u32, u32), ()>(&store, "move")
            .unwrap();
        let m = inst.get_memory(&store, "m").unwrap();
        let mut expected: Vec<_> = (0..=255u8).cycle().take(65536).collect();
        m.write(&mut store, 0, &expected).unwrap();
        for (dst, src) in [(2, 1), (1, 2), (3, 3)] {
            mv.call(&mut store, (dst, src)).unwrap();
            expected.copy_within(src as usize..(src + n) as usize, dst as usize);
            assert_eq!(m.data(&store), expected);
        }
        let bad = 65537 - n;
        for pair in [(bad, 1), (1, bad)] {
            assert!(mv.call(&mut store, pair).is_err());
            assert_eq!(m.data(&store), expected);
        }
    }
}
