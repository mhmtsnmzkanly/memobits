//! Integer exponentiation with source-located overflow supplied by the backend.
use crate::{arithmetic::push_payload, overflow::emit_arith_flag, IntKind as Kind, Math as Arith};
use wasm_encoder::{BlockType, Function as WasmFunction, Instruction as I};
pub fn emit(
    ctx: crate::EmitContext<'_>,
    output: u32,
    scratch: u32,
    count: u32,
    trap: &mut impl FnMut(&mut WasmFunction),
) -> Result<(), String> {
    let crate::EmitContext {
        body,
        kind,
        receiver: base,
        argument,
    } = ctx;
    let exponent = argument.ok_or("missing exponent")?;

    body.instruction(if kind.wide() {
        &I::I64Const(1)
    } else {
        &I::I32Const(1)
    });
    body.instruction(&I::LocalSet(output));
    body.instruction(&I::LocalGet(exponent));
    body.instruction(&I::LocalSet(count));

    // Exponent zero returns one. Handle 0, 1 and signed -1 directly so even
    // very large exponents finish quickly; every other base overflows within
    // at most the integer width's number of multiplications.
    body.instruction(&I::LocalGet(count));
    body.instruction(&I::I32Eqz);
    body.instruction(&I::If(BlockType::Empty));
    body.instruction(&I::Else);
    body.instruction(&I::LocalGet(base));
    body.instruction(if kind.wide() { &I::I64Eqz } else { &I::I32Eqz });
    body.instruction(&I::If(BlockType::Empty));
    body.instruction(if kind.wide() {
        &I::I64Const(0)
    } else {
        &I::I32Const(0)
    });
    body.instruction(&I::LocalSet(output));
    body.instruction(&I::Else);

    body.instruction(&I::LocalGet(base));
    body.instruction(if kind.wide() {
        &I::I64Const(1)
    } else {
        &I::I32Const(1)
    });
    body.instruction(if kind.wide() { &I::I64Eq } else { &I::I32Eq });
    body.instruction(&I::If(BlockType::Empty));
    body.instruction(&I::Else);
    if kind.signed {
        body.instruction(&I::LocalGet(base));
        body.instruction(if kind.wide() {
            &I::I64Const(-1)
        } else {
            &I::I32Const(-1)
        });
        body.instruction(if kind.wide() { &I::I64Eq } else { &I::I32Eq });
        body.instruction(&I::If(BlockType::Empty));
        body.instruction(&I::LocalGet(count));
        body.instruction(&I::I32Const(1));
        body.instruction(&I::I32And);
        body.instruction(&I::If(BlockType::Empty));
        body.instruction(if kind.wide() {
            &I::I64Const(-1)
        } else {
            &I::I32Const(-1)
        });
        body.instruction(&I::LocalSet(output));
        body.instruction(&I::End);
        body.instruction(&I::Else);
        emit_power_loop(body, kind, base, output, scratch, count, trap);
        body.instruction(&I::End);
    } else {
        emit_power_loop(body, kind, base, output, scratch, count, trap);
    }
    body.instruction(&I::End);
    body.instruction(&I::End);
    body.instruction(&I::End);
    Ok(())
}

fn emit_power_loop(
    body: &mut WasmFunction,
    kind: Kind,
    base: u32,
    output: u32,
    scratch: u32,
    count: u32,
    trap: &mut impl FnMut(&mut WasmFunction),
) {
    body.instruction(&I::Block(BlockType::Empty));
    body.instruction(&I::Loop(BlockType::Empty));
    body.instruction(&I::LocalGet(count));
    body.instruction(&I::I32Eqz);
    body.instruction(&I::BrIf(1));
    emit_arith_flag(body, Arith::Mul, kind, output, base, scratch);
    trap(body);
    push_payload(body, kind, scratch);
    body.instruction(&I::LocalSet(output));
    body.instruction(&I::LocalGet(count));
    body.instruction(&I::I32Const(1));
    body.instruction(&I::I32Sub);
    body.instruction(&I::LocalSet(count));
    body.instruction(&I::Br(0));
    body.instruction(&I::End);
    body.instruction(&I::End);
}
