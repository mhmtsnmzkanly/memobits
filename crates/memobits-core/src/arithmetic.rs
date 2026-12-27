//! Checked integer arithmetic. The backend owns trap locations.
use crate::{EmitContext, Math};
use wasm_encoder::{Function, Instruction as I};

/// Store the checked result directly in an i32 output local. The callback
/// consumes the overflow flag and must trap on failure.
pub fn emit_narrow_into(
    ctx: EmitContext<'_>,
    op: Math,
    output: u32,
    scratch: u32,
    mut trap_if: impl FnMut(&mut Function),
) -> Result<(), String> {
    // A wrapped unsigned sum is smaller than its left operand exactly on
    // carry. A wrapped difference is larger exactly on borrow. Keep the
    // widened path when storing the result would overwrite that operand.
    if ctx.kind.bits == 32 && !ctx.kind.signed && output != ctx.receiver {
        let native = match op {
            Math::Add => Some((I::I32Add, I::I32LtU)),
            Math::Sub => Some((I::I32Sub, I::I32GtU)),
            Math::Mul => None,
        };
        if let Some((operation, overflow)) = native {
            let right = ctx.argument.ok_or("missing arithmetic operand")?;
            ctx.body.instruction(&I::LocalGet(ctx.receiver));
            ctx.body.instruction(&I::LocalGet(right));
            ctx.body.instruction(&operation);
            ctx.body.instruction(&I::LocalTee(output));
            ctx.body.instruction(&I::LocalGet(ctx.receiver));
            ctx.body.instruction(&overflow);
            trap_if(ctx.body);
            return Ok(());
        }
    }
    emit_narrow(
        EmitContext {
            body: &mut *ctx.body,
            ..ctx
        },
        op,
        scratch,
        trap_if,
    )?;
    ctx.body.instruction(&I::LocalSet(output));
    Ok(())
}

/// Leave the normalized result on the stack. The callback consumes a
/// boolean and traps when true, preserving the caller's source location.
pub fn emit_narrow(
    ctx: EmitContext<'_>,
    op: Math,
    scratch: u32,
    mut trap_if: impl FnMut(&mut Function),
) -> Result<(), String> {
    let EmitContext {
        body,
        kind,
        receiver,
        argument,
    } = ctx;
    if !matches!(kind.bits, 8 | 16 | 32) {
        return Err("expected a narrow integer".into());
    }
    let right = argument.ok_or("missing arithmetic operand")?;
    let instruction = match op {
        Math::Add => I::I64Add,
        Math::Sub => I::I64Sub,
        Math::Mul => I::I64Mul,
    };
    for local in [receiver, right] {
        body.instruction(&I::LocalGet(local));
        body.instruction(if kind.signed {
            &I::I64ExtendI32S
        } else {
            &I::I64ExtendI32U
        });
    }
    body.instruction(&instruction);
    body.instruction(&I::LocalTee(scratch));
    // Translate [min, max] to [0, max - min]. Values below min wrap to
    // large unsigned values, so a single check catches both boundaries.
    if kind.signed {
        body.instruction(&I::I64Const(-kind.min() as i64));
        body.instruction(&I::I64Add);
    }
    body.instruction(&I::I64Const((kind.max() - kind.min()) as i64));
    body.instruction(&I::I64GtU);
    trap_if(body);
    body.instruction(&I::LocalGet(scratch));
    body.instruction(&I::I32WrapI64);
    Ok(())
}

/// Absolute value traps on the most negative signed value.
pub fn emit_absolute(
    ctx: EmitContext<'_>,
    trap_if: impl FnOnce(&mut Function),
) -> Result<(), String> {
    use wasm_encoder::{BlockType, ValType};
    let EmitContext {
        body,
        kind,
        receiver: input,
        argument,
    } = ctx;
    if !kind.signed || !matches!(kind.bits, 8 | 16 | 32 | 64) || argument.is_some() {
        return Err("absolute value requires a signed integer".into());
    }
    let minimum = kind.min() as i64;
    let wide = kind.wide();
    body.instruction(&I::LocalGet(input));
    if wide {
        body.instruction(&I::I64Const(minimum));
    } else {
        body.instruction(&I::I32Const(minimum as i32));
    }
    body.instruction(if wide { &I::I64Eq } else { &I::I32Eq });
    trap_if(body);
    body.instruction(&I::LocalGet(input));
    if wide {
        body.instruction(&I::I64Const(0));
    } else {
        body.instruction(&I::I32Const(0));
    }
    body.instruction(if wide { &I::I64LtS } else { &I::I32LtS });
    if wide {
        body.instruction(&I::If(BlockType::Result(ValType::I64)));
    } else {
        body.instruction(&I::If(BlockType::Result(ValType::I32)));
    }
    if wide {
        body.instruction(&I::I64Const(0));
    } else {
        body.instruction(&I::I32Const(0));
    }
    body.instruction(&I::LocalGet(input));
    body.instruction(if wide { &I::I64Sub } else { &I::I32Sub });
    body.instruction(&I::Else);
    body.instruction(&I::LocalGet(input));
    body.instruction(&I::End);

    Ok(())
}
/// Push the result in `scratch` as the value of `kind` (wrap narrow types).
pub fn push_payload(body: &mut Function, kind: crate::IntKind, scratch: u32) {
    body.instruction(&I::LocalGet(scratch));
    if !kind.wide() {
        body.instruction(&I::I32WrapI64);
    }
}
