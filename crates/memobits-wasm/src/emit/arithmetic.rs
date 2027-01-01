//! Checked primitive arithmetic, comparisons and trap emission.
use super::*;

pub(crate) fn arithmetic_reason(op: BinaryOp) -> TrapReason {
    match op {
        BinaryOp::Add => TrapReason::Add,
        BinaryOp::Subtract => TrapReason::Subtract,
        _ => TrapReason::Multiply,
    }
}

/// Trap when the condition on the stack is true, recording why and where.
pub(crate) fn trap_if(body: &mut WasmFunction, site: Site, reason: TrapReason) {
    body.instruction(&WasmInstruction::If(BlockType::Empty));
    site.record(body, reason);
    body.instruction(&WasmInstruction::Unreachable);
    body.instruction(&WasmInstruction::End);
}

pub(crate) fn emit_unary(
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
            memobits_core::arithmetic::emit_absolute(
                memobits_core::EmitContext {
                    body,
                    kind: kind.integer_kind().ok_or("expected an integer")?,
                    receiver: input,
                    argument: None,
                },
                |body| trap_if(body, site, TrapReason::Negate),
            )?;
        }
        (UnaryOp::Float(operation), Type::Primitive(kind @ (Primitive::F32 | Primitive::F64))) => {
            operation.emit(body, input, *kind == Primitive::F64);
        }
        (UnaryOp::Core(operation), Type::Primitive(kind)) => {
            operation.emit(memobits_core::EmitContext {
                body,
                kind: kind
                    .integer_kind()
                    .ok_or("Core method requires an integer")?,
                receiver: input,
                argument: None,
            })?;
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

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_binary(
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

pub(crate) fn primitive_eq(kind: Primitive) -> WasmInstruction<'static> {
    match kind {
        Primitive::I64 | Primitive::U64 => WasmInstruction::I64Eq,
        Primitive::F32 => WasmInstruction::F32Eq,
        Primitive::F64 => WasmInstruction::F64Eq,
        _ => WasmInstruction::I32Eq,
    }
}

pub(crate) fn emit_compare(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    ty: &Type,
) -> Result<(), String> {
    body.instruction(&WasmInstruction::LocalGet(left));
    body.instruction(&WasmInstruction::LocalGet(right));
    emit_stack_compare(body, op, ty)
}

pub(super) fn emit_stack_compare(
    body: &mut WasmFunction,
    op: BinaryOp,
    ty: &Type,
) -> Result<(), String> {
    let Type::Primitive(kind) = ty else {
        return Err("comparison requires primitive operands".into());
    };
    if *kind == Primitive::Char && !matches!(op, BinaryOp::Equal | BinaryOp::NotEqual) {
        return Err("Char supports equality comparisons only".into());
    }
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

pub(crate) fn int_compare(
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
pub(crate) fn emit_narrow_integer(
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

    use memobits_core::Math;
    let arithmetic = match op {
        BinaryOp::Add => Math::Add,
        BinaryOp::Subtract => Math::Sub,
        BinaryOp::Multiply => Math::Mul,
        _ => return Err("unsupported narrow integer operation".into()),
    };
    let kind = kind.integer_kind().ok_or("expected an integer operand")?;
    memobits_core::arithmetic::emit_narrow_into(
        memobits_core::EmitContext {
            body,
            kind,
            receiver: left,
            argument: Some(right),
        },
        arithmetic,
        output,
        scratch,
        |body| trap_if(body, site, arithmetic_reason(op)),
    )
}

pub(crate) fn emit_wide_integer(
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

#[cfg(test)]
mod tests {
    use super::*;

    fn checked_module(primitive: Primitive, op: BinaryOp, output: u32) -> Vec<u8> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32; 2], [ValType::I32]);
        module.section(&types);
        module.section(FunctionSection::new().function(0));
        module.section(GlobalSection::new().global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        ));
        module.section(
            ExportSection::new()
                .export("run", ExportKind::Func, 0)
                .export("trap", ExportKind::Global, 0),
        );
        // Validation must succeed without an i64 scratch on the native path.
        let native = primitive == Primitive::U32 && op != BinaryOp::Multiply && output != 0;
        let mut body = WasmFunction::new([(1, ValType::I32), (u32::from(!native), ValType::I64)]);
        emit_narrow_integer(
            &mut body,
            op,
            0,
            1,
            primitive,
            output,
            3,
            Site {
                global: 0,
                location: 13,
            },
        )
        .unwrap();
        body.instruction(&WasmInstruction::LocalGet(output));
        body.instruction(&WasmInstruction::End);
        module.section(CodeSection::new().function(&body));
        module.finish()
    }

    #[test]
    fn checked_arithmetic_preserves_boundaries_and_trap_sites() {
        let engine = wasmi::Engine::default();
        for primitive in [
            Primitive::U8,
            Primitive::I8,
            Primitive::U16,
            Primitive::I16,
            Primitive::U32,
            Primitive::I32,
        ] {
            let kind = primitive.integer_kind().unwrap();
            let (min, max) = (kind.min(), kind.max());
            let inputs = [
                min,
                min + 1,
                -1,
                0,
                1,
                2,
                max / 2,
                max / 2 + 1,
                max - 1,
                max,
            ];
            for op in [BinaryOp::Add, BinaryOp::Subtract, BinaryOp::Multiply] {
                for output in [0, 1, 2] {
                    let bytes = checked_module(primitive, op, output);
                    let module = wasmi::Module::new(&engine, &bytes[..]).unwrap();
                    let mut store = wasmi::Store::new(&engine, ());
                    let instance = wasmi::Linker::new(&engine)
                        .instantiate_and_start(&mut store, &module)
                        .unwrap();
                    let run = instance
                        .get_typed_func::<(i32, i32), i32>(&store, "run")
                        .unwrap();
                    let trap = instance.get_global(&store, "trap").unwrap();
                    for left in inputs.into_iter().filter(|v| kind.contains(*v)) {
                        for right in inputs.into_iter().filter(|v| kind.contains(*v)) {
                            let expected = match op {
                                BinaryOp::Add => left + right,
                                BinaryOp::Subtract => left - right,
                                BinaryOp::Multiply => left * right,
                                _ => unreachable!(),
                            };
                            trap.set(&mut store, wasmi::Val::I32(0)).unwrap();
                            let actual = run.call(&mut store, (left as i32, right as i32));
                            let recorded = trap.get(&store).i32().unwrap();
                            if kind.contains(expected) {
                                assert_eq!(actual.unwrap(), expected as i32);
                                assert_eq!(recorded, 0);
                            } else {
                                assert!(actual.is_err());
                                assert_eq!(
                                    recorded,
                                    (13 << 8) | i32::from(arithmetic_reason(op).code())
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
