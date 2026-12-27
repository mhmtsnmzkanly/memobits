#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Count {
    Ones,
    Zeros,
    LeadingZeros,
    TrailingZeros,
    LeadingOnes,
    TrailingOnes,
}

/// Rust-compatible integer bit counts. The result is always in `0..=bits`.
pub(crate) fn evaluate(method: Count, width: u32, value: i128) -> u32 {
    assert!(matches!(width, 8 | 16 | 32 | 64));
    let mask = (1u128 << width) - 1;
    let value = (value as u128) & mask;
    let inverse = !value & mask;
    match method {
        Count::Ones => value.count_ones(),
        Count::Zeros => width - value.count_ones(),
        Count::LeadingZeros => value.leading_zeros() - (128 - width),
        Count::TrailingZeros => value.trailing_zeros().min(width),
        Count::LeadingOnes => inverse.leading_zeros() - (128 - width),
        Count::TrailingOnes => inverse.trailing_zeros().min(width),
    }
}

#[cfg(feature = "wasm-encoder")]
pub(crate) use wasm::emit;
#[cfg(feature = "wasm-encoder")]
mod wasm {
    use super::Count;
    use wasm_encoder::{
        BlockType, Function as WasmFunction, Instruction as WasmInstruction, ValType,
    };
    fn emit_bit_pattern(body: &mut WasmFunction, input: u32, bits: u32, invert: bool) {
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
    }

    pub fn emit(body: &mut WasmFunction, op: Count, input: u32, bits: u32) -> Result<(), String> {
        let inverted = matches!(op, Count::LeadingOnes | Count::TrailingOnes);
        if matches!(op, Count::Zeros | Count::Ones) {
            if op == Count::Zeros {
                body.instruction(&WasmInstruction::I32Const(bits as i32));
            }
            emit_bit_pattern(body, input, bits, false);
            if bits == 64 {
                body.instruction(&WasmInstruction::I64Popcnt);
                body.instruction(&WasmInstruction::I32WrapI64);
            } else {
                body.instruction(&WasmInstruction::I32Popcnt);
            }
            if op == Count::Zeros {
                body.instruction(&WasmInstruction::I32Sub);
            }
        } else if matches!(op, Count::LeadingZeros | Count::LeadingOnes) {
            emit_bit_pattern(body, input, bits, inverted);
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
            emit_bit_pattern(body, input, bits, inverted);
            body.instruction(&WasmInstruction::I32Eqz);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            body.instruction(&WasmInstruction::I32Const(bits as i32));
            body.instruction(&WasmInstruction::Else);
            emit_bit_pattern(body, input, bits, inverted);
            body.instruction(&WasmInstruction::I32Ctz);
            body.instruction(&WasmInstruction::End);
        } else {
            emit_bit_pattern(body, input, bits, inverted);
            if bits == 64 {
                body.instruction(&WasmInstruction::I64Ctz);
                body.instruction(&WasmInstruction::I32WrapI64);
            } else {
                body.instruction(&WasmInstruction::I32Ctz);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::{CoreRegistry, IntKind};

    #[test]
    fn signed_byte_folding_matches_native_counts() {
        for n in i8::MIN..=i8::MAX {
            for (name, expected) in [
                ("count_ones", n.count_ones()),
                ("count_zeros", n.count_zeros()),
                ("leading_ones", n.leading_ones()),
                ("leading_zeros", n.leading_zeros()),
                ("trailing_ones", n.trailing_ones()),
                ("trailing_zeros", n.trailing_zeros()),
            ] {
                assert_eq!(
                    CoreRegistry::resolve(name).unwrap().fold(
                        IntKind::from_name("i8").unwrap(),
                        n.into(),
                        None
                    ),
                    crate::Fold::Integer(expected.into())
                );
            }
        }
    }
}
