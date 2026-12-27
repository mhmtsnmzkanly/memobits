//! Scalar floating-point operations with WebAssembly rounding semantics.

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatOperation {
    Abs,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    Nearest,
    IsNan,
    IsFinite,
}

impl FloatOperation {
    pub fn resolve(name: &str) -> Option<Self> {
        Some(match name {
            "abs" => Self::Abs,
            "sqrt" => Self::Sqrt,
            "floor" => Self::Floor,
            "ceil" => Self::Ceil,
            "trunc" => Self::Trunc,
            "nearest" => Self::Nearest,
            "is_nan" => Self::IsNan,
            "is_finite" => Self::IsFinite,
            _ => return None,
        })
    }

    pub fn predicate(self) -> bool {
        matches!(self, Self::IsNan | Self::IsFinite)
    }

    #[cfg(feature = "wasm-encoder")]
    pub fn emit(self, body: &mut wasm_encoder::Function, input: u32, wide: bool) {
        use wasm_encoder::Instruction as I;
        body.instruction(&I::LocalGet(input));
        if self == Self::IsNan {
            body.instruction(&I::LocalGet(input));
            body.instruction(if wide { &I::F64Ne } else { &I::F32Ne });
        } else if self == Self::IsFinite {
            body.instruction(if wide { &I::F64Abs } else { &I::F32Abs });
            if wide {
                body.instruction(&I::F64Const(f64::INFINITY.into()));
                body.instruction(&I::F64Lt);
            } else {
                body.instruction(&I::F32Const(f32::INFINITY.into()));
                body.instruction(&I::F32Lt);
            }
        } else {
            body.instruction(match (self, wide) {
                (Self::Abs, false) => &I::F32Abs,
                (Self::Abs, true) => &I::F64Abs,
                (Self::Sqrt, false) => &I::F32Sqrt,
                (Self::Sqrt, true) => &I::F64Sqrt,
                (Self::Floor, false) => &I::F32Floor,
                (Self::Floor, true) => &I::F64Floor,
                (Self::Ceil, false) => &I::F32Ceil,
                (Self::Ceil, true) => &I::F64Ceil,
                (Self::Trunc, false) => &I::F32Trunc,
                (Self::Trunc, true) => &I::F64Trunc,
                (Self::Nearest, false) => &I::F32Nearest,
                (Self::Nearest, true) => &I::F64Nearest,
                _ => unreachable!(),
            });
        }
    }
}
