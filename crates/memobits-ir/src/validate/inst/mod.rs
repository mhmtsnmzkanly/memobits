mod aggregate;
mod call;
mod list;
mod memory;
mod scalar;
mod string;

pub(crate) use aggregate::validate_extract_consumption;

use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::program::{Function, Program, ValidationError};
use crate::validate::output_type;

pub(crate) fn validate_instruction(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    let out = output_type(function, instruction.output);
    match &instruction.kind {
        InstructionKind::CharFromU32 { .. }
        | InstructionKind::Assert { .. }
        | InstructionKind::DropLocal { .. }
        | InstructionKind::Constant(_)
        | InstructionKind::Capture(_)
        | InstructionKind::Copy { .. }
        | InstructionKind::Unary { .. }
        | InstructionKind::Cast { .. }
        | InstructionKind::Binary { .. }
        | InstructionKind::Assign { .. } => {
            scalar::validate(program, function, instruction, out, errors, id, block)
        }
        InstructionKind::AppendString { .. }
        | InstructionKind::ValidateUtf8 { .. }
        | InstructionKind::InitInterpolatedString { .. }
        | InstructionKind::InitConcatString { .. }
        | InstructionKind::StringEquals { .. }
        | InstructionKind::EndStringLocal { .. }
        | InstructionKind::StringLen { .. }
        | InstructionKind::StringSearch { .. }
        | InstructionKind::StringIsCharBoundary { .. }
        | InstructionKind::StringByteAt { .. }
        | InstructionKind::StringScalarAt { .. }
        | InstructionKind::StringNextScalar { .. }
        | InstructionKind::StringSlice { .. }
        | InstructionKind::StringView { .. }
        | InstructionKind::StringScalarRead { .. }
        | InstructionKind::ReplaceStringField { .. } => {
            string::validate(program, function, instruction, out, errors, id, block)
        }
        InstructionKind::EmptyList
        | InstructionKind::EndListLocal { .. }
        | InstructionKind::ListClear { .. }
        | InstructionKind::ListReserve { .. }
        | InstructionKind::ListTryReserve { .. }
        | InstructionKind::ListShrink { .. }
        | InstructionKind::ListPop { .. }
        | InstructionKind::ListPush { .. }
        | InstructionKind::ListRemove { .. }
        | InstructionKind::ListInsert { .. }
        | InstructionKind::ListGet { .. }
        | InstructionKind::ListRead { .. }
        | InstructionKind::CollectionSearch { .. }
        | InstructionKind::ListLen { .. }
        | InstructionKind::ListCapacity { .. } => {
            list::validate(program, function, instruction, out, errors, id, block)
        }
        InstructionKind::EndStructLocal { .. }
        | InstructionKind::ArrayNew { .. }
        | InstructionKind::StructNew { .. }
        | InstructionKind::EnumNew { .. }
        | InstructionKind::Extract { .. }
        | InstructionKind::EnumTag { .. }
        | InstructionKind::VariantExtract { .. } => {
            aggregate::validate(program, function, instruction, out, errors, id, block)
        }
        InstructionKind::Borrow { .. }
        | InstructionKind::ElementAddr { .. }
        | InstructionKind::FieldAddr { .. }
        | InstructionKind::VariantAddr { .. }
        | InstructionKind::Load { .. }
        | InstructionKind::SwapPlaces { .. }
        | InstructionKind::Store { .. } => {
            memory::validate(program, function, instruction, out, errors, id, block)
        }
        InstructionKind::ClosureNew { .. }
        | InstructionKind::ClosureOwned { .. }
        | InstructionKind::Call { .. } => {
            call::validate(program, function, instruction, out, errors, id, block)
        }
    }
}
