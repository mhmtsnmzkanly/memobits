//! Data-only typed control-flow IR. Construction and semantic proof belong to
//! analysis passes; `validate` performs structural and selected type checks.

mod heap_strings;
mod ids;
mod inst;
mod ops;
mod owner_model;
mod program;
mod type_dependencies;
mod type_queries;
mod types;
mod validate;
pub use validate::is_host_import;

pub use heap_strings::HeapStrings;
pub use ids::{
    BlockId, CanonicalFunction, CanonicalType, FunctionId, LoanId, LocalId, TypeId, ValueId,
    HOST_IMPORT_MODULE,
};
pub use inst::{
    Edge, Instruction, InstructionEffects, InstructionKind, Terminator, TerminatorKind,
};
pub use ops::{
    ArrayInit, BinaryOp, Constant, InterpolationAlignment, InterpolationFormat, InterpolationPart,
    InterpolationRadix, Operand, Source, StringSearchMode, UnaryOp, UseMode,
};
pub use owner_model::{
    is_nominal_string_owner, is_string_owner_transport, is_tuple_owner, owns_heap_storage,
    OwnerStructDef, OwnerTyView, OwnerTypeModel,
};
pub use program::{
    Block, Function, Local, LocalKind, Program, ValidatedHeap, ValidatedProgram, ValidationError,
    VerificationCache, VerifiedRevision,
};
pub use type_queries::{borrowed_string_option_count_in, borrowed_string_option_depth_in};
pub use types::{
    Access, EntryOutcome, ErrorAncestry, FieldDef, ParameterType, Primitive, Signature, Type,
    TypeDef, TypeDefKind, VariantDef,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_program_is_structurally_valid() {
        assert_eq!(Program::default().validate(), Ok(()));
    }

    #[test]
    fn canonical_paths_keep_module_boundaries() {
        let a = CanonicalFunction {
            package: "demo".into(),
            module: vec!["math".into(), "vector".into()],
            name: "length".into(),
        };
        let b = CanonicalFunction {
            package: "demo".into(),
            module: vec!["math_vector".into()],
            name: "length".into(),
        };
        assert_ne!(a, b);
    }
}
