use crate::ids::{BlockId, CanonicalFunction, FunctionId, LocalId, ValueId};
use crate::inst::{Instruction, Terminator};
use crate::types::{Signature, Type, TypeDef};
use memobits_diagnostics::Span;

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LocalKind {
    /// A source binding, parameter or ordinary compiler temporary.
    #[default]
    Ordinary,
    /// Compiler-created sink for a match payload that the pattern ignores
    /// (`_`). Ownership validation does not treat an ignored heap payload as
    /// an accepted immediate consuming match.
    DiscardedMatchPayload,
    /// A List capacity constructor with a statically known request. Backends
    /// may use this metadata for fixed-memory sizing; it has no runtime effect.
    ListCapacityRequest(u32),
    /// A List constructor taking its capacity from this immutable parameter.
    /// A direct caller can supply a known amount for automatic heap sizing.
    ListCapacityParameter(usize),
    /// A constructor whose capacity comes from an immutable local alias.
    ListCapacityLocal(LocalId),
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Local {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub kind: LocalKind,
    pub span: Span,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    pub parameters: Vec<ValueId>,
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Function {
    pub path: CanonicalFunction,
    pub span: Span,
    pub signature: Signature,
    /// Local slots initialized by the corresponding incoming parameters.
    pub parameter_locals: Vec<LocalId>,
    pub locals: Vec<Local>,
    /// Types for function-local values, including block parameters.
    pub values: Vec<Type>,
    pub blocks: Vec<Block>,
    pub entry: BlockId,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Program {
    pub functions: Vec<Function>,
    /// User-defined types, indexed by `TypeId`.
    pub types: Vec<TypeDef>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ValidationError {
    pub function: Option<FunctionId>,
    pub block: Option<BlockId>,
    pub message: String,
}

/// Structural validity for one immutable revision. Ownership is a separate gate.
#[derive(Clone, Copy, Debug)]
pub struct ValidatedProgram<'a>(&'a Program);

impl Program {
    /// A transformed program must be validated again.
    ///
    /// ```compile_fail,E0502
    /// let mut program = memobits_ir::Program::default();
    /// let view = program.validated().unwrap();
    /// program.functions.clear();
    /// let _ = view.program();
    /// ```
    pub fn validated(&self) -> Result<ValidatedProgram<'_>, Vec<ValidationError>> {
        self.validate()?;
        Ok(ValidatedProgram(self))
    }
}

impl<'a> ValidatedProgram<'a> {
    pub fn program(self) -> &'a Program {
        self.0
    }
}

impl Function {
    /// The immediately preceding definition must supply the exact SSA
    /// index. A fixed array's length cannot change through an alias.
    pub fn fixed_index_in_bounds(&self, block: &Block, at: usize) -> bool {
        use crate::{Constant, InstructionKind, Source};
        let Some((previous, current)) = at
            .checked_sub(1)
            .and_then(|i| block.instructions.get(i).zip(block.instructions.get(at)))
        else {
            return false;
        };
        let InstructionKind::ElementAddr { base, index, .. } = current.kind else {
            return false;
        };
        let Source::Value(id) = index.source else {
            return false;
        };
        if previous.output != Some(id) {
            return false;
        }
        let InstructionKind::Constant(Constant::Integer(text)) = &previous.kind else {
            return false;
        };
        let Some(Type::Primitive(primitive)) = self.values.get(id.0 as usize) else {
            return false;
        };
        let (Some(kind), Ok(n)) = (primitive.integer_kind(), text.parse::<u32>()) else {
            return false;
        };
        if i128::from(n) > kind.max() {
            return false;
        }
        let ty = match base.source {
            Source::Local(local) => self.locals.get(local.0 as usize).map(|l| &l.ty),
            Source::Value(value) => self.values.get(value.0 as usize),
            Source::Function(_) => None,
        };
        let array = match ty {
            Some(Type::Reference { inner, .. }) => inner.as_ref(),
            Some(ty) => ty,
            None => return false,
        };
        matches!(array, Type::Array { len, .. } if n < *len)
    }
}
