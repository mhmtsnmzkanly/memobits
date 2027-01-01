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

/// Heap facts from full structural validation of a borrowed, typed program.
/// Ownership must still be checked on the enclosed view.
pub struct ValidatedHeap<'a> {
    checked: ValidatedProgram<'a>,
    strings: Vec<crate::HeapStrings>,
}

impl<'a> ValidatedHeap<'a> {
    pub fn checked(&self) -> ValidatedProgram<'a> {
        self.checked
    }

    pub fn strings(&self) -> &[crate::HeapStrings] {
        &self.strings
    }
}

impl Program {
    /// Always validate from scratch. No previous revision supplies facts.
    ///
    /// ```compile_fail,E0502
    /// let mut program = memobits_ir::Program::default();
    /// let facts = program.validated_heap().unwrap();
    /// program.functions.clear();
    /// let _ = facts.strings();
    /// ```
    pub fn validated_heap(&self) -> Result<ValidatedHeap<'_>, Vec<ValidationError>> {
        memobits_diagnostics::compiler_phase!(Verify);
        let globals = check_revision(self, None, &[], &mut Vec::new(), &mut Vec::new())?;
        Ok(ValidatedHeap {
            checked: ValidatedProgram(self),
            strings: globals.strings,
        })
    }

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
    /// Translate all source locations in a candidate function, including
    /// operands on outgoing edges. Discard the candidate on failure.
    /// The caller must prove source identity and supply a separate
    /// translation for any location outside the function.
    pub fn try_relocate(
        &mut self,
        destination: Span,
        mut outside: impl FnMut(&mut Span) -> Option<()>,
    ) -> Option<()> {
        let original = self.span;
        if original.source != destination.source
            || original.start >= original.end
            || original.end - original.start != destination.end.checked_sub(destination.start)?
        {
            return None;
        }
        self.span = destination;
        self.map_sites(|span| {
            if span.start >= span.end {
                return None;
            }
            if span.source != original.source
                || span.start < original.start
                || span.end > original.end
            {
                return outside(span);
            }
            // Both ranges have the same checked length.
            span.start = destination.start + (span.start - original.start);
            span.end = destination.start + (span.end - original.start);
            Some(())
        })
    }

    // Includes nested reads, transfers and outgoing edge arguments.
    fn map_sites(&mut self, mut map: impl FnMut(&mut Span) -> Option<()>) -> Option<()> {
        for local in &mut self.locals {
            map(&mut local.span)?;
        }
        for block in &mut self.blocks {
            for instruction in &mut block.instructions {
                if let Some(span) = &mut instruction.span {
                    map(span)?;
                }
            }
            if let Some(span) = &mut block.terminator.span {
                map(span)?;
            }
            let mut valid = Some(());
            let mut translate = |operand: &mut crate::Operand| {
                if let Some(span) = &mut operand.span {
                    valid = valid.and_then(|()| map(span));
                }
            };
            for instruction in &mut block.instructions {
                instruction.kind.for_each_operand_mut(&mut translate);
            }
            block.terminator.kind.for_each_operand_mut(translate);
            valid?;
        }
        Some(())
    }

    // Compare the entire owned candidate in its previous coordinates. Preflight
    // every site before mutating anything, including on malformed input. With
    // equal widths the translation is a bijection on these nonempty ranges.
    // The baseline is immutable and the candidate is restored even on a miss.
    fn same_after_move(&mut self, old: &Self) -> bool {
        let here = self.span;
        let there = old.span;
        if here.source != there.source
            || here.start == there.start
            || here.start >= here.end
            || there.start >= there.end
            || here.end - here.start != there.end - there.start
            || self.path != old.path
            || self
                .map_sites(|s| {
                    (s.source == here.source
                        && here.start <= s.start
                        && s.start < s.end
                        && s.end <= here.end)
                        .then_some(())
                })
                .is_none()
        {
            return false;
        }
        self.try_relocate(there, |_| None)
            .expect("preflighted function sites");
        let same = self == old;
        self.try_relocate(here, |_| None)
            .expect("inverse of a uniform translation");
        same
    }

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

mod dependencies;

struct CheckedGlobals {
    strings: Vec<crate::HeapStrings>,
    targets: Vec<(usize, usize)>,
}

/// Reuse structural checks against a single immutable baseline. Call
/// `validate` on the baseline itself before checking derived revisions.
/// Separate passes may reuse their own successful baseline checks only
/// when they depend on the same inputs.
pub struct VerificationCache<'a> {
    baseline: &'a Program,
    checked: Option<CheckedGlobals>,
    reused: Vec<bool>,
}

impl<'a> VerificationCache<'a> {
    pub fn new(baseline: &'a Program) -> Self {
        Self {
            baseline,
            checked: None,
            reused: Vec::new(),
        }
    }

    /// True only for functions skipped during the last successful check.
    pub fn reused(&self, index: usize) -> bool {
        self.reused.get(index) == Some(&true)
    }

    pub fn validate<'p>(
        &mut self,
        program: &'p Program,
    ) -> Result<ValidatedProgram<'p>, Vec<ValidationError>> {
        let baseline = std::ptr::eq(program, self.baseline);
        let previous = self
            .checked
            .as_ref()
            .filter(|_| !baseline)
            .map(|globals| (self.baseline, globals));
        let globals = check_revision(program, previous, &[], &mut self.reused, &mut Vec::new())?;
        if baseline {
            self.checked = Some(globals);
        }
        Ok(ValidatedProgram(program))
    }
}

/// An immutable, structurally checked snapshot for an editor session.
pub struct VerifiedRevision {
    program: Program,
    globals: CheckedGlobals,
    unchanged_inputs: Vec<bool>,
    reused: Vec<bool>,
}

impl VerifiedRevision {
    pub fn check(
        mut program: Program,
        previous: Option<&Self>,
    ) -> Result<Self, (Program, Vec<ValidationError>)> {
        let mut reused = Vec::new();
        let baseline = previous.map(|old| (&old.program, &old.globals));
        let mut unchanged_inputs = Vec::new();
        // This is only local equality evidence. The dependency comparison
        // still checks the current declarations, types, heap and call graph.
        let mut moved = Vec::new();
        if let Some((old, _)) = baseline {
            for (index, (a, b)) in old.functions.iter().zip(&mut program.functions).enumerate() {
                if a.span != b.span && b.same_after_move(a) {
                    moved.resize(index + 1, false);
                    moved[index] = true;
                }
            }
        }
        let globals = match check_revision(
            &program,
            baseline,
            &moved,
            &mut reused,
            &mut unchanged_inputs,
        ) {
            Ok(globals) => globals,
            Err(errors) => return Err((program, errors)),
        };
        Ok(Self {
            program,
            globals,
            unchanged_inputs,
            reused,
        })
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Same function, referenced types and directly referenced declarations
    /// as the previous snapshot, allowing a uniform source offset. Excludes
    /// heap facts and indirect targets, so this alone does not justify
    /// skipping structural validation or reusing source locations.
    pub fn unchanged_inputs(&self, index: usize) -> bool {
        self.reused(index) || self.unchanged_inputs.get(index) == Some(&true)
    }

    pub fn reused_count(&self) -> usize {
        self.reused.iter().filter(|&&hit| hit).count()
    }

    /// Local validation was reused relative to the previous snapshot passed
    /// to `check`. Sites may have moved, so this is not an emission cache key.
    pub fn reused(&self, index: usize) -> bool {
        self.reused.get(index) == Some(&true)
    }
}

fn check_revision(
    program: &Program,
    previous: Option<(&Program, &CheckedGlobals)>,
    moved: &[bool],
    reused: &mut Vec<bool>,
    unchanged_inputs: &mut Vec<bool>,
) -> Result<CheckedGlobals, Vec<ValidationError>> {
    reused.clear();
    let heap = program.heap_strings();
    let targets = program.address_taken();
    let current = CheckedGlobals {
        strings: heap,
        targets,
    };
    if let Some(previous) = previous {
        dependencies::compare(
            previous,
            (program, &current),
            moved,
            reused,
            unchanged_inputs,
        );
    }
    if let Err(errors) = program.validate_functions(&current.strings, &current.targets, reused) {
        reused.clear();
        return Err(errors);
    }
    Ok(current)
}
