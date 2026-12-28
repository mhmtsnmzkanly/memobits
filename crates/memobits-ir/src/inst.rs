use crate::ids::{BlockId, FunctionId, LoanId, LocalId, TypeId, ValueId};
use crate::ops::{
    ArrayInit, BinaryOp, Constant, InterpolationPart, Operand, StringSearchMode, UnaryOp,
};
use crate::types::{Access, Primitive};
use memobits_diagnostics::Span;

/// Selected runtime effects of an instruction. Operand modes, changes to
/// local state, loans, cleanup and control flow require separate checks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct InstructionEffects {
    pub may_trap: bool,
    pub allocates: bool,
    pub reads_memory: bool,
    pub writes_memory: bool,
    pub has_host_effect: bool,
}

impl InstructionEffects {
    pub const PURE: Self = Self {
        may_trap: false,
        allocates: false,
        reads_memory: false,
        writes_memory: false,
        has_host_effect: false,
    };

    pub const CONSERVATIVE: Self = Self {
        may_trap: true,
        allocates: true,
        reads_memory: true,
        writes_memory: true,
        has_host_effect: true,
    };

    /// No flags in this summary. A local assignment can satisfy this
    /// predicate and still be required by a later read.
    pub const fn is_pure(&self) -> bool {
        !self.may_trap
            && !self.allocates
            && !self.reads_memory
            && !self.writes_memory
            && !self.has_host_effect
    }
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum InstructionKind {
    Constant(Constant),
    /// Initialize an immutable lexical String owner by concatenating two borrows.
    InitConcatString {
        target: LocalId,
        strings: [Operand; 2],
    },
    /// Append a borrowed String to a String reached through an exclusive loan.
    /// A Bool output reports success without trapping on allocation refusal.
    /// With no output, allocation failure traps at the instruction span.
    AppendString {
        owner: Operand,
        suffix: Operand,
    },
    /// Compare two Strings byte for byte, producing a `bool`. Both operands
    /// are read-only String borrows; nothing is moved or allocated.
    StringEquals {
        strings: [Operand; 2],
    },
    /// Initialize an immutable lexical String owner from text and formatted
    /// values: the total length is computed first, the block is allocated
    /// once and every part is written in order. Value operands are read-only
    /// String borrows or integer, `Bool` and `Char` values.
    InitInterpolatedString {
        target: LocalId,
        parts: Vec<InterpolationPart>,
    },
    /// End lexical storage for a struct with String fields, even after a move.
    EndStructLocal {
        local: LocalId,
    },
    /// End lexical storage for a String local, even after a move.
    EndStringLocal {
        local: LocalId,
    },
    /// Release an available owner while keeping its binding in lexical scope.
    DropLocal {
        value: Operand,
    },
    /// Trap with an assertion failure unless the `bool` condition holds.
    Assert {
        condition: Operand,
    },
    /// Read the byte length of an owned String or a reference to one.
    /// Validate a logical byte prefix and optionally copy it into an owned String.
    ValidateUtf8 {
        source: Operand,
        length: Operand,
        construct_string: bool,
    },
    EmptyList,
    EndListLocal {
        local: LocalId,
    },
    ListClear {
        target: LocalId,
    },
    ListReserve {
        target: LocalId,
        additional: Operand,
    },
    /// Try to reserve additional List capacity, returning false without changing the owner on refusal.
    ListTryReserve {
        target: LocalId,
        additional: Operand,
    },
    ListShrink {
        target: LocalId,
    },
    ListPop {
        target: LocalId,
    },
    ListPush {
        target: LocalId,
        value: Operand,
    },
    ListRemove {
        target: LocalId,
        index: Operand,
    },
    ListInsert {
        target: LocalId,
        index: Operand,
        value: Operand,
    },
    ListGet {
        source: Operand,
        index: Operand,
    },
    /// Read an initialized element by value, trapping if the index is out of bounds.
    ListRead {
        source: Operand,
        index: Operand,
    },
    ListLen {
        source: Operand,
    },
    ListCapacity {
        source: Operand,
    },
    /// Read a primitive collection through a shared loan, returning membership or the first index.
    CollectionSearch {
        source: Operand,
        value: Operand,
        return_index: bool,
    },
    StringLen {
        source: Operand,
    },
    /// Search a borrowed String for another borrowed String by UTF-8 bytes.
    StringSearch {
        source: Operand,
        needle: Operand,
        start: Option<Operand>,
        mode: StringSearchMode,
    },
    /// Test whether a byte offset is an endpoint or starts a UTF-8 scalar.
    StringIsCharBoundary {
        source: Operand,
        offset: Operand,
    },
    /// Read a byte at an unsigned offset, producing an owned Option<u8>.
    StringByteAt {
        source: Operand,
        offset: Operand,
    },
    /// Read a Unicode scalar at a byte offset, producing an owned Option<u32>.
    StringScalarAt {
        source: Operand,
        offset: Operand,
    },
    /// `char::from_u32`: an owned `char?` that is `None` for a surrogate
    /// (0xD800..=0xDFFF) or a value above 0x10FFFF. `value` is a `u32`.
    CharFromU32 {
        value: Operand,
    },
    /// Read a scalar and its next byte offset, returning an optional tuple.
    StringNextScalar {
        source: Operand,
        offset: Operand,
    },
    /// Copy a checked UTF-8 subrange into an optional owned String.
    StringSlice {
        source: Operand,
        start: Operand,
        end: Operand,
    },
    /// Borrow a checked UTF-8 subrange through a frame-resident descriptor.
    StringView {
        loan: LoanId,
        access: Access,
        source: Operand,
        start: Operand,
        end: Operand,
        /// Optional exclusive destination for the UTF-8 validation status.
        error: Option<Operand>,
    },
    /// Decode the scalar that starts at a byte offset known to be a boundary
    /// below the byte length (checked by the loop that emits it). `width: false`
    /// produces the `Char`; `width: true` produces its UTF-8 byte width as u32.
    StringScalarRead {
        source: Operand,
        offset: Operand,
        width: bool,
    },
    /// Capture an operand at this point in evaluation order.
    Capture(Operand),
    /// Create a statically checked reference to an owner or existing reference.
    Borrow {
        loan: LoanId,
        owner: Operand,
        access: Access,
    },
    /// Create an array value. The output type is the array type.
    ArrayNew {
        init: ArrayInit,
    },
    /// Array twin of `Borrow`: a reference to one element of an array owner or
    /// array reference. The bounds check against the array length is part of
    /// this instruction unless a verified fixed-array proof discharges it.
    ElementAddr {
        /// Rechecked on every IR validation, including raw backend input.
        bounds_proven: bool,
        loan: LoanId,
        base: Operand,
        index: Operand,
        access: Access,
    },
    /// Create a struct value. One consumed operand per field, in declaration
    /// order; the output type is `Type::Struct(ty)`. Source evaluation order is
    /// decided by the operands' earlier instructions, not by this order.
    StructNew {
        ty: TypeId,
        fields: Vec<Operand>,
    },
    /// Create an enum value of variant `variant` (an index into the enum's
    /// variants). One consumed operand per payload type of that variant, in
    /// declaration order, so a unit variant has none; the output type is
    /// `Type::Enum(ty)`. As for `StructNew`, source evaluation order is decided
    /// by the operands' earlier instructions.
    EnumNew {
        ty: TypeId,
        variant: u32,
        payload: Vec<Operand>,
    },
    /// Struct twin of `ElementAddr` without a bounds check: a reference to one
    /// field of a struct owner. The output is `Reference { access, field type }`.
    FieldAddr {
        loan: LoanId,
        base: Operand,
        field: u32,
        access: Access,
    },
    /// Exchange the values of two disjoint places of the same type. Both
    /// operands are `Share` references to the same aggregate type; the bytes
    /// (descriptors) are exchanged without copying heap data or releasing
    /// anything. `replace` and owning overwrite are built on it.
    SwapPlaces {
        left: Operand,
        right: Operand,
    },
    /// Replace a String field of a mutable struct local with a consumed String local.
    ReplaceStringField {
        target: LocalId,
        field: u32,
        value: Operand,
    },
    /// Enum twin of `FieldAddr`: a reference to payload field `field` of variant
    /// `variant` of an enum owner or of a reference to one. The output is
    /// `Reference { access, payload type }`. It is only meaningful on a path
    /// where the enum's tag is `variant` (the `Switch` edge for it); the
    /// validator checks indices and types, not dominance. The loan path step
    /// for it is the variant and field, and different variants of one enum
    /// place overlap because they share the payload storage.
    VariantAddr {
        loan: LoanId,
        base: Operand,
        variant: u32,
        field: u32,
        access: Access,
    },
    /// Whole-value destructuring: read one field out of a struct owner into a
    /// fresh owned value of the field's type (a primitive is copied, a nested
    /// struct or array is moved by a bitwise copy). `base` is a struct owner
    /// used with `Read`, or with `Consume` on the last extraction. An extraction
    /// of an aggregate field with a `Read` base is only valid when a later
    /// instruction of the same block consumes that base, so the whole value is
    /// always consumed exactly once and no partial move is ever observable.
    Extract {
        base: Operand,
        field: u32,
    },
    /// Read the tag of an enum as a `u32` (the variant's index). `base` is an
    /// enum owner used with `Read`, or a `Borrow`/`Share` reference to one. A
    /// pure read.
    EnumTag {
        base: Operand,
    },
    /// Enum twin of `Extract`: read payload field `field` of variant `variant`
    /// out of an enum owner into a fresh owned value of the payload type (a
    /// primitive is copied, an aggregate is moved by a bitwise copy). `base` is
    /// used with `Read`, or with `Consume` on the last extraction; an aggregate
    /// extraction with a `Read` base must be followed, in the same block, by a
    /// consuming use of the base. It is only meaningful on a path where the
    /// enum's tag is `variant` (the `Switch` edge for it); the validator checks
    /// indices and types, not dominance.
    VariantExtract {
        base: Operand,
        variant: u32,
        field: u32,
    },
    /// Read the referent. The output is read-only provenance and cannot escape
    /// as an owned value without a future explicit copy operation.
    Load {
        reference: Operand,
    },
    /// Explicit copy of a primitive value or of a payload-free enum. `source` is only read (use mode
    /// `Read`); it may be an owner, a parameter or a loaded referent. The output
    /// is an ordinary owned value, so it is not read-only provenance.
    Copy {
        source: Operand,
    },
    /// Write through an exclusive share reference.
    Store {
        reference: Operand,
        value: Operand,
    },
    Unary {
        op: UnaryOp,
        operand: Operand,
    },
    /// Explicit numeric conversion. `source` is retained so validation and
    /// backends can implement the source language's width and signedness rules.
    Cast {
        value: Operand,
        source: Primitive,
        target: Primitive,
    },
    Binary {
        op: BinaryOp,
        left: Operand,
        right: Operand,
    },
    /// `initialize` distinguishes a binding's first value from reassignment.
    Assign {
        target: LocalId,
        value: Operand,
        initialize: bool,
    },
    Call {
        callee: Operand,
        arguments: Vec<Operand>,
    },
    /// Create the function value of a capturing closure. `function` is the
    /// lifted closure: its parameters are the declared parameters of the
    /// value's signature followed by one `Borrow`/`Share` parameter per
    /// capture. `captures` are the references to the captured places, one per
    /// capture parameter, used with the matching `Borrow`/`Share` mode. The
    /// output is a `Function` value of the declared signature that holds the
    /// capture loans until its last use; it is second-class (never stored,
    /// returned or moved), so the backend keeps the environment (the capture
    /// addresses) in the creator's frame.
    ClosureNew {
        function: FunctionId,
        captures: Vec<Operand>,
    },
    /// Create the function value of an owned closure. `env` is the local that
    /// owns the heap environment: a `Box` of the enum `enum_ty` that holds
    /// variant `variant`, whose payload fields are the captured values in the
    /// order of the lifted function's trailing capture parameters. The output
    /// is a `Function` value of the declared signature whose environment word
    /// points at the enum value in the box; the caller keeps `env` (it reads
    /// the pointer) and moves it into the owner of the value.
    ClosureOwned {
        function: FunctionId,
        env: Operand,
        enum_ty: TypeId,
        variant: u32,
    },
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Instruction {
    pub span: Option<Span>,
    /// Required for value-producing operations; absent for assignment.
    pub output: Option<ValueId>,
    pub kind: InstructionKind,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Edge {
    pub target: BlockId,
    pub arguments: Vec<Operand>,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TerminatorKind {
    Goto(Edge),
    Branch {
        condition: Operand,
        then_edge: Edge,
        else_edge: Edge,
    },
    /// Multi-way branch on an enum tag. `tag` is a `u32` produced by `EnumTag`
    /// of an enum of type `ty`; `targets` maps distinct variant indices to
    /// edges; `default` takes every variant not listed. Every variant must be
    /// listed or a default must exist, so a `Switch` never fails at run time.
    Switch {
        tag: Operand,
        ty: TypeId,
        targets: Vec<(u32, Edge)>,
        default: Option<Edge>,
    },
    Return(Option<Operand>),
    Unreachable,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Terminator {
    pub span: Option<Span>,
    pub kind: TerminatorKind,
}

macro_rules! impl_terminator_visitors {
    ($visit:ident, $edges:ident, $iter:ident $(, $m:ident)?) => {
        impl TerminatorKind {
            /// Outgoing control-flow edges of this terminator.
            pub fn $edges(& $($m)? self) -> Vec<& $($m)? Edge> {
                match self {
                    Self::Goto(edge) => vec![edge],
                    Self::Branch {
                        then_edge,
                        else_edge,
                        ..
                    } => vec![then_edge, else_edge],
                    Self::Switch {
                        targets, default, ..
                    } => targets
                        .$iter()
                        .map(|(_, edge)| edge)
                        .chain(default.$iter())
                        .collect(),
                    Self::Return(_) | Self::Unreachable => Vec::new(),
                }
            }

            /// Visit every operand read or consumed by this terminator, including outgoing edge arguments.
            pub fn $visit(& $($m)? self, mut f: impl FnMut(& $($m)? Operand)) {
                match self {
                    Self::Goto(edge) => {
                        for argument in & $($m)? edge.arguments {
                            f(argument);
                        }
                    }
                    Self::Branch {
                        condition,
                        then_edge,
                        else_edge,
                    } => {
                        f(condition);
                        for argument in then_edge.arguments.$iter().chain(& $($m)? else_edge.arguments) {
                            f(argument);
                        }
                    }
                    Self::Switch {
                        tag,
                        targets,
                        default,
                        ..
                    } => {
                        f(tag);
                        for edge in targets.$iter().map(|(_, edge)| edge).chain(default.$iter()) {
                            for argument in & $($m)? edge.arguments {
                                f(argument);
                            }
                        }
                    }
                    Self::Return(Some(value)) => f(value),
                    Self::Return(None) | Self::Unreachable => {}
                }
            }
        }
    };
}
impl_terminator_visitors!(for_each_operand, edges, iter);
impl_terminator_visitors!(for_each_operand_mut, edges_mut, iter_mut, mut);

impl InstructionKind {
    /// Classify runtime effects without following operands or callees.
    pub fn effects(&self) -> InstructionEffects {
        match self {
            Self::Constant(_)
            | Self::EmptyList
            | Self::Capture(_)
            | Self::Borrow { .. }
            | Self::ArrayNew { .. }
            | Self::StructNew { .. }
            | Self::EnumNew { .. }
            | Self::FieldAddr { .. }
            | Self::VariantAddr { .. }
            | Self::Extract { .. }
            | Self::EnumTag { .. }
            | Self::VariantExtract { .. }
            | Self::Copy { .. }
            | Self::ClosureNew { .. }
            | Self::ClosureOwned { .. } => InstructionEffects::PURE,

            Self::StringView { error: None, .. } => InstructionEffects::PURE,
            Self::StringView { error: Some(_), .. } => InstructionEffects {
                reads_memory: true,
                writes_memory: true,
                ..InstructionEffects::PURE
            },

            Self::Assign { .. } => InstructionEffects::PURE,

            Self::CharFromU32 { .. }
            | Self::Assert { .. }
            | Self::ElementAddr { .. }
            | Self::Unary { .. }
            | Self::Cast { .. }
            | Self::Binary { .. } => InstructionEffects {
                may_trap: true,
                ..InstructionEffects::PURE
            },

            Self::Load { .. }
            | Self::ListLen { .. }
            | Self::ListCapacity { .. }
            | Self::ListGet { .. }
            | Self::ListRead { .. }
            | Self::CollectionSearch { .. }
            | Self::StringLen { .. }
            | Self::StringSearch { .. }
            | Self::StringIsCharBoundary { .. }
            | Self::StringByteAt { .. }
            | Self::StringScalarAt { .. }
            | Self::StringNextScalar { .. }
            | Self::StringScalarRead { .. }
            | Self::StringEquals { .. } => InstructionEffects {
                reads_memory: true,
                may_trap: matches!(
                    self,
                    Self::ListGet { .. }
                        | Self::ListRead { .. }
                        | Self::StringByteAt { .. }
                        | Self::StringScalarAt { .. }
                        | Self::StringScalarRead { .. }
                ),
                ..InstructionEffects::PURE
            },

            Self::AppendString { .. } | Self::StringSlice { .. } | Self::ValidateUtf8 { .. } => {
                InstructionEffects {
                    may_trap: true,
                    allocates: true,
                    reads_memory: true,
                    ..InstructionEffects::PURE
                }
            }

            Self::ListPush { .. }
            | Self::ListInsert { .. }
            | Self::ListReserve { .. }
            | Self::ListShrink { .. }
            | Self::InitConcatString { .. }
            | Self::InitInterpolatedString { .. } => InstructionEffects {
                may_trap: true,
                allocates: true,
                reads_memory: true,
                writes_memory: true,
                ..InstructionEffects::PURE
            },

            Self::ListTryReserve { .. } => InstructionEffects {
                allocates: true,
                reads_memory: true,
                writes_memory: true,
                ..InstructionEffects::PURE
            },

            Self::Store { .. }
            | Self::SwapPlaces { .. }
            | Self::ReplaceStringField { .. }
            | Self::ListClear { .. }
            | Self::ListPop { .. }
            | Self::ListRemove { .. }
            | Self::EndStructLocal { .. }
            | Self::EndStringLocal { .. }
            | Self::EndListLocal { .. }
            | Self::DropLocal { .. } => InstructionEffects {
                writes_memory: true,
                may_trap: matches!(self, Self::ListRemove { .. }),
                ..InstructionEffects::PURE
            },

            Self::Call { .. } => InstructionEffects::CONSERVATIVE,
        }
    }
}

impl InstructionKind {
    /// Loan ID introduced by this instruction, if any.
    pub fn loan(&self) -> Option<LoanId> {
        match self {
            Self::Borrow { loan, .. }
            | Self::ElementAddr { loan, .. }
            | Self::FieldAddr { loan, .. }
            | Self::StringView { loan, .. }
            | Self::VariantAddr { loan, .. } => Some(*loan),
            _ => None,
        }
    }

    /// Whether this instruction is a lexical scope-exit cleanup marker.
    pub fn is_cleanup(&self) -> bool {
        matches!(
            self,
            Self::EndStringLocal { .. } | Self::EndListLocal { .. } | Self::EndStructLocal { .. }
        )
    }
}

macro_rules! impl_instruction_visitors {
    ($visit:ident $(, $m:ident)?) => {
        impl InstructionKind {
            /// Visit every operand read, consumed, borrowed, or shared by this instruction.
            pub fn $visit(& $($m)? self, mut f: impl FnMut(& $($m)? Operand)) {
                match self {
                    Self::Constant(_)
                    | Self::EndStructLocal { .. }
                    | Self::EndStringLocal { .. }
                    | Self::EmptyList
                    | Self::EndListLocal { .. }
                    | Self::ListClear { .. }
                    | Self::ListShrink { .. }
                    | Self::ListPop { .. } => {}
                    Self::InitConcatString { strings, .. } | Self::StringEquals { strings } => {
                        for operand in strings {
                            f(operand);
                        }
                    }
                    Self::AppendString { owner, suffix } => {
                        f(owner);
                        f(suffix);
                    }
                    Self::InitInterpolatedString { parts, .. } => {
                        for part in parts {
                            match part {
                                InterpolationPart::Text(_) => {}
                                InterpolationPart::Value(operand)
                                | InterpolationPart::FormattedValue(operand, _) => f(operand),
                            }
                        }
                    }
                    Self::DropLocal { value }
                    | Self::CharFromU32 { value }
                    | Self::ReplaceStringField { value, .. }
                    | Self::Cast { value, .. }
                    | Self::Assign { value, .. } => f(value),
                    Self::Assert { condition } => f(condition),
                    Self::ValidateUtf8 {
                        source,
                        length: other,
                        ..
                    }
                    | Self::ListGet {
                        source,
                        index: other,
                    }
                    | Self::ListRead {
                        source,
                        index: other,
                    }
                    | Self::CollectionSearch {
                        source,
                        value: other,
                        ..
                    }
                    | Self::StringIsCharBoundary {
                        source,
                        offset: other,
                    }
                    | Self::StringByteAt {
                        source,
                        offset: other,
                    }
                    | Self::StringScalarAt {
                        source,
                        offset: other,
                    }
                    | Self::StringNextScalar {
                        source,
                        offset: other,
                    }
                    | Self::StringScalarRead {
                        source,
                        offset: other,
                        ..
                    } => {
                        f(source);
                        f(other);
                    }
                    Self::ListPush { value, .. } => f(value),
                    Self::ListReserve { additional, .. } => f(additional),
                    Self::ListTryReserve { additional, .. } => f(additional),
                    Self::ListRemove { index, .. } => f(index),
                    Self::ListInsert { index, value, .. } => {
                        f(index);
                        f(value);
                    }
                    Self::ListLen { source }
                    | Self::ListCapacity { source }
                    | Self::StringLen { source }
                    | Self::Copy { source } => f(source),
                    Self::StringSearch {
                        source,
                        needle,
                        start,
                        ..
                    } => {
                        f(source);
                        f(needle);
                        if let Some(start) = start {
                            f(start);
                        }
                    }
                    Self::StringSlice { source, start, end } => {
                        f(source);
                        f(start);
                        f(end);
                    }
                    Self::StringView { source, start, end, error, .. } => {
                        f(source);
                        f(start);
                        f(end);
                        if let Some(error) = error { f(error); }
                    }
                    Self::Capture(operand) | Self::Unary { operand, .. } => f(operand),
                    Self::Borrow { owner, .. } => f(owner),
                    Self::ArrayNew { init } => match init {
                        ArrayInit::Elements(elements) => {
                            for element in elements {
                                f(element);
                            }
                        }
                        ArrayInit::Zeroed => {}
                    },
                    Self::ElementAddr { base, index, .. } => {
                        f(base);
                        f(index);
                    }
                    Self::StructNew { fields: items, .. } | Self::EnumNew { payload: items, .. } => {
                        for item in items {
                            f(item);
                        }
                    }
                    Self::FieldAddr { base, .. }
                    | Self::VariantAddr { base, .. }
                    | Self::Extract { base, .. }
                    | Self::EnumTag { base }
                    | Self::VariantExtract { base, .. } => f(base),
                    Self::SwapPlaces { left, right } | Self::Binary { left, right, .. } => {
                        f(left);
                        f(right);
                    }
                    Self::Load { reference } => f(reference),
                    Self::Store { reference, value } => {
                        f(reference);
                        f(value);
                    }
                    Self::Call { callee, arguments } => {
                        f(callee);
                        for argument in arguments {
                            f(argument);
                        }
                    }
                    Self::ClosureNew { captures, .. } => {
                        for capture in captures {
                            f(capture);
                        }
                    }
                    Self::ClosureOwned { env, .. } => f(env),
                }
            }
        }
    };
}
impl_instruction_visitors!(for_each_operand);
impl_instruction_visitors!(for_each_operand_mut, mut);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ops::{Source, UseMode};

    fn op(local: u32) -> Operand {
        Operand {
            source: Source::Local(LocalId(local)),
            mode: UseMode::Read,
            span: None,
        }
    }

    #[test]
    fn loan_reports_only_address_and_borrow_instructions() {
        assert_eq!(
            InstructionKind::Borrow {
                loan: LoanId(7),
                owner: op(0),
                access: Access::Borrow,
            }
            .loan(),
            Some(LoanId(7))
        );
        assert_eq!(
            InstructionKind::StringView {
                loan: LoanId(3),
                access: Access::Borrow,
                source: op(0),
                start: op(1),
                end: op(2),
                error: None,
            }
            .loan(),
            Some(LoanId(3))
        );
        assert_eq!(InstructionKind::EmptyList.loan(), None);
    }

    #[test]
    fn is_cleanup_identifies_scope_exit_markers() {
        assert!(InstructionKind::EndStringLocal { local: LocalId(0) }.is_cleanup());
        assert!(InstructionKind::EndListLocal { local: LocalId(0) }.is_cleanup());
        assert!(InstructionKind::EndStructLocal { local: LocalId(0) }.is_cleanup());
        assert!(!InstructionKind::DropLocal { value: op(0) }.is_cleanup());
    }

    #[test]
    fn for_each_operand_visits_nested_operands_in_order() {
        let mut seen = Vec::new();
        let kind = InstructionKind::Call {
            callee: op(0),
            arguments: vec![op(1), op(2)],
        };
        kind.for_each_operand(|operand| seen.push(operand.source));
        assert_eq!(
            seen,
            vec![
                Source::Local(LocalId(0)),
                Source::Local(LocalId(1)),
                Source::Local(LocalId(2)),
            ]
        );
    }

    #[test]
    fn terminator_edges_and_operands_cover_switch_and_default() {
        let switch = TerminatorKind::Switch {
            tag: op(0),
            ty: TypeId(0),
            targets: vec![(
                0,
                Edge {
                    target: BlockId(1),
                    arguments: vec![op(1)],
                },
            )],
            default: Some(Edge {
                target: BlockId(2),
                arguments: vec![op(2)],
            }),
        };
        assert_eq!(
            switch
                .edges()
                .into_iter()
                .map(|edge| edge.target)
                .collect::<Vec<_>>(),
            vec![BlockId(1), BlockId(2)]
        );
        let mut seen = Vec::new();
        switch.for_each_operand(|operand| seen.push(operand.source));
        assert_eq!(
            seen,
            vec![
                Source::Local(LocalId(0)),
                Source::Local(LocalId(1)),
                Source::Local(LocalId(2)),
            ]
        );
    }

    #[test]
    fn instruction_effects_classify_pure_alloc_and_conservative_calls() {
        assert!(InstructionKind::Constant(Constant::Bool(true))
            .effects()
            .is_pure());
        assert_eq!(
            InstructionKind::Call {
                callee: Operand {
                    source: Source::Function(crate::FunctionId(0)),
                    mode: UseMode::Read,
                    span: None,
                },
                arguments: Vec::new(),
            }
            .effects(),
            InstructionEffects::CONSERVATIVE
        );
        let push = InstructionKind::ListPush {
            target: LocalId(0),
            value: Operand {
                source: Source::Local(LocalId(1)),
                mode: UseMode::Consume,
                span: None,
            },
        }
        .effects();
        assert!(push.allocates && push.writes_memory && push.may_trap);
    }
}
