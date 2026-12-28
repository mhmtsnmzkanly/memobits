//! Source identity and byte offset relocation for single-file syntax.
//! Keep the field and variant lists exhaustive. Adding even an optional span
//! must require a decision here, including in diagnostics and side tables.
use crate::ast::*;
use crate::NumberLiteral;
use memobits_diagnostics::{Diagnostic, DiagnosticCode, Label, Severity, SourceId, Span};

impl ParseResult {
    /// Bind an unchanged file's raw parse to its current source ID, preserving
    /// UTF-8 byte offsets. The caller must establish exact content identity
    /// before reuse. Discard the entire tree if a span has a different origin.
    pub fn rebase_source(mut self, origin: SourceId, current: SourceId) -> Option<Self> {
        self.rebase(Change {
            origin,
            current,
            anchors: (0, 0),
        })?;
        Some(self)
    }
}

impl Item {
    /// Compare the complete item after translating every nested span by the
    /// same byte delta. Mixed-source expansions cannot certify a move.
    pub fn matches_shifted(&self, other: &Self) -> bool {
        let mut moved = self.clone();
        let change = Change {
            origin: self.span.source,
            current: self.span.source,
            anchors: (self.span.start, other.span.start),
        };
        moved.rebase(change).is_some() && &moved == other
    }
}

#[derive(Clone, Copy)]
struct Change {
    origin: SourceId,
    current: SourceId,
    anchors: (usize, usize),
}

trait Rebase {
    fn rebase(&mut self, change: Change) -> Option<()>;
}

impl Rebase for Span {
    fn rebase(&mut self, change: Change) -> Option<()> {
        if self.source != change.origin {
            return None;
        }
        let (old, new) = change.anchors;
        self.start = self.start.checked_sub(old)?.checked_add(new)?;
        self.end = self.end.checked_sub(old)?.checked_add(new)?;
        self.source = change.current;
        Some(())
    }
}

impl<T: Rebase> Rebase for Vec<T> {
    fn rebase(&mut self, change: Change) -> Option<()> {
        self.iter_mut().try_for_each(|v| v.rebase(change))
    }
}

impl<T: Rebase> Rebase for Option<T> {
    fn rebase(&mut self, change: Change) -> Option<()> {
        if let Some(value) = self {
            value.rebase(change)?;
        }
        Some(())
    }
}

impl<T: Rebase> Rebase for Box<T> {
    fn rebase(&mut self, change: Change) -> Option<()> {
        self.as_mut().rebase(change)
    }
}

impl<A: Rebase, B: Rebase> Rebase for (A, B) {
    fn rebase(&mut self, change: Change) -> Option<()> {
        self.0.rebase(change)?;
        self.1.rebase(change)
    }
}

impl<T: Rebase> Rebase for Node<T> {
    fn rebase(&mut self, change: Change) -> Option<()> {
        let Self { span, kind } = self;
        span.rebase(change)?;
        kind.rebase(change)
    }
}

macro_rules! leaves {
    ($($ty:ty),* $(,)?) => {$(
        impl Rebase for $ty {
            fn rebase(&mut self, _: Change) -> Option<()> { Some(()) }
        }
    )*};
}

leaves!(
    bool,
    usize,
    u8,
    u16,
    String,
    &'static str,
    char,
    std::sync::Arc<[u8]>,
    DiagnosticCode,
    Severity,
    Access,
    InterpolationAlignment,
    InterpolationRadix,
);

macro_rules! records {
    ($($ty:ident { $($field:ident),+ })*) => {$(
        impl Rebase for $ty {
            fn rebase(&mut self, change: Change) -> Option<()> {
                let Self { $($field),+ } = self;
                $($field.rebase(change)?;)+
                Some(())
            }
        }
    )*};
}

records! {
    ParseResult { module, loop_labels, diagnostics, warnings }
    Diagnostic { code, severity, message, span, labels, help }
    Label { span, message }
    Module { items }
    UseMember { name, alias }
    GenericParameter { span, name, kind }
    WhereBound { span, parameter, interface }
    InterfaceMethod {
        span, public, name, receiver, associated, constant, generic_parameters, bounds,
        parameters, result, default_result, body
    }
    AssociatedTypeBinding { span, name, ty }
    Type { span, path, arguments }
    IntegerLiteral { span, raw }
    NumberLiteral { canonical, suffix, written }
    Field { span, public, name, ty, default, default_helper }
    Variant { span, name, payload }
    Parameter { span, mutable, name, access, ty, default }
    Block { span, statements, tail }
    AnonymousFunction { parameters, result, default_result, body, expression }
    AnonymousParameter { span, mutable, name, access, ty }
    InterpolationFormat { width, fill, alignment, radix, prefix, precision }
    MatchArm { must_diverge, mutable, span, pattern, guard, body }
    Pattern { span, kind }
    FieldPattern { span, field, binding }
    StructPatternField { span, field, pattern }
    TupleBinding { span, binding, nested }
    FieldInit { span, name, value }
    TupleElement { span, label, value }
}

macro_rules! variants {
    ($ty:ident { $($case:ident $(($($arg:ident),+))? $({$($field:ident),+})?),* $(,)? }) => {
        impl Rebase for $ty {
            fn rebase(&mut self, change: Change) -> Option<()> {
                match self {
                    $(Self::$case $(($($arg),+))? $({$($field),+})? => {
                        $($($arg.rebase(change)?;)+)?
                        $($($field.rebase(change)?;)+)?
                    })*
                }
                Some(())
            }
        }
    };
}

variants!(ItemKind {
    Function {
        public, constant, external, test, name, generic_parameters, bounds, parameters,
        result, return_source, default_result, body
    },
    Use { public, path, alias, group },
    Type { public, name, generic_parameters, bounds, definition, base },
    Interface { public, name, generic_parameters, associated_types, methods },
    Extension { public, target, interface, associated_types, methods },
    InherentExtension { public, target, generic_parameters, methods },
    Const { public, name, ty, value },
});

variants!(GenericParameterKind { Type, Const(ty) });
variants!(TypeArgument {
    Type(ty),
    TupleField { label, ty },
    Const(name),
    Reference { span, access, referent },
    Integer(literal),
});
variants!(TypeDefinition { Alias(ty), Bodyless, Struct(fields), Enum(variants) });

variants!(StatementKind {
    Destructure { mutable, path, fields, value },
    TupleDestructure { mutable, elements, value },
    Binding { mutable, name, annotation, value },
    Assign { target, operator, value },
    MultipleAssign(block),
    Expression(expr),
    Return(expr),
    Loop(block),
    LoopIf { condition, body },
    ForEach { index, binding, items, step, reversed, body },
    RangeLoop { binding, start, end, inclusive, step, reversed, body },
    Break(depth),
    Continue(depth),
});

variants!(ExprKind {
    Array(items),
    Tuple(fields),
    RepeatArray { value, count },
    Index { base, index },
    Number(literal),
    TypedNumber { raw, ty },
    ConstArray(value),
    StringLiteral(text),
    EmbeddedBytes(bytes),
    CharLiteral(value),
    Bool(value),
    Interpolation(parts),
    Path(path),
    Unary { operator, operand },
    Cast { value, target },
    Propagate(value),
    Binary { operator, left, right },
    Call { callee, type_arguments, arguments, argument_names, argument_order, interface },
    Field { base, name },
    OptionalField { base, name },
    Struct { path, type_arguments, fields },
    Block(value),
    If { condition, then_branch, else_branch },
    Match { scrutinee, arms },
    Function(function),
});

variants!(InterpolationPart {
    Text(text),
    Value(expr),
    FormattedValue(expr, format),
});
variants!(PatternKind {
    Wildcard,
    Binding(name),
    At { binding, pattern },
    Variant { path, slots },
    Struct { ty, fields, rest },
    Tuple(elements),
    Literal(expr),
    Constant { path, value },
    Range { start, end, inclusive },
    Or(patterns),
});

#[test]
fn secondary_locations_move_and_a_foreign_origin_discards_the_whole_tree() {
    let mut parsed = crate::parse(SourceId(1), "fn bad(");
    let diagnostic = parsed.diagnostics[0].clone();
    let span = diagnostic.span.unwrap();
    parsed
        .warnings
        .push(diagnostic.with_label(span, "secondary"));
    let mut moved = parsed.rebase_source(SourceId(1), SourceId(2)).unwrap();
    let updated = Span {
        source: SourceId(2),
        ..span
    };
    assert_eq!(moved.diagnostics[0].span, Some(updated));
    assert_eq!(moved.warnings[0].span, Some(updated));
    assert_eq!(moved.warnings[0].labels[0].span, updated);
    moved.warnings[0].labels[0].span = span;
    assert!(moved.rebase_source(SourceId(2), SourceId(3)).is_none());
}
