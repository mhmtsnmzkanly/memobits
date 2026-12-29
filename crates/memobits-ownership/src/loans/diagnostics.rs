use super::place::{LoanKey, Place, Root, Step};
use super::provenance::{operand_provenance, transfer_provenance, State};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Label, Severity, Span};
use memobits_ir::{
    Access, Function, InstructionKind, Operand, Program, Source, Type, TypeDefKind, ValueId,
};
use std::collections::VecDeque;

pub(super) struct Conflict {
    pub(super) key: LoanKey,
    /// The overlapping location the loan covers.
    pub(super) loan_place: Place,
    /// The overlapping location being accessed.
    pub(super) access_place: Place,
    pub(super) loan_access: Access,
    pub(super) origin: Option<Span>,
}

/// A diagnostic whose secondary labels are attached once the position in the
/// function is known.
pub(super) struct Pending {
    pub(super) diagnostic: Diagnostic,
    pub(super) conflict: Option<Conflict>,
    /// Wins over a plain report with the same code and location.
    pub(super) preferred: bool,
}

pub(super) fn diagnostic(number: u16, span: Option<Span>, message: impl Into<String>) -> Pending {
    let mut diagnostic = Diagnostic::new(
        DiagnosticCode::new(Category::Borrow, number).expect("static BE code"),
        Severity::Error,
        message,
    );
    diagnostic.span = span;
    Pending {
        diagnostic,
        conflict: None,
        preferred: false,
    }
}

/// Give a concrete remedy only when aligned index projections can alias.
/// Whole-owner and field conflicts have different causes.
pub(super) fn index_help(a: &Place, b: &Place) -> Option<String> {
    a.path.iter().zip(&b.path).any(|(a, b)| {
        matches!((a, b), (Step::Dynamic, Step::Dynamic | Step::Const(_)) |
            (Step::Const(_), Step::Dynamic))
    }).then(|| "these indices may select the same element. Use distinct constant indices or end the first loan before taking the second".into())
}

pub(super) fn conflict_diagnostic(
    span: Option<Span>,
    action: &str,
    names: (&Function, &Program),
    conflict: Conflict,
) -> Pending {
    let name = place_name(names.0, names.1, &conflict.access_place);
    let mut pending = diagnostic(
        5,
        span,
        format!(
            "cannot {action} {name} while it is {}",
            loan_state(conflict.loan_access)
        ),
    );
    pending.diagnostic.help = index_help(&conflict.loan_place, &conflict.access_place);
    pending.conflict = Some(conflict);
    pending
}

/// What the user is doing at an address instruction: a field or element place
/// that is only written or read reads better as "write"/"read" than as a
/// "share"/"borrow" of the place.
pub(super) fn address_action(
    function: &Function,
    output: Option<ValueId>,
    access: Access,
) -> &'static str {
    let Some(output) = output else {
        return access_verb(access);
    };
    let (mut stores, mut loads) = (false, false);
    for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
        match &instruction.kind {
            InstructionKind::Store { reference, .. }
                if reference.source == Source::Value(output) =>
            {
                stores = true;
            }
            InstructionKind::Load { reference } if reference.source == Source::Value(output) => {
                loads = true;
            }
            _ => {}
        }
    }
    if stores {
        "write"
    } else if loads && access == Access::Borrow {
        "read"
    } else {
        access_verb(access)
    }
}

/// Whether the address value is one operand of a user `swap` of two places:
/// both operands are projected addresses (an overwrite or `replace` pairs one
/// address with a hidden local).
pub(super) fn feeds_swap(function: &Function, output: Option<ValueId>) -> bool {
    let Some(output) = output else {
        return false;
    };
    let instructions = || function.blocks.iter().flat_map(|block| &block.instructions);
    let is_address = |operand: &Operand| match operand.source {
        Source::Value(value) => instructions().any(|instruction| {
            instruction.output == Some(value)
                && matches!(
                    instruction.kind,
                    InstructionKind::ElementAddr { .. } | InstructionKind::FieldAddr { .. }
                )
        }),
        _ => false,
    };
    instructions().any(|instruction| match &instruction.kind {
        InstructionKind::SwapPlaces { left, right } => {
            (left.source == Source::Value(output) || right.source == Source::Value(output))
                && is_address(left)
                && is_address(right)
        }
        _ => false,
    })
}

pub(super) fn loan_state(access: Access) -> &'static str {
    if access == Access::Share {
        "shared"
    } else {
        "borrowed"
    }
}

pub(super) fn access_verb(access: Access) -> &'static str {
    if access == Access::Share {
        "share"
    } else {
        "borrow"
    }
}

/// Render a place as `` `root.field[0]` `` using source names, or "this value"
/// when the root is a compiler temporary or the path cannot be followed.
pub(super) fn place_name(function: &Function, program: &Program, place: &Place) -> String {
    let local = match place.root {
        Root::Local(index) | Root::Parameter(index) => function.locals.get(index as usize),
        Root::Value(_) | Root::External => None,
    };
    let Some(local) = local.filter(|local| {
        !local.name.is_empty() && local.name.chars().all(|c| c.is_alphanumeric() || c == '_')
    }) else {
        return "this value".to_owned();
    };
    let mut text = local.name.clone();
    let mut ty = &local.ty;
    for step in &place.path {
        while let Type::Reference { inner, .. } = ty {
            ty = inner;
        }
        match (step, ty) {
            (Step::Field(field), Type::Struct(id)) => {
                let Some(TypeDefKind::Struct { fields }) =
                    program.types.get(id.0 as usize).map(|def| &def.kind)
                else {
                    return "this value".to_owned();
                };
                let Some(field) = fields.get(*field as usize) else {
                    return "this value".to_owned();
                };
                text.push('.');
                text.push_str(&field.name);
                ty = &field.ty;
            }
            (Step::Variant(variant, field), Type::Enum(id)) => {
                let Some(TypeDefKind::Enum { variants }) =
                    program.types.get(id.0 as usize).map(|def| &def.kind)
                else {
                    return "this value".to_owned();
                };
                let Some(declared) = variants.get(*variant as usize) else {
                    return "this value".to_owned();
                };
                let Some(payload) = declared.payload.get(*field as usize) else {
                    return "this value".to_owned();
                };
                text.push_str(&format!("::{}.{field}", declared.name));
                ty = payload;
            }
            (Step::Const(index), Type::Array { element, .. } | Type::List(element)) => {
                text.push_str(&format!("[{index}]"));
                ty = element;
            }
            (Step::Dynamic, Type::Array { element, .. } | Type::List(element)) => {
                text.push_str("[_]");
                ty = element;
            }
            _ => return "this value".to_owned(),
        }
    }
    format!("`{text}`")
}

/// Per-function data needed to explain a conflict after the fact.
pub(super) struct Explain<'a> {
    pub(super) function: &'a Function,
    pub(super) program: &'a Program,
    pub(super) inputs: &'a [State],
    pub(super) consts: &'a [Option<u128>],
    pub(super) reachable: &'a [bool],
}

impl Explain<'_> {
    /// Add the "loan began here" and "loan is used later" labels.
    pub(super) fn attach(&self, pending: &mut [Pending], block: usize, position: usize) {
        for pending in pending {
            let Some(conflict) = pending.conflict.take() else {
                continue;
            };
            let loan = place_name(self.function, self.program, &conflict.loan_place);
            let kind = loan_state(conflict.loan_access);
            let verb = access_verb(conflict.loan_access);
            if let Some(origin) = conflict.origin {
                let message = match conflict.key {
                    LoanKey::Site(_) => format!("{loan} was {kind} here"),
                    LoanKey::Parameter(_) => {
                        format!("{loan} is a {verb} parameter, declared here")
                    }
                };
                pending.diagnostic.labels.push(Label {
                    span: origin,
                    message,
                });
            }
            if let Some(span) = self.later_use(block, position, conflict.key) {
                if Some(span) != pending.diagnostic.span {
                    pending.diagnostic.labels.push(Label {
                        span,
                        message: format!("the {verb} is used later here, which keeps it alive"),
                    });
                }
            }
        }
    }

    /// The first use, after instruction `position` of `block`, of a reference
    /// derived from `key`. Positions past the last instruction mean the
    /// terminator was being checked.
    fn later_use(&self, block: usize, position: usize, key: LoanKey) -> Option<Span> {
        let mut state = self.inputs[block].clone();
        let instructions = &self.function.blocks[block].instructions;
        for instruction in instructions.iter().take(position + 1) {
            transfer_provenance(
                self.program,
                self.function,
                instruction,
                &mut state,
                None,
                self.consts,
            );
        }
        let mut seen = vec![false; self.function.blocks.len()];
        let mut queue = VecDeque::new();
        let mut current = (block, position + 1, state);
        loop {
            let (index, start, mut state) = current;
            let target = &self.function.blocks[index];
            for instruction in target.instructions.iter().skip(start) {
                let mut found = None;
                instruction.kind.for_each_operand(|operand| {
                    if found.is_none() && self.holds(&state, operand, key) {
                        found = operand.span.or(instruction.span);
                    }
                });
                if let Some(span) = found {
                    return Some(span);
                }
                transfer_provenance(
                    self.program,
                    self.function,
                    instruction,
                    &mut state,
                    None,
                    self.consts,
                );
            }
            let mut found = None;
            target.terminator.kind.for_each_operand(|operand| {
                if found.is_none() && self.holds(&state, operand, key) {
                    found = operand.span.or(target.terminator.span);
                }
            });
            if let Some(span) = found {
                return Some(span);
            }
            for edge in target.terminator.kind.edges() {
                let next = edge.target.0 as usize;
                if !seen[next] && self.reachable.get(next).copied().unwrap_or(false) {
                    seen[next] = true;
                    queue.push_back(next);
                }
            }
            let next = queue.pop_front()?;
            current = (next, 0, self.inputs[next].clone());
        }
    }

    fn holds(&self, state: &State, operand: &Operand, key: LoanKey) -> bool {
        operand_provenance(self.function, state, operand)
            .loans
            .contains(&key)
    }
}
