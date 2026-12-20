//! Desugar only loops that read their ordinal. Names cannot occur in source.
use crate::{Block, Expr, ExprKind, Node, Statement, StatementKind};
use memobits_diagnostics::Span;

fn number(span: Span, n: &str) -> Expr {
    Node {
        span,
        kind: ExprKind::Number(crate::NumberLiteral {
            canonical: n.into(),
            suffix: Some("u32"),
            written: Some(format!("{n}u32")),
        }),
    }
}

fn path(span: Span, name: &str) -> Expr {
    Node {
        span,
        kind: ExprKind::Path(vec![name.into()]),
    }
}

// The expression is a value, never an assignable or borrowable place.
pub(super) fn read(span: Span, id: usize) -> ExprKind {
    ExprKind::Binary {
        operator: "+".into(),
        left: Box::new(path(span, &format!("\0count{id}"))),
        right: Box::new(number(span, "0")),
    }
}

pub(super) fn instrument(before: &mut Vec<Statement>, body: &mut Block, id: usize) {
    let span = body.span;
    let count = format!("\0count{id}");
    let step = format!("\0step{id}");
    let bind = |name: &str, mutable, value| Node {
        span,
        kind: StatementKind::Binding {
            mutable,
            name: name.into(),
            annotation: None,
            value,
        },
    };
    let assign = |name: &str, operator: &str, value| Node {
        span,
        kind: StatementKind::Assign {
            target: path(span, name),
            operator: operator.into(),
            value,
        },
    };
    before.push(bind(&count, true, number(span, "0")));
    before.push(bind(&step, true, number(span, "0")));
    // Checked addition traps only on an actual entry beyond u32::MAX.
    body.statements.splice(
        0..0,
        [
            assign(&count, "+=", path(span, &step)),
            assign(&step, "=", number(span, "1")),
        ],
    );
}
