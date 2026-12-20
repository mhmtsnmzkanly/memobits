//! Build an ordinary scoped List, loops and pushes for list builders.
//! Generated names cannot be written by source programs.

use crate::{Block, Expr, ExprKind, Node, Statement, StatementKind, LIST_BUILDER};
use memobits_diagnostics::Span;

const ITEM: &str = "\0spread-item";

fn path(name: &str, span: Span) -> Expr {
    Node {
        span,
        kind: ExprKind::Path(vec![name.into()]),
    }
}

fn push(value: Expr) -> Statement {
    let span = value.span;
    let callee = Node {
        span,
        kind: ExprKind::Field {
            base: Box::new(path(LIST_BUILDER, span)),
            name: "push".into(),
        },
    };
    let call = Node {
        span,
        kind: ExprKind::Call {
            callee: Box::new(callee),
            type_arguments: vec![],
            arguments: vec![value],
            argument_names: vec![],
            argument_order: vec![],
            interface: None,
        },
    };
    Node {
        span,
        kind: StatementKind::Expression(call),
    }
}

fn spread(items: Expr) -> Statement {
    let span = items.span;
    let body = Block {
        span,
        statements: vec![push(path(ITEM, span))],
        tail: None,
    };
    let kind = match items.kind {
        ExprKind::Binary {
            operator,
            left,
            right,
        } if operator == ".." || operator == "..=" => StatementKind::RangeLoop {
            binding: ITEM.into(),
            start: *left,
            end: *right,
            inclusive: operator == "..=",
            step: None,
            reversed: false,
            body,
        },
        _ => StatementKind::ForEach {
            index: None,
            binding: ITEM.into(),
            items,
            step: None,
            reversed: false,
            body,
        },
    };
    Node { span, kind }
}

fn builder(span: Span, steps: impl Iterator<Item = Statement>) -> ExprKind {
    let init = Node {
        span,
        kind: StatementKind::Binding {
            mutable: true,
            name: LIST_BUILDER.into(),
            annotation: None,
            value: Node {
                span,
                kind: ExprKind::Array(Vec::new()),
            },
        },
    };
    ExprKind::Block(Block {
        span,
        statements: std::iter::once(init).chain(steps).collect(),
        tail: Some(Box::new(path(LIST_BUILDER, span))),
    })
}

pub(super) fn elements(span: Span, items: Vec<(bool, Expr)>) -> ExprKind {
    if !items.iter().any(|(spread, _)| *spread) {
        return ExprKind::Array(items.into_iter().map(|(_, expr)| expr).collect());
    }
    builder(
        span,
        items.into_iter().map(
            |(expand, item)| {
                if expand {
                    spread(item)
                } else {
                    push(item)
                }
            },
        ),
    )
}

use super::{PResult, Parser};
impl Parser {
    pub(super) fn comprehension(&mut self) -> PResult<ExprKind> {
        let start = self.current().span.start;
        let mut steps = Vec::new();
        let (Some(mut statement), _) = self.statement(&mut steps)? else {
            return self.fail("expected a comprehension loop");
        };
        let body = match &mut statement.kind {
            StatementKind::ForEach { body, .. } | StatementKind::RangeLoop { body, .. } => body,
            _ => return self.fail("a comprehension requires loop name in source"),
        };
        let Some(value) = body.tail.take() else {
            return self.fail("a comprehension requires a final element expression");
        };
        body.statements.push(push(*value));
        self.expect("]")?;
        Ok(builder(
            self.span(start),
            steps.into_iter().chain([statement]),
        ))
    }
}
