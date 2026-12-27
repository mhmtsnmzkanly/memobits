//! Lift explicit suspension points into the existing request protocol.
//! Only inert operands can be left for evaluation after a later suspension.
use super::*;

const MARKER: &str = "\0__taskSuspend";

impl Parser {
    pub(super) fn mark_requests(&mut self) -> Vec<usize> {
        let mut marks = vec![];
        let mut depth = 0;
        for i in self.pos..self.tokens.len().saturating_sub(1) {
            match &self.tokens[i].kind {
                TokenKind::Symbol(s) if s == "{" => depth += 1,
                TokenKind::Symbol(s) if s == "}" => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                TokenKind::Symbol(s)
                    if s == "("
                        && matches!(&self.tokens[i+1].kind,TokenKind::Word(w) if w=="await") =>
                {
                    // Reuse the argument parser, preserving the original spans.
                    self.tokens[i].kind = TokenKind::Word(MARKER.into());
                    self.tokens[i + 1].kind = TokenKind::Symbol("(".into());
                    marks.push(i);
                }
                _ => {}
            }
        }
        marks
    }

    pub(super) fn lift(
        &mut self,
        f: &mut Flow,
        scope: &[Slot],
        mut at: usize,
        expr: &mut Expr,
    ) -> PResult<usize> {
        let mut requests = vec![];
        collect(expr, &mut requests, &mut true);
        for (request, name) in requests {
            f.waits += 1;
            f.lifted += 1;
            if f.waits > 32 {
                return self.fail("at most 32 await points per async function");
            }
            f.value(at, request);
            let live = f.stages[at].scope.clone();
            debug_assert!(live.len() >= scope.len());
            let resume = f.stage(&live);
            let next = f.stage(&live);
            f.stages[next].scope.push(Slot {
                name: name.clone(),
                ty: f.reply.clone(),
                mutable: false,
            });
            f.wait(at, resume, next, &name, None);
            at = next;
        }
        Ok(at)
    }
}

fn collect(expr: &mut Expr, out: &mut Vec<(Expr, String)>, inert: &mut bool) {
    if !*inert {
        return;
    }
    match &mut expr.kind {
        ExprKind::Call {
            callee,
            arguments,
            argument_names,
            ..
        } if matches!(&callee.kind,ExprKind::Path(p) if p==&[MARKER]) => {
            if arguments.len() != 1 || argument_names.iter().any(Option::is_some) {
                *inert = false;
                return;
            }
            let mut request = arguments.pop().unwrap();
            collect(&mut request, out, inert);
            let name = format!("__taskReplySlot{}", out.len());
            expr.kind = ExprKind::Path(vec![format!("\0{name}")]);
            out.push((request, name));
            *inert = true;
            return;
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            collect(left, out, inert);
            if !matches!(operator.as_str(), "&&" | "||" | "??" | "and" | "or") {
                collect(right, out, inert);
            }
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            if let ExprKind::Field { base, .. } = &mut callee.kind {
                collect(base, out, inert);
            } else {
                collect(callee, out, inert);
            }
            for arg in arguments {
                collect(arg, out, inert);
            }
        }
        ExprKind::Unary { operand, .. }
        | ExprKind::Cast { value: operand, .. }
        | ExprKind::Field { base: operand, .. } => collect(operand, out, inert),
        ExprKind::Index { base, index } => {
            collect(base, out, inert);
            collect(index, out, inert);
        }
        ExprKind::Path(_) | ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::CharLiteral(_) => {
            return
        }
        _ => {}
    }
    *inert = false;
}
