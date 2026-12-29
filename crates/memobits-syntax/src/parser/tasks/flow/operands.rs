//! Lift explicit suspension points into the existing request protocol.
//! Only inert operands can be left for evaluation after a later suspension.
use super::*;

const MARKER: &str = "\0__taskSuspend";

pub(super) fn has_request(tokens: &[Token]) -> bool {
    tokens
        .iter()
        .any(|t| matches!(&t.kind, TokenKind::Word(w) if w == MARKER))
}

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
        // Each lifted operand creates at least one stage. The stage count
        // and insertion ordinal are unique and independent of source trivia.
        let mut requests = vec![];
        if collect(expr, &mut requests, scope, f.stages.len(), false).is_err() {
            return self.fail("bind earlier work in separate task statements");
        }
        if requests.len() > 128 {
            return self.fail("task control flow exceeds 128 stages");
        }
        for (request, name, snapshot) in requests.into_iter().rev() {
            if let Some(snapshot) = snapshot {
                let mut live = f.stages[at].scope.clone();
                // A deferred call gets its concrete state field type after
                // module parsing. The initializer itself uses ordinary inference.
                let ty = match &snapshot {
                    Snapshot::Primitive(ty) => ty.clone(),
                    Snapshot::Call(_) => "u32".into(),
                };
                live.push(Slot {
                    name: name.clone(),
                    ty: ty.clone(),
                    mutable: false,
                });
                let next = f.stage(&live);
                match snapshot {
                    Snapshot::Primitive(_) => f.init(at, request, &name, &ty, next),
                    Snapshot::Call(callee) => {
                        f.saved_calls.insert(name.clone(), (callee, request.span));
                        f.value(at, request);
                        f.stages[at].code = format!("let {name} := __taskValue; {}", f.jump(next));
                    }
                }
                at = next;
                continue;
            }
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

// Walk siblings backwards to discover whether their value must survive a
// later request. Emit in reverse order too, including nested requests.
enum Snapshot {
    Primitive(String),
    Call(String),
}
type Operand = (Expr, String, Option<Snapshot>);

fn collect(
    expr: &mut Expr,
    out: &mut Vec<Operand>,
    scope: &[Slot],
    base_stage: usize,
    later: bool,
) -> Result<(), ()> {
    let before = out.len();
    let snapshot = match &expr.kind {
        ExprKind::Path(p) if p.len() == 1 => {
            let Some(slot) = scope.iter().find(|s| s.mutable && s.name == p[0]) else {
                return Ok(());
            };
            primitive(&slot.ty).then(|| Snapshot::Primitive(slot.ty.clone()))
        }
        ExprKind::Path(_) | ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::CharLiteral(_) => {
            return Ok(())
        }
        ExprKind::Cast { target, .. } if target.path.len() == 1 && target.arguments.is_empty() => {
            primitive(&target.path[0]).then(|| Snapshot::Primitive(target.path[0].clone()))
        }
        ExprKind::Call {
            callee,
            type_arguments,
            ..
        } if later && type_arguments.is_empty() => match &callee.kind {
            ExprKind::Path(p) if p.len() == 1 && !scope.iter().any(|s| s.name == p[0]) => {
                Some(Snapshot::Call(p[0].clone()))
            }
            _ => None,
        },
        _ => None,
    };
    match &mut expr.kind {
        ExprKind::Call {
            callee,
            arguments,
            argument_names,
            ..
        } if matches!(&callee.kind,ExprKind::Path(p) if p==&[MARKER]) => {
            if arguments.len() != 1 || argument_names.iter().any(Option::is_some) {
                return Err(());
            }
            let mut request = arguments.pop().unwrap();
            collect(&mut request, out, scope, base_stage, false)?;
            let name = format!("__taskReplySlot{base_stage}_{}", out.len());
            expr.kind = ExprKind::Path(vec![format!("\0{name}")]);
            out.insert(before, (request, name, None));
            return Ok(());
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            if !matches!(operator.as_str(), "&&" | "||" | "??" | "and" | "or") {
                collect(right, out, scope, base_stage, false)?;
            }
            collect(left, out, scope, base_stage, out.len() > before)?;
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            for arg in arguments.iter_mut().rev() {
                collect(arg, out, scope, base_stage, out.len() > before)?;
            }
            if let ExprKind::Field { base, .. } = &mut callee.kind {
                if out.len() > before
                    && matches!(&base.kind,ExprKind::Path(p) if p.len()==1 && scope.iter().any(|s|s.mutable && s.name==p[0]))
                {
                    // Copying a receiver could redirect a share update.
                    return Err(());
                }
                collect(base, out, scope, base_stage, out.len() > before)?;
            } else {
                collect(callee, out, scope, base_stage, out.len() > before)?;
            }
        }
        ExprKind::Unary { operand, .. }
        | ExprKind::Cast { value: operand, .. }
        | ExprKind::Field { base: operand, .. } => collect(operand, out, scope, base_stage, false)?,
        ExprKind::Index { base, index } => {
            collect(index, out, scope, base_stage, false)?;
            collect(base, out, scope, base_stage, out.len() > before)?;
        }
        _ => {}
    }
    if later {
        let ty = snapshot.ok_or(())?;
        let name = format!("__taskSaved{base_stage}_{}", out.len());
        let kind = std::mem::replace(&mut expr.kind, ExprKind::Path(vec![format!("\0{name}")]));
        out.insert(
            before,
            (
                Expr {
                    kind,
                    span: expr.span,
                },
                name,
                Some(ty),
            ),
        );
    }
    Ok(())
}
