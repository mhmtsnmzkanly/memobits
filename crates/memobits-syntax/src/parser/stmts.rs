use super::{PResult, Parser, TryArms};
use crate::ast::{
    Block, Expr, ExprKind, FieldPattern, MatchArm, Node, Pattern, PatternKind, Statement,
    StatementKind, Token, TokenKind, TupleBinding,
};
use crate::lexer::diagnostic;
use memobits_diagnostics::Span;

impl Parser {
    // A nonempty field list starts a record even at a block tail or
    // immediately after a match arrow. It follows ordinary expression rules.
    fn starts_block_expression(&self) -> bool {
        (self.at("{") && !self.looks_like_struct_fields()) || self.at("if") || self.at("match")
    }

    pub(crate) fn block(&mut self) -> PResult<Block> {
        self.enter_nesting()?;
        let saved = std::mem::replace(&mut self.no_struct, false);
        let block = self.block_inner();
        self.no_struct = saved;
        self.depth -= 1;
        block
    }
    pub(crate) fn block_inner(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        self.expect("{")?;
        let mut block = self.block_contents(start)?;
        self.expect("}")?;
        block.span = self.span(start);
        Ok(block)
    }

    fn block_contents(&mut self, start: usize) -> PResult<Block> {
        let mut statements = Vec::new();
        let mut tail = None;
        while !self.at("}") && !self.eof() {
            let before = self.pos;
            let checkpoint = statements.len();
            match self.statement(&mut statements) {
                Ok((Some(s), _)) => {
                    // A singleton block has no subsequent statement to grow for.
                    if statements.is_empty() && self.at("}") {
                        statements.reserve_exact(1);
                    }
                    statements.push(s);
                }
                Ok((None, Some(e))) => {
                    tail = Some(Box::new(e));
                    break;
                }
                Ok(_) => {}
                Err(()) => {
                    statements.truncate(checkpoint);
                    if self.pos == before {
                        self.advance();
                    }
                    let mut depth = 0;
                    while !self.eof() {
                        if self.at("}") && depth == 0 {
                            break;
                        }
                        if self.at("{") {
                            depth += 1;
                        }
                        if self.at("}") {
                            depth -= 1;
                        }
                        if self.eat(";") && depth == 0 {
                            break;
                        }
                        self.advance();
                    }
                }
            }
        }
        Ok(Block {
            span: self.span(start),
            statements,
            tail,
        })
    }
    /// A binding head `Name {` or `a::Name {` marks a destructuring pattern.
    pub(crate) fn at_destructure(&self) -> bool {
        let mut at = self.pos;
        loop {
            if !matches!(
                self.tokens.get(at),
                Some(Token {
                    kind: TokenKind::Word(_),
                    ..
                })
            ) {
                return false;
            }
            match self.tokens.get(at + 1) {
                Some(Token {
                    kind: TokenKind::Symbol(s),
                    ..
                }) if s == "{" => return true,
                Some(Token {
                    kind: TokenKind::Symbol(s),
                    ..
                }) if s == "::" => at += 2,
                _ => return false,
            }
        }
    }
    /// `{ field, field: alias, ... }`. Nested patterns and `..` are gated.
    pub(crate) fn field_patterns(&mut self) -> PResult<Vec<FieldPattern>> {
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            if self.at("..") {
                return self
                    .fail("`..` in a destructuring pattern is not supported; name every field");
            }
            let field = self.name()?;
            let binding = if self.eat(":") {
                let alias = self.name()?;
                if self.at("{") || self.at("::") {
                    return self.fail(
                        "nested destructuring patterns are not supported yet; bind the field to a name",
                    );
                }
                alias
            } else {
                if self.at("{") {
                    return self.fail(
                        "nested destructuring patterns are not supported yet; bind the field to a name",
                    );
                }
                field.clone()
            };
            fields.push(FieldPattern {
                span: self.span(start),
                field,
                binding,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok(fields)
    }
    /// Positional tuple bindings. Nested patterns and discard bindings retain
    /// their tuple position so lowering can consume every slot exactly once.
    pub(crate) fn tuple_bindings(&mut self) -> PResult<Vec<TupleBinding>> {
        self.expect("(")?;
        let mut elements = Vec::new();
        while !self.at(")") && !self.eof() {
            let start = self.current().span.start;
            let (binding, nested) = if self.at("(") {
                self.enter_nesting()?;
                let nested = self.tuple_bindings();
                self.depth -= 1;
                (String::new(), Some(nested?))
            } else {
                let binding = self.name()?;
                if self.at("(") || self.at("{") || self.at("::") {
                    return self
                        .fail("expected a tuple binding, wildcard, or nested tuple pattern");
                }
                if self.at(":") {
                    return self.fail(
                        "tuple destructuring aliases are not supported yet; use positional bindings",
                    );
                }
                (binding, None)
            };
            elements.push(TupleBinding {
                span: self.span(start),
                binding,
                nested,
            });
            if !self.eat(",") {
                if !self.at(")") {
                    return self.fail("expected `,` or `)` in tuple destructuring pattern");
                }
                if elements.len() == 1 {
                    return self
                        .fail("a one-element tuple destructuring pattern needs a trailing comma");
                }
                break;
            }
        }
        self.expect(")")?;
        Ok(elements)
    }
    fn loop_body(
        &mut self,
        statements: &mut Vec<Statement>,
        label: Option<(String, Span)>,
    ) -> PResult<Block> {
        self.loop_labels.push(label);
        let outer = std::mem::take(&mut self.counter_used);
        let id = self.next_counter;
        self.next_counter += 1;
        let previous = std::mem::replace(&mut self.active_counter, id);
        let body = self.block();
        self.loop_labels.pop();
        self.active_counter = previous;
        let used = std::mem::replace(&mut self.counter_used, outer);
        let mut body = body?;
        if used {
            super::counter::instrument(statements, &mut body, id);
        }
        Ok(body)
    }

    fn jump_depth(&mut self) -> PResult<usize> {
        let TokenKind::Word(label) = self.current().kind.clone() else {
            return Ok(0);
        };
        let target = self
            .loop_labels
            .iter()
            .rev()
            .enumerate()
            .find_map(|(depth, entry)| {
                let (name, span) = entry.as_ref()?;
                (name == &label).then_some((depth, *span))
            });
        let span = self.current().span;
        self.label_spans
            .push((span, target.map(|(_, declaration)| declaration)));
        let Some((depth, _)) = target else {
            return self.fail(format!("unknown loop label '{label}'"));
        };
        self.advance();
        Ok(depth)
    }

    // The successful arm owns the remainder of this lexical block. Parsing
    // that continuation under the nesting limit also bounds the lowered AST.
    fn binding_else(
        &mut self,
        start: usize,
        mutable: bool,
        pattern: Pattern,
        value: Expr,
    ) -> PResult<Expr> {
        self.expect("else")?;
        let failure = self.block()?;
        self.expect(";")?;
        self.enter_nesting()?;
        let continuation = self.block_contents(self.current().span.start);
        self.depth -= 1;
        let fallback = Node {
            span: failure.span,
            kind: ExprKind::Block(failure),
        };
        let mut expr = Self::conditional_match(
            self.span(start),
            pattern,
            mutable,
            Box::new(value),
            continuation?,
            fallback,
        );
        if let ExprKind::Match { arms, .. } = &mut expr.kind {
            arms[1].must_diverge = true;
        }
        Ok(expr)
    }

    pub(super) fn statement(
        &mut self,
        statements: &mut Vec<Statement>,
    ) -> PResult<(Option<Statement>, Option<Expr>)> {
        let start = self.current().span.start;
        let kind = if self.at("let") || self.at("var") {
            let mutable = self.eat("var");
            if !mutable {
                self.expect("let")?;
            }
            if (!self.at("(") && self.next_at("("))
                || self.next_at("@")
                || self.next_at("|")
                || (self.next_at("::") && !self.at_destructure())
            {
                let pattern = self.pattern()?;
                self.expect(":=")?;
                let value = self.expr(0)?;
                return Ok((
                    None,
                    Some(self.binding_else(start, mutable, pattern, value)?),
                ));
            }
            if self.at("(") {
                let elements = self.tuple_bindings()?;
                self.expect(":=")?;
                let value = self.expr(0)?;
                self.expect(";")?;
                return Ok((
                    Some(Statement {
                        span: self.span(start),
                        kind: StatementKind::TupleDestructure {
                            mutable,
                            elements,
                            value,
                        },
                    }),
                    None,
                ));
            }
            if self.at_destructure() {
                let path = self.path()?;
                let fields = self.field_patterns()?;
                self.expect(":=")?;
                let value = self.expr(0)?;
                self.expect(";")?;
                return Ok((
                    Some(Statement {
                        span: self.span(start),
                        kind: StatementKind::Destructure {
                            mutable,
                            path,
                            fields,
                            value,
                        },
                    }),
                    None,
                ));
            }
            // Each initializer sees precisely the preceding bindings. Keep
            // their spans disjoint for diagnostics and editor navigation.
            let mut binding_start = start;
            loop {
                let name_span = self.current().span;
                let name = self.name()?;
                let annotation = if self.eat(":=") {
                    None
                } else {
                    self.expect(":")?;
                    let ty = self.ty()?;
                    self.expect("=")?;
                    Some(ty)
                };
                let value = self.expr(0)?;
                if binding_start == start && annotation.is_none() && self.at("else") {
                    let pattern = Pattern {
                        span: name_span,
                        kind: PatternKind::Binding(name),
                    };
                    return Ok((
                        None,
                        Some(self.binding_else(start, mutable, pattern, value)?),
                    ));
                }
                let last = !self.at(",");
                if last {
                    self.expect(";")?;
                }
                statements.push(Statement {
                    span: self.span(binding_start),
                    kind: StatementKind::Binding {
                        mutable,
                        name,
                        annotation,
                        value,
                    },
                });
                if last {
                    return Ok((None, None));
                }
                self.advance();
                binding_start = self.current().span.start;
            }
        } else if self.eat("return") {
            let value = if self.at(";") {
                None
            } else {
                Some(self.expr(0)?)
            };
            self.expect(";")?;
            StatementKind::Return(value)
        } else if self.eat("loop") {
            let label = if self.next_at(":") {
                let span = self.current().span;
                let label = self.name()?;
                self.expect(":")?;
                self.label_spans.push((span, Some(span)));
                if self
                    .loop_labels
                    .iter()
                    .flatten()
                    .any(|(active, _)| active == &label)
                {
                    return self.fail(format!("duplicate active loop label '{label}'"));
                }
                Some((label, span))
            } else {
                None
            };
            if self.at("{") {
                StatementKind::Loop(self.loop_body(statements, label)?)
            } else if let Some((pattern, mutable)) = self.conditional_pattern()? {
                let scrutinee = Box::new(self.before_block()?);
                let success = self.loop_body(statements, label)?;
                let span = self.span(start);
                // Match inside the loop so continue evaluates the next value
                // and a failed pattern breaks only this loop.
                let fallback = Node {
                    span,
                    kind: ExprKind::Block(Block {
                        span,
                        statements: vec![Statement {
                            span,
                            kind: StatementKind::Break(0),
                        }],
                        tail: None,
                    }),
                };
                let attempt =
                    Self::conditional_match(span, pattern, mutable, scrutinee, success, fallback);
                StatementKind::Loop(Block {
                    span,
                    statements: vec![Statement {
                        span,
                        kind: StatementKind::Expression(attempt),
                    }],
                    tail: None,
                })
            } else if self.eat("if") {
                let saved = std::mem::replace(&mut self.no_struct, true);
                let condition = self.expr(0);
                self.no_struct = saved;
                StatementKind::LoopIf {
                    condition: condition?,
                    body: self.loop_body(statements, label)?,
                }
            } else {
                let first_span = self.current().span;
                let first = self.name()?;
                let (index, binding) = if self.eat(",") {
                    let value = self.name()?;
                    if first == value {
                        return self.fail("the loop index and element need distinct names");
                    }
                    (Some((first, first_span)), value)
                } else {
                    (None, first)
                };
                self.expect("in")?;
                let items = self.before_block()?;
                let step = if self.eat("step") {
                    Some(Box::new(self.before_block()?))
                } else {
                    None
                };
                let reversed = self.eat("reversed");
                match items {
                    Expr {
                        kind:
                            ExprKind::Binary {
                                operator,
                                left,
                                right,
                            },
                        ..
                    } if index.is_none() && matches!(operator.as_str(), ".." | "..=") => {
                        let inclusive = operator == "..=";
                        let start = *left;
                        let end = *right;
                        StatementKind::RangeLoop {
                            binding,
                            start,
                            end,
                            inclusive,
                            step,
                            reversed,
                            body: self.loop_body(statements, label)?,
                        }
                    }
                    items => StatementKind::ForEach {
                        index,
                        binding,
                        items,
                        step,
                        reversed,
                        body: self.loop_body(statements, label)?,
                    },
                }
            }
        } else if self.eat("break") {
            let depth = self.jump_depth()?;
            self.expect(";")?;
            StatementKind::Break(depth)
        } else if self.eat("continue") {
            let depth = self.jump_depth()?;
            self.expect(";")?;
            StatementKind::Continue(depth)
        } else if self.at("try") {
            let (try_span, operand, handler) = self.try_parts()?;
            let arms = match handler {
                Some(handler) => {
                    // `try e else { ... }` ends at its closing brace. Without a
                    // `;` and directly before the block's `}`, it is the
                    // block's tail value.
                    if !self.eat(";") && self.at("}") {
                        return Ok((
                            None,
                            Some(Self::try_match(
                                try_span,
                                operand,
                                TryArms::Handler(handler),
                            )),
                        ));
                    }
                    TryArms::Handler(handler)
                }
                None => {
                    if !self.at(";") {
                        return self.try_needs_else(try_span);
                    }
                    self.expect(";")?;
                    TryArms::Discard
                }
            };
            StatementKind::Expression(Self::try_match(try_span, operand, arms))
        } else {
            // A block-like expression at the start of a statement ends at its
            // closing brace: no postfix or binary continuation.
            let block_start = self.starts_block_expression();
            let e = if block_start {
                self.block_like(true)?
            } else {
                self.expr(0)?
            };
            if self.at("++") || self.at("--") {
                let operator = if self.at("++") { "+=" } else { "-=" };
                let span = self.bump().span;
                self.expect(";")?;
                StatementKind::Assign {
                    target: e,
                    operator: operator.into(),
                    value: Node {
                        span,
                        kind: ExprKind::Number("1".into()),
                    },
                }
            } else if self.at(",") {
                let mut targets = vec![e];
                while self.eat(",") {
                    targets.push(self.expr(0)?);
                }
                self.expect("=")?;
                let mut assignments = Vec::with_capacity(targets.len());
                for target in targets {
                    if !assignments.is_empty() {
                        self.expect(",")?;
                    }
                    let value = self.expr(0)?;
                    assignments.push(Statement {
                        span: self.span(target.span.start),
                        kind: StatementKind::Assign {
                            target,
                            operator: "=".into(),
                            value,
                        },
                    });
                }
                self.expect(";")?;
                StatementKind::MultipleAssign(Block {
                    span: self.span(start),
                    statements: assignments,
                    tail: None,
                })
            } else if let Some(operator) = self.assignment_operator() {
                if self.at("try") {
                    let saved = self.pos;
                    let (try_span, operand, handler) = self.try_parts()?;
                    if handler.is_none() {
                        if operator != "=" {
                            self.diagnostics.push(diagnostic(
                                2,
                                try_span,
                                format!(
                                    "`try` without `else` supports only plain `=` assignment, not `{operator}`; write `try expr else name {{ ... }}`"
                                ),
                            ));
                            return Err(());
                        }
                        self.expect(";")?;
                        let kind = StatementKind::Expression(Self::try_match(
                            try_span,
                            operand,
                            TryArms::Assign(e),
                        ));
                        return Ok((
                            Some(Node {
                                span: self.span(start),
                                kind,
                            }),
                            None,
                        ));
                    }
                    self.pos = saved;
                }
                let value = self.expr(0)?;
                self.expect(";")?;
                StatementKind::Assign {
                    target: e,
                    operator,
                    value,
                }
            } else if self.eat(";") {
                StatementKind::Expression(e)
            } else if self.at("}") {
                return Ok((None, Some(e)));
            } else if block_start {
                StatementKind::Expression(e)
            } else {
                return self.fail("expected ';' or block end after expression");
            }
        };
        Ok((
            Some(Node {
                span: self.span(start),
                kind,
            }),
            None,
        ))
    }
    /// Parses a bare block or an `if`/`else` chain, starting at `{` or `if`.
    /// In statement position (`statement == true`) the `else` chain is also
    /// parsed block-only, so the statement ends at its final `}`. Elsewhere the
    /// `else` operand keeps its original full-expression parsing.
    pub(crate) fn block_like(&mut self, statement: bool) -> PResult<Expr> {
        let start = self.current().span.start;
        if self.at("{") {
            let b = self.block()?;
            return Ok(Node {
                span: b.span,
                kind: ExprKind::Block(b),
            });
        }
        if self.at("match") {
            return self.match_expr();
        }
        self.expect("if")?;
        let binding = self.conditional_pattern()?;
        let condition = Box::new(self.before_block()?);
        let then_branch = self.block()?;
        let else_branch = if self.eat("else") {
            if !self.at("if") && !self.at("{") {
                return self.fail("expected 'if' or block after 'else'");
            }
            Some(Box::new(if statement {
                self.block_like(true)?
            } else {
                self.expr(0)?
            }))
        } else {
            None
        };
        if let Some((pattern, mutable)) = binding {
            let span = self.span(start);
            let fallback = else_branch.map(|expr| *expr).unwrap_or_else(|| Node {
                span,
                kind: ExprKind::Block(Block {
                    span,
                    statements: Vec::new(),
                    tail: None,
                }),
            });
            return Ok(Self::conditional_match(
                span,
                pattern,
                mutable,
                condition,
                then_branch,
                fallback,
            ));
        }
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::If {
                condition,
                then_branch,
                else_branch,
            },
        })
    }
    fn conditional_pattern(&mut self) -> PResult<Option<(Pattern, bool)>> {
        let mutable = self.eat("var");
        if !mutable && !self.eat("let") {
            return Ok(None);
        }
        let pattern = self.pattern()?;
        self.expect(":=")?;
        Ok(Some((pattern, mutable)))
    }

    fn conditional_match(
        span: Span,
        pattern: Pattern,
        mutable: bool,
        scrutinee: Box<Expr>,
        success: Block,
        fallback: Expr,
    ) -> Expr {
        let arms = vec![
            MatchArm {
                must_diverge: false,
                span: pattern.span,
                pattern,
                mutable,
                guard: None,
                body: Node {
                    span: success.span,
                    kind: ExprKind::Block(success),
                },
            },
            MatchArm {
                must_diverge: false,
                span: fallback.span,
                mutable: false,
                pattern: Pattern {
                    span: fallback.span,
                    kind: PatternKind::Wildcard,
                },
                guard: None,
                body: fallback,
            },
        ];
        Node {
            span,
            kind: ExprKind::Match { scrutinee, arms },
        }
    }

    /// `match scrutinee { pattern => body, ... }`, starting at `match`. An arm
    /// whose body is block-like (`{`, `if`, `match`) may omit its comma.
    pub(crate) fn match_expr(&mut self) -> PResult<Expr> {
        let start = self.current().span.start;
        self.expect("match")?;
        let scrutinee = Box::new(self.before_block()?);
        self.expect("{")?;
        let mut arms = Vec::new();
        self.nested(|p| {
            while !p.at("}") && !p.eof() {
                let arm_start = p.current().span.start;
                let pattern = p.pattern()?;
                let guard = if p.eat("if") { Some(p.expr(0)?) } else { None };
                p.expect("=>")?;
                let block_start = p.starts_block_expression();
                let body = if block_start {
                    p.block_like(true)?
                } else if p.at("return") || p.at("break") || p.at("continue") {
                    p.divergent_arm()?
                } else {
                    p.expr(0)?
                };
                arms.push(MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span: p.span(arm_start),
                    pattern,
                    guard,
                    body,
                });
                if !p.eat(",") && !block_start && !p.at("}") {
                    return p.fail("expected ',' or '}' after match arm");
                }
            }
            Ok(())
        })?;
        self.expect("}")?;
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::Match { scrutinee, arms },
        })
    }
    pub(crate) fn try_needs_else<T>(&mut self, span: Span) -> PResult<T> {
        self.diagnostics.push(diagnostic(
            2,
            span,
            "`try` needs `else`; write `try expr else name { ... }`, or use it without `else` only as `target = try expr;` or as a statement `try expr;`",
        ));
        Err(())
    }
    /// `try operand [else [name] { handler }]`, starting at `try`. The operand
    /// is a unary-level expression, so `try a.b(c) else e { ... }` reads
    /// `try (a.b(c))`; a following `else` belongs to this (nearest) `try`.
    #[allow(clippy::type_complexity)]
    pub(crate) fn try_parts(&mut self) -> PResult<(Span, Expr, Option<(Option<String>, Block)>)> {
        let start = self.current().span.start;
        self.expect("try")?;
        let operand = self.expr(13)?;
        let handler = if self.eat("else") {
            let name = if self.at("{") {
                None
            } else {
                Some(self.name()?)
            };
            Some((name, self.block()?))
        } else {
            None
        };
        Ok((self.span(start), operand, handler))
    }
    /// `try` is matching sugar. The built-in variant markers `$try_ok` and
    /// `$try_err` resolve to `Ok`/`Err` on a `T ! E` value and to
    /// `Some`/`None` on a `T?` value when the match is checked.
    pub(super) fn try_match(span: Span, operand: Expr, arms: TryArms) -> Expr {
        const VALUE: &str = "$try_value";
        let marker = |name: &str, slots: Vec<Pattern>| Pattern {
            span,
            kind: PatternKind::Variant {
                path: vec![name.to_string()],
                slots,
            },
        };
        let binding = |name: &str| Pattern {
            span,
            kind: PatternKind::Binding(name.to_string()),
        };
        let empty_block = || Node {
            span,
            kind: ExprKind::Block(Block {
                span,
                statements: Vec::new(),
                tail: None,
            }),
        };
        let value_path = || Node {
            span,
            kind: ExprKind::Path(vec![VALUE.to_string()]),
        };
        let (ok, err) = match arms {
            TryArms::Handler((name, handler)) => (
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span,
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: value_path(),
                },
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span: handler.span,
                    pattern: marker("$try_err", name.iter().map(|n| binding(n)).collect()),
                    guard: None,
                    body: Node {
                        span: handler.span,
                        kind: ExprKind::Block(handler),
                    },
                },
            ),
            TryArms::Coalesce(fallback) => (
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span,
                    pattern: marker("$coalesce", vec![binding(VALUE)]),
                    guard: None,
                    body: value_path(),
                },
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span: fallback.span,
                    pattern: marker("$try_err", Vec::new()),
                    guard: None,
                    body: fallback,
                },
            ),
            TryArms::Discard => (
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span,
                    // Bound (not `_`) so an owned success value is moved into
                    // the arm and released there.
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: empty_block(),
                },
                MatchArm {
                    must_diverge: false,
                    mutable: false,
                    span,
                    pattern: marker("$try_err", Vec::new()),
                    guard: None,
                    body: empty_block(),
                },
            ),
            TryArms::Assign(target) => {
                let assign = Node {
                    span,
                    kind: StatementKind::Assign {
                        target,
                        operator: "=".to_string(),
                        value: value_path(),
                    },
                };
                (
                    MatchArm {
                        must_diverge: false,
                        mutable: false,
                        span,
                        pattern: marker("$try_ok", vec![binding(VALUE)]),
                        guard: None,
                        body: Node {
                            span,
                            kind: ExprKind::Block(Block {
                                span,
                                statements: vec![assign],
                                tail: None,
                            }),
                        },
                    },
                    MatchArm {
                        must_diverge: false,
                        mutable: false,
                        span,
                        pattern: marker("$try_err", Vec::new()),
                        guard: None,
                        body: empty_block(),
                    },
                )
            }
        };
        Node {
            span,
            kind: ExprKind::Match {
                scrutinee: Box::new(operand),
                arms: vec![ok, err],
            },
        }
    }
    /// `return [expr]`, `break` or `continue` written directly as an arm body.
    /// It is parsed as a one-statement block, which never falls through.
    pub(crate) fn divergent_arm(&mut self) -> PResult<Expr> {
        let start = self.current().span.start;
        let kind = if self.eat("return") {
            let value = if self.at(",") || self.at("}") {
                None
            } else {
                Some(self.expr(0)?)
            };
            StatementKind::Return(value)
        } else if self.eat("break") {
            StatementKind::Break(self.jump_depth()?)
        } else {
            self.expect("continue")?;
            StatementKind::Continue(self.jump_depth()?)
        };
        let span = self.span(start);
        Ok(Node {
            span,
            kind: ExprKind::Block(Block {
                span,
                statements: vec![Node { span, kind }],
                tail: None,
            }),
        })
    }
}
