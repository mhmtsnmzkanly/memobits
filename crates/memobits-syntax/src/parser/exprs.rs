use super::{PResult, Parser, TryArms};
use crate::ast::{
    Access, AnonymousFunction, AnonymousParameter, Block, Expr, ExprKind, FieldInit,
    IntegerLiteral, Node, StatementKind, Token, TokenKind, TupleElement, TypeArgument,
};

impl Parser {
    // Keep the tokens separate in the lexer: `let x: T??=None;` still
    // ends a nested optional annotation with an ordinary equals sign.
    fn optional_assignment_ahead(&self) -> bool {
        self.at("?")
            && self.next_at("?")
            && self.current().span.end == self.tokens[self.pos + 1].span.start
            && self.tokens[self.pos + 1].span.end == self.tokens[self.pos + 2].span.start
            && matches!(&self.tokens[self.pos + 2].kind, TokenKind::Symbol(s) if s == "=")
    }

    pub(super) fn assignment_operator(&mut self) -> Option<String> {
        if self.optional_assignment_ahead() {
            self.coalescing.push(self.pos);
            self.advance();
            self.advance();
            self.advance();
            return Some("??=".into());
        }
        if [
            "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ]
        .iter()
        .any(|s| self.at(s))
        {
            if let TokenKind::Symbol(s) = &self.bump().kind {
                return Some(s.clone());
            }
        }
        None
    }

    pub(crate) fn expression_body(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        let tail = self.nested(|p| p.expr(0))?;
        if let Some(operator) = self.assignment_operator() {
            let value = self.nested(|p| p.expr(0))?;
            let span = self.span(start);
            return Ok(Block {
                span,
                statements: vec![Node {
                    span,
                    kind: StatementKind::Assign {
                        target: tail,
                        operator,
                        value,
                    },
                }],
                tail: None,
            });
        }
        Ok(Block {
            span: self.span(start),
            statements: Vec::new(),
            tail: Some(Box::new(tail)),
        })
    }
    /// An anonymous function after the `fn` keyword.
    pub(crate) fn anonymous_function(&mut self, start: usize) -> PResult<Expr> {
        let labels = std::mem::take(&mut self.loop_labels);
        let result = self.anonymous_function_inner(start);
        self.loop_labels = labels;
        result
    }

    fn anonymous_function_inner(&mut self, start: usize) -> PResult<Expr> {
        self.expect("(")?;
        let mut parameters = Vec::new();
        while !self.at(")") && !self.eof() {
            let parameter_start = self.current().span.start;
            let mutable = self.eat("var");
            let name = self.name()?;
            let (access, ty) = if self.eat(":") {
                let access = self.access();
                (access, Some(self.ty()?))
            } else {
                (Access::Owned, None)
            };
            parameters.push(AnonymousParameter {
                span: self.span(parameter_start),
                mutable,
                name,
                access,
                ty,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let result = if self.eat("->") {
            Some(self.ty()?)
        } else {
            None
        };
        let default_result = if self.eat("defaults") {
            if result.is_none() {
                return self.fail("`defaults` requires an explicit result type");
            }
            Some(self.before_block()?)
        } else {
            None
        };
        let expression = self.at("=>");
        let body = if self.eat("=>") {
            self.expression_body()?
        } else if self.at("{") {
            self.block()?
        } else {
            return self.fail("expected `=>` or a block as the body of an anonymous function");
        };
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::Function(Box::new(AnonymousFunction {
                parameters,
                result,
                default_result,
                body,
                expression,
            })),
        })
    }
    /// Report a non-failing warning. The channel (`ParseResult::warnings`, then
    /// `Resolution::warnings`, then the CLI) currently has no producer: the
    /// migration warnings MW001 to MW003 were removed with the old type spellings.
    #[allow(dead_code)]
    pub(crate) fn integer_literal(&mut self) -> PResult<IntegerLiteral> {
        match self.current().kind.clone() {
            TokenKind::Number(raw)
                if raw.suffix.is_none() && raw.bytes().all(|b| b.is_ascii_digit() || b == b'_') =>
            {
                let span = self.bump().span;
                Ok(IntegerLiteral {
                    span,
                    raw: raw.canonical,
                })
            }
            _ => self.fail("expected nonnegative integer literal"),
        }
    }
    pub(crate) fn before_block(&mut self) -> PResult<Expr> {
        let saved = std::mem::replace(&mut self.no_struct, true);
        let result = self.expr(0);
        self.no_struct = saved;
        result
    }

    /// Parse inside delimiters, where a brace can start a struct literal.
    pub(crate) fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
        let saved = std::mem::replace(&mut self.no_struct, false);
        let result = parse(self);
        self.no_struct = saved;
        result
    }
    /// At `{`: whether `word :` follows, which no block statement can start with.
    pub(crate) fn looks_like_struct_fields(&self) -> bool {
        matches!(
            (self.tokens.get(self.pos + 1), self.tokens.get(self.pos + 2)),
            (
                Some(Token { kind: TokenKind::Word(_), .. }),
                Some(Token { kind: TokenKind::Symbol(colon), .. })
            ) if colon == ":"
        )
    }
    pub(crate) fn generic_struct_literal_ahead(&self) -> bool {
        if !matches!(self.current().kind, TokenKind::Word(_)) || !self.next_at("<") {
            return false;
        }
        let mut depth = 0usize;
        for token in self.tokens.iter().skip(self.pos + 1) {
            match &token.kind {
                TokenKind::Symbol(symbol) if symbol == "<" => depth += 1,
                TokenKind::Symbol(symbol) if symbol == ">" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.tokens.iter().find(|next| next.span.start >= token.span.end)
                            .is_some_and(|next| matches!(&next.kind, TokenKind::Symbol(symbol) if symbol == "{"));
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }
    /// An expression-level `<...>` is a generic call only when it follows a
    /// path/member and the matching `>` is immediately followed by `(`.
    pub(crate) fn generic_call_ahead(&self, callee: &Expr) -> bool {
        if !matches!(
            &callee.kind,
            ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::OptionalField { .. }
        ) || !self.at("<")
            || callee.span.end != self.current().span.start
        {
            return false;
        }
        let mut depth = 0usize;
        for (offset, token) in self.tokens.iter().enumerate().skip(self.pos) {
            match &token.kind {
                TokenKind::Symbol(symbol) if symbol == "<" => depth += 1,
                TokenKind::Symbol(symbol) if symbol == ">" => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.tokens.get(offset + 1).is_some_and(
                            |next| matches!(&next.kind, TokenKind::Symbol(symbol) if symbol == "("),
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }
    pub(crate) fn projected_path(&mut self) -> PResult<Vec<String>> {
        let mut path = self.path()?;
        if path.len() >= 2 && self.interface_arguments_ahead() {
            let args = self.call_type_arguments()?;
            if args.is_empty()
                || !crate::associated::qualify_projection(path.last_mut().unwrap(), &args)
            {
                return self.fail("qualified projections require simple type names");
            }
            self.expect("::")?;
            path.extend(self.path()?);
        }
        Ok(path)
    }
    pub(crate) fn interface_arguments_ahead(&self) -> bool {
        if !self.at("<") {
            return false;
        }
        let mut depth = 0usize;
        for (index, token) in self.tokens.iter().enumerate().skip(self.pos) {
            match &token.kind {
                TokenKind::Symbol(s) if s == "<" => depth += 1,
                TokenKind::Symbol(s) if s == ">" => {
                    depth -= 1;
                    if depth == 0 {
                        return self.tokens.get(index + 1).is_some_and(
                            |next| matches!(&next.kind,TokenKind::Symbol(s) if s=="::"),
                        );
                    }
                }
                TokenKind::Symbol(s) if matches!(s.as_str(), ";" | "{" | "}") => return false,
                _ => {}
            }
        }
        false
    }
    pub(crate) fn call_type_arguments(&mut self) -> PResult<Vec<TypeArgument>> {
        self.expect("<")?;
        let mut arguments = Vec::new();
        while !self.at(">") && !self.eof() {
            if !arguments.is_empty() {
                self.expect(",")?;
            }
            arguments.push(if matches!(self.current().kind, TokenKind::Number(_)) {
                TypeArgument::Integer(self.integer_literal()?)
            } else {
                let start = self.current().span.start;
                let access = self.access();
                let referent = self.ty()?;
                match access {
                    Access::Owned => TypeArgument::Type(referent),
                    Access::Borrow | Access::Share => TypeArgument::Reference {
                        span: self.span(start),
                        access,
                        referent,
                    },
                }
            });
            if !self.at(",") {
                break;
            }
        }
        self.expect(">")?;
        Ok(arguments)
    }
    pub(crate) fn call_arguments(&mut self) -> PResult<(Vec<Expr>, Vec<Option<String>>)> {
        let (arguments, names) = self.nested(|p| {
            let mut arguments = Vec::new();
            let mut names = Vec::new();

            while !p.at(")") && !p.eof() {
                let named = match &p.current().kind {
                    TokenKind::Word(name)
                        if p.is_identifier(name)
                            && p.tokens.get(p.pos + 1).is_some_and(
                                |tok| matches!(&tok.kind, TokenKind::Symbol(s) if s == ":"),
                            ) =>
                    {
                        let name = name.clone();
                        p.advance();
                        p.advance();
                        Some(name)
                    }
                    _ => None,
                };
                // Positional calls need no parallel vector. Backfill slots
                // only when a named argument actually occurs.
                if named.is_some() || !names.is_empty() {
                    if names.is_empty() {
                        names.resize(arguments.len(), None);
                    }
                    names.push(named);
                }
                let argument = p.expr(0)?;
                // A non-trailing comma means at least two arguments.
                // Avoid growing a one-element allocation on the second push.
                if arguments.is_empty() {
                    arguments.reserve_exact(if p.at(",") && !p.next_at(")") { 2 } else { 1 });
                }
                arguments.push(argument);
                if !p.eat(",") {
                    break;
                }
            }
            Ok((arguments, names))
        })?;
        self.expect(")")?;
        Ok((arguments, names))
    }
    pub(crate) fn array_literal_rest(&mut self) -> PResult<ExprKind> {
        if self.eat("]") {
            return Ok(ExprKind::Array(Vec::new()));
        }
        if self.at("loop") {
            return self.comprehension();
        }
        let start = self.current().span.start;
        let spread = self.eat("..");
        let first = self.expr(0)?;
        if self.eat(";") {
            if spread {
                return self.fail("a spread cannot be repeated with an array count");
            }
            // A module `const` name is kept in `raw` and replaced by the
            // resolver; an unresolved name is reported there.
            // After `;` only an integer literal or a name can follow, so any
            // identifier is a constant name.
            let count = match self.current().kind.clone() {
                TokenKind::Word(name) if self.is_identifier(&name) => {
                    let span = self.bump().span;
                    IntegerLiteral { span, raw: name }
                }
                _ => self.integer_literal()?,
            };
            self.expect("]")?;
            Ok(ExprKind::RepeatArray {
                value: Box::new(first),
                count,
            })
        } else {
            let mut elements = vec![(spread, first)];
            while self.eat(",") && !self.at("]") {
                let spread = self.eat("..");
                elements.push((spread, self.expr(0)?));
            }
            self.expect("]")?;
            Ok(super::lists::elements(self.span(start), elements))
        }
    }
    /// Expand a bare field into a path at the original identifier span.
    pub(crate) fn struct_fields(&mut self) -> PResult<Vec<FieldInit>> {
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            if self.eat("..") {
                let value = self.expr(0)?;
                fields.push(FieldInit {
                    span: self.span(start),
                    name: crate::RECORD_BASE.into(),
                    value,
                });
                self.eat(",");
                if !self.at("}") {
                    return self.fail("the record update base must be last");
                }
                break;
            }
            let name = self.name()?;
            let value = if self.at(",") || self.at("}") {
                Node {
                    span: self.span(start),
                    kind: ExprKind::Path(vec![name.clone()]),
                }
            } else {
                self.expect(":")?;
                self.expr(0)?
            };
            fields.push(FieldInit {
                span: self.span(start),
                name,
                value,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok(fields)
    }
    pub(crate) fn expr(&mut self, minimum: u8) -> PResult<Expr> {
        let start = self.current().span.start;
        self.enter_nesting()?;
        let outer_height = std::mem::take(&mut self.height);
        let result = self.expr_unbounded(minimum);
        self.depth -= 1;
        // Children raised `height` to their tallest subtree; this node adds one.
        let height = self.height + 1;
        self.height = outer_height.max(height);
        let expr = result?;
        if height > super::MAX_NESTING {
            return self.nesting_error(self.span(start));
        }
        Ok(expr)
    }

    // Preserve consecutive postfix propagation at an expression boundary.
    // Before an ambiguous continuation (x?? - 1, x??[i]), a gap before
    // the pair selects coalescing. Parentheses can always disambiguate.
    fn coalescing_ahead(&self) -> bool {
        if !self.at("?")
            || !self.next_at("?")
            || self.current().span.end != self.tokens[self.pos + 1].span.start
        {
            return false;
        }
        let spaced = self.tokens[self.pos - 1].span.end < self.current().span.start;
        match &self.tokens[self.pos + 2].kind {
            TokenKind::Eof => false,
            TokenKind::Word(w) => match w.as_str() {
                "as" | "else" => false,
                "step" | "reversed" if self.no_struct => spaced,
                _ => true,
            },
            TokenKind::Symbol(s) => match s.as_str() {
                "-" | "+" | "(" | "[" => spaced,
                "{" => !self.no_struct,
                "!" | "~" => true,
                _ => false,
            },
            _ => true,
        }
    }

    fn expr_unbounded(&mut self, minimum: u8) -> PResult<Expr> {
        let start = self.current().span.start;
        if self.at("..") || self.at("..=") {
            return self.fail("a range needs a lower bound");
        }
        let mut left = if self.at("-") || self.at("!") || self.at("+") || self.at("~") {
            let operator = match &self.bump().kind {
                TokenKind::Symbol(s) => s.clone(),
                _ => unreachable!(),
            };
            let operand = Box::new(self.expr(13)?);
            Node {
                span: self.span(start),
                kind: ExprKind::Unary { operator, operand },
            }
        } else if self.at("try") {
            let (try_span, operand, handler) = self.try_parts()?;
            let Some(handler) = handler else {
                return self.try_needs_else(try_span);
            };
            Self::try_match(try_span, operand, TryArms::Handler(handler))
        } else if self.at("fn") && self.next_at("(") {
            self.advance();
            self.anonymous_function(start)?
        } else if self.eat("[") {
            let kind = self.nested(Self::array_literal_rest)?;
            Node {
                span: self.span(start),
                kind,
            }
        } else if self.at("{") && self.looks_like_struct_fields() && self.no_struct {
            return self.fail(
                "an anonymous record literal is not allowed directly in an `if` condition, `match` scrutinee, or loop iterable; wrap it in parentheses",
            );
        } else if self.at("{") && self.looks_like_struct_fields() {
            let fields = self.nested(Self::struct_fields)?;
            Node {
                span: self.span(start),
                kind: ExprKind::Struct {
                    path: Vec::new(),
                    type_arguments: Vec::new(),
                    fields,
                },
            }
        } else if self.at("{") || self.at("if") || self.at("match") {
            self.block_like(false)?
        } else if self.eat("(") {
            if self.eat(")") {
                Node {
                    span: self.span(start),
                    kind: ExprKind::Tuple(Vec::new()),
                }
            } else {
                let first_label = if self.tuple_label_ahead() {
                    let name = self.name()?;
                    self.expect(":")?;
                    Some(name)
                } else {
                    None
                };
                let first = self.nested(|p| p.expr(0))?;
                if self.eat(",") {
                    let mut values = vec![TupleElement {
                        span: first.span,
                        label: first_label,
                        value: first,
                    }];
                    while !self.at(")") && !self.eof() {
                        let label = if self.tuple_label_ahead() {
                            let name = self.name()?;
                            self.expect(":")?;
                            Some(name)
                        } else {
                            None
                        };
                        let value = self.expr(0)?;
                        values.push(TupleElement {
                            span: value.span,
                            label,
                            value,
                        });
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                    Node {
                        span: self.span(start),
                        kind: ExprKind::Tuple(values),
                    }
                } else {
                    if first_label.is_some() {
                        return self.fail("a labeled tuple value needs tuple delimiters");
                    }
                    self.expect(")")?;
                    Node {
                        span: self.span(start),
                        kind: first.kind,
                    }
                }
            }
        } else {
            let kind = match &self.current().kind {
                TokenKind::Number(n) => {
                    let n = n.clone();
                    self.advance();
                    ExprKind::Number(n)
                }
                TokenKind::StringLiteral(text) => {
                    let text = text.clone();
                    let literal = self.current().span;
                    self.advance();
                    self.string_expression(literal, text)?
                }
                TokenKind::RawStringLiteral(text) => {
                    let text = text.clone();
                    self.advance();
                    ExprKind::StringLiteral(text)
                }
                TokenKind::CharLiteral(value) => {
                    let value = *value;
                    self.advance();
                    ExprKind::CharLiteral(value)
                }
                TokenKind::Word(s) if s == "true" || s == "false" => {
                    let value = s == "true";
                    self.advance();
                    ExprKind::Bool(value)
                }
                TokenKind::Word(s) if s == "loop_counter" => {
                    if self.loop_labels.is_empty() {
                        return self
                            .fail("loop_counter requires an enclosing loop body in this function");
                    }
                    self.counter_used = true;
                    let span = self.current().span;
                    self.advance();
                    super::counter::read(span, self.active_counter)
                }
                TokenKind::Word(_) => {
                    let (path, type_arguments) = if self.generic_struct_literal_ahead() {
                        let ty = self.ty()?;
                        (ty.path, ty.arguments)
                    } else {
                        (self.projected_path()?, Vec::new())
                    };
                    if self.at("{") && self.no_struct && self.looks_like_struct_fields() {
                        return self.fail(
                            "a struct literal is not allowed directly in an `if` condition, `match` scrutinee, or loop iterable; wrap it in parentheses",
                        );
                    }
                    if self.at("{") && !self.no_struct {
                        let fields = self.nested(Self::struct_fields)?;
                        ExprKind::Struct {
                            path,
                            type_arguments,
                            fields,
                        }
                    } else {
                        ExprKind::Path(path)
                    }
                }
                _ => return self.fail("expected expression"),
            };
            Node {
                span: self.span(start),
                kind,
            }
        };
        let mut selector = None;
        loop {
            // Each postfix or binary step wraps `left` in one more node; the
            // final pass, which wraps nothing, is taken back after the loop.
            self.height += 1;
            if minimum <= 15 && self.generic_call_ahead(&left) {
                let type_arguments = self.call_type_arguments()?;
                self.expect("(")?;
                let (arguments, argument_names) = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments,
                        arguments,
                        argument_names,
                        argument_order: Vec::new(),
                        interface: selector.take(),
                    },
                };
                continue;
            }
            if minimum <= 12 && self.eat("as") {
                let target = self.ty_postfix()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Cast {
                        value: Box::new(left),
                        target,
                    },
                };
                continue;
            }
            if self.optional_assignment_ahead() {
                break;
            }
            if self.coalescing_ahead() {
                if minimum > 0 {
                    break;
                }
                self.coalescing.push(self.pos);
                self.advance();
                self.advance();
                let fallback = self.expr(0)?;
                left = Self::try_match(self.span(start), left, TryArms::Coalesce(fallback));
                continue;
            }
            if minimum <= 15 && self.eat("?") {
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Propagate(Box::new(left)),
                };
                continue;
            }
            if minimum <= 15 && self.eat("[") {
                let index = Box::new(self.nested(|p| p.expr(0))?);
                self.expect("]")?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Index {
                        base: Box::new(left),
                        index,
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat("(") {
                let (arguments, argument_names) = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments: Vec::new(),
                        arguments,
                        argument_names,
                        argument_order: Vec::new(),
                        interface: selector.take(),
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat("of") {
                let interface = self.ty()?;
                let ExprKind::Call {
                    interface: selected,
                    ..
                } = &mut left.kind
                else {
                    return self.fail("interface selection applies to a method call");
                };
                if selected.is_some() {
                    return self.fail("a call can select only one interface");
                }
                *selected = Some(interface);
                left.span = self.span(start);
                continue;
            }
            if minimum <= 15 && self.eat("?.") {
                let name = self.member_name()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::OptionalField {
                        base: Box::new(left),
                        name,
                    },
                };
                continue;
            }
            if minimum <= 15 && self.eat(".") {
                let head = self.current().span.start;
                let mut name = self.member_name()?;
                if self.at("::") || self.interface_arguments_ahead() {
                    let mut path = Vec::new();
                    while self.eat("::") {
                        path.push(name);
                        name = self.name()?;
                    }
                    let arguments = if self.interface_arguments_ahead() {
                        path.push(name);
                        let args = self.call_type_arguments()?;
                        if args.is_empty() {
                            return self.fail("expected an interface type argument");
                        }
                        self.expect("::")?;
                        name = self.name()?;
                        args
                    } else {
                        vec![]
                    };
                    selector = Some(crate::Type {
                        span: self.span(head),
                        path,
                        arguments,
                    });
                }
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Field {
                        base: Box::new(left),
                        name,
                    },
                };
                if selector.is_some() && !self.at("(") && !self.generic_call_ahead(&left) {
                    return self.fail("an interface-qualified method requires a call");
                }
                continue;
            }
            let shift_right = self.at(">")
                && self.tokens.get(self.pos + 1).is_some_and(
                    |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == ">"),
                );
            let shift_left = self.at("<")
                && self.tokens.get(self.pos + 1).is_some_and(
                    |token| matches!(&token.kind, TokenKind::Symbol(symbol) if symbol == "<"),
                );
            let negated = self.at("not") && self.next_at("in");
            let (operator, power) = match &self.current().kind {
                _ if negated => ("in", 4),
                TokenKind::Word(s) if s == "in" => ("in", 4),
                TokenKind::Symbol(s) => {
                    let operator = if shift_right {
                        ">>"
                    } else if shift_left {
                        "<<"
                    } else {
                        s.as_str()
                    };
                    let power = match operator {
                        "||" => 1,
                        "&&" => 2,
                        "==" | "!=" => 3,
                        "<" | "<=" | ">" | ">=" => 4,
                        "|" => 5,
                        "^" => 6,
                        "&" => 7,
                        "<<" | ">>" => 8,
                        "+" | "-" => 9,
                        "*" | "/" | "%" => 11,
                        ".." | "..=" => 0,
                        _ => break,
                    };
                    (operator, power)
                }
                _ => break,
            };
            if power == 0 && minimum == 0 && left.kind.is_range() {
                return self.fail("range operators cannot be chained");
            }
            if power < minimum {
                break;
            }
            let operator = operator.to_owned();
            self.advance();
            if negated || matches!(operator.as_str(), "<<" | ">>") {
                self.advance();
            }
            let rhs_start = self.current().span.start;
            let mut right = Box::new(self.expr(power + 1)?);
            // Membership takes a range as a single operand. Leave logical
            // connectives outside the range, as for any other comparison.
            if operator == "in" && (self.at("..") || self.at("..=")) {
                let range = if self.eat("..=") {
                    "..="
                } else {
                    self.expect("..")?;
                    ".."
                };
                let end = Box::new(self.expr(power + 1)?);
                right = Box::new(Node {
                    span: self.span(rhs_start),
                    kind: ExprKind::Binary {
                        operator: range.into(),
                        left: right,
                        right: end,
                    },
                });
                if self.at("..") || self.at("..=") {
                    return self.fail("range operators cannot be chained");
                }
            }
            left = Node {
                span: self.span(start),
                kind: ExprKind::Binary {
                    operator,
                    left: Box::new(left),
                    right,
                },
            };
            if negated {
                self.height += 1;
                left = Node {
                    span: left.span,
                    kind: ExprKind::Unary {
                        operator: "!".into(),
                        operand: Box::new(left),
                    },
                };
            }
        }
        self.height -= 1;
        Ok(left)
    }
}
