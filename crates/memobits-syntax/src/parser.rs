use crate::ast::{
    Access, AnonymousFunction, AnonymousParameter, Block, Expr, ExprKind, FieldInit, FieldPattern,
    IntegerLiteral, Item, ItemKind, MatchArm, Module, Node, ParseResult, Pattern, PatternKind,
    Statement, StatementKind, StructPatternField, Token, TokenKind, TupleBinding, TupleElement,
    Type, TypeArgument,
};
use crate::interpolation::string_expression;
use crate::lexer::{diagnostic, lex};
use crate::{associated, self_type, templates};
use memobits_diagnostics::{Diagnostic, DiagnosticCode, Severity, SourceId, Span};

/// Parse declarations, recovering at declaration and statement boundaries.
/// SE002 denotes an unexpected token or a missing required token.
pub fn parse(source: SourceId, text: &str) -> ParseResult {
    parse_with(source, text, true)
}

/// The tree as written, without rewriting associated functions into module
/// functions; the formatter needs the source layout.
pub(crate) fn parse_surface(source: SourceId, text: &str) -> ParseResult {
    parse_with(source, text, false)
}

fn parse_with(source: SourceId, text: &str, rewrite: bool) -> ParseResult {
    let lexed = lex(source, text);
    let mut p = Parser {
        tokens: lexed.tokens,
        pos: 0,
        no_struct: false,
        range_bound: None,
        diagnostics: lexed.diagnostics,
        warnings: Vec::new(),
        pending: Vec::new(),
    };
    let mut items = Vec::new();
    while !p.eof() {
        let before = p.pos;
        match p.item() {
            Ok(item) => match &item.kind {
                ItemKind::Use {
                    public,
                    path,
                    group,
                    ..
                } if !group.is_empty() => {
                    for member in group {
                        let mut qualified = path.clone();
                        qualified.push(member.name.clone());
                        items.push(Node {
                            span: item.span,
                            kind: ItemKind::Use {
                                public: *public,
                                path: qualified,
                                alias: member.alias.clone(),
                                group: Vec::new(),
                            },
                        });
                    }
                }
                _ => items.push(item),
            },
            Err(()) => {
                if p.pos == before {
                    p.bump();
                }
                while !p.eof()
                    && !["pub", "fn", "use", "type", "interface", "extend"]
                        .iter()
                        .any(|s| p.at(s))
                    && !(p.at("test") && p.next_at("fn"))
                {
                    p.bump();
                }
            }
        }
        items.append(&mut p.pending);
    }
    let mut module = Module { items };
    self_type::resolve(&mut module, &mut p.diagnostics);
    if rewrite {
        associated::resolve(&mut module, &mut p.diagnostics);
    }
    ParseResult {
        module,
        diagnostics: p.diagnostics,
        warnings: p.warnings,
    }
}
pub(crate) struct Parser {
    pub(crate) tokens: Vec<Token>,
    pub(crate) pos: usize,
    /// A following brace starts a control-flow block. Struct literals need parentheses.
    pub(crate) no_struct: bool,
    /// Set while a `loop ... in` header's first bound is parsed (outside any
    /// brackets): the only place a `..` may follow an expression.
    pub(crate) range_bound: Option<usize>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
    pub(crate) pending: Vec<Item>,
}
pub(crate) type PResult<T> = Result<T, ()>;
/// How a parsed `try` is lowered to match arms.
enum TryArms {
    /// `try e else [name] { handler }`.
    Handler((Option<String>, Block)),
    /// `try e;` discards a failure and the success value.
    Discard,
    /// `target = try e;` assigns the success value and leaves the target alone
    /// on failure.
    Assign(Expr),
}
impl Parser {
    pub(crate) fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }
    pub(crate) fn eof(&self) -> bool {
        self.current().kind == TokenKind::Eof
    }
    pub(crate) fn at(&self, value: &str) -> bool {
        match &self.current().kind {
            TokenKind::Word(s) | TokenKind::Symbol(s) => s == value,
            _ => false,
        }
    }
    /// Whether a word is a plain identifier, not a reserved word.
    pub(crate) fn is_identifier(&self, word: &str) -> bool {
        ![
            "pub", "fn", "use", "as", "type", "let", "var", "borrow", "share", "return", "loop",
            "break", "continue", "if", "else", "true", "false", "while", "struct", "enum",
            "import", "export", "match", "try", "const",
        ]
        .contains(&word)
    }
    pub(crate) fn next_kind(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos + 1).map(|token| &token.kind)
    }
    pub(crate) fn next_at(&self, value: &str) -> bool {
        self.tokens
            .get(self.pos + 1)
            .is_some_and(|token| match &token.kind {
                TokenKind::Word(s) | TokenKind::Symbol(s) => s == value,
                _ => false,
            })
    }
    pub(crate) fn bump(&mut self) -> Token {
        let t = self.current().clone();
        if !self.eof() {
            self.pos += 1;
        }
        t
    }
    pub(crate) fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.bump();
            true
        } else {
            false
        }
    }
    pub(crate) fn fail<T>(&mut self, message: impl Into<String>) -> PResult<T> {
        self.diagnostics
            .push(diagnostic(2, self.current().span, message));
        Err(())
    }
    pub(crate) fn expect(&mut self, s: &str) -> PResult<()> {
        if self.eat(s) {
            Ok(())
        } else {
            self.fail(format!("expected '{s}'"))
        }
    }
    pub(crate) fn span(&self, start: usize) -> Span {
        Span {
            source: self.current().span.source,
            start,
            end: self.tokens[self.pos.saturating_sub(1)].span.end.max(start),
        }
    }
    pub(crate) fn name(&mut self) -> PResult<String> {
        match &self.current().kind {
            TokenKind::Word(s) if self.is_identifier(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            _ => self.fail("expected identifier"),
        }
    }
    pub(crate) fn member_name(&mut self) -> PResult<String> {
        if let TokenKind::Number(raw) = &self.current().kind {
            if raw.suffix.is_none()
                && raw
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || byte == b'_')
            {
                let member = raw.replace('_', "");
                self.bump();
                return Ok(member);
            }
        }
        if self.at("borrow") || self.at("share") {
            let name = match &self.current().kind {
                TokenKind::Word(name) => name.clone(),
                _ => unreachable!("keyword token must be a word"),
            };
            self.bump();
            Ok(name)
        } else {
            self.name()
        }
    }
    pub(crate) fn tuple_label_ahead(&self) -> bool {
        matches!(self.current().kind, TokenKind::Word(_)) && self.next_at(":")
    }
    pub(crate) fn path(&mut self) -> PResult<Vec<String>> {
        let mut p = vec![self.name()?];
        while self.eat("::") {
            p.push(self.name()?);
        }
        Ok(p)
    }
    pub(crate) fn import_path(&mut self) -> PResult<Vec<String>> {
        let mut path = vec![self.name()?];
        while self.at("::") && !self.next_at("{") {
            self.bump();
            path.push(self.name()?);
        }
        Ok(path)
    }
    /// A type including the `T ! E` fallible operator (`Result<T, E>`).
    /// `?` binds tighter than `!`; the error side is a single postfix type.
    pub(crate) fn ty(&mut self) -> PResult<Type> {
        let start = self.current().span.start;
        let value = self.ty_postfix()?;
        if !self.eat("!") {
            return Ok(value);
        }
        let error = self.error_operand()?;
        Ok(Type {
            span: self.span(start),
            path: vec!["!".into()],
            arguments: vec![TypeArgument::Type(value), error],
        })
    }
    /// The error side of `T ! E`: a postfix type, or a parenthesized reference
    /// such as `(borrow E)`. Grouping is syntax only; transport gates still apply.
    pub(crate) fn error_operand(&mut self) -> PResult<TypeArgument> {
        if self.at("(") && (self.next_at("borrow") || self.next_at("share")) {
            let saved = (self.pos, self.diagnostics.len());
            self.bump();
            let start = self.current().span.start;
            let access = self.access();
            let referent = self.ty()?;
            let span = self.span(start);
            self.expect(")")?;
            if !self.at("?") {
                return Ok(TypeArgument::Reference {
                    span,
                    access,
                    referent,
                });
            }
            // `(borrow E)?` is an optional reference: parse it as a postfix type.
            self.pos = saved.0;
            self.diagnostics.truncate(saved.1);
        }
        Ok(TypeArgument::Type(self.ty_postfix()?))
    }
    /// A type without the `!` operator: optional suffixes bind here.
    pub(crate) fn ty_postfix(&mut self) -> PResult<Type> {
        let start = self.current().span.start;
        if self.at("fn") && self.next_at("(") {
            self.bump();
            return self.function_type(start);
        }
        if self.at("var") && self.next_at("fn") {
            // `var fn(...) -> R`: an owned function value whose environment
            // may change when it is called. The path is `\0fn`, `var`.
            self.bump();
            self.bump();
            if !self.at("(") {
                return self.fail("expected `(` after `var fn`");
            }
            let mut ty = self.function_type(start)?;
            ty.path.push("var".into());
            return Ok(ty);
        }
        if self.at("{") {
            self.expect("{")?;
            if self.at("}") {
                return self.fail("an anonymous record type needs at least one named field");
            }
            let mut fields = Vec::new();
            while !self.at("}") && !self.eof() {
                let label = self.name()?;
                self.expect(":")?;
                let ty = self.ty()?;
                fields.push(TypeArgument::TupleField {
                    label: Some(label),
                    ty: Box::new(ty),
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("}")?;
            return Ok(Type {
                span: self.span(start),
                path: vec!["\0record".into()],
                arguments: fields,
            });
        }
        if self.eat("enum") {
            self.expect("[")?;
            let mut path = vec!["\0enum".into()];
            let mut arguments = Vec::new();
            while !self.at("]") && !self.eof() {
                let variant = self.name()?;
                path.push(variant.clone());
                if self.at("(") {
                    self.expect("(")?;
                    let mut payload = Vec::new();
                    while !self.at(")") && !self.eof() {
                        payload.push(TypeArgument::Type(self.ty()?));
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                    if !payload.is_empty() {
                        arguments.push(TypeArgument::TupleField {
                            label: Some(variant),
                            ty: Box::new(Type {
                                span: self.span(start),
                                path: vec!["\0tuple".into()],
                                arguments: payload,
                            }),
                        });
                    }
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("]")?;
            if path.len() == 1 {
                return self.fail("an anonymous enum type needs at least one variant");
            }
            return Ok(Type {
                span: self.span(start),
                path,
                arguments,
            });
        }
        if self.eat("(") {
            if self.eat(")") {
                return Ok(Type {
                    span: self.span(start),
                    path: vec!["\0tuple".into()],
                    arguments: Vec::new(),
                });
            }
            let first_label = if self.tuple_label_ahead() {
                let name = self.name()?;
                self.expect(":")?;
                Some(name)
            } else {
                None
            };
            let access_start = self.current().span.start;
            let access = self.access();
            let referent = self.ty()?;
            let reference_span = self.span(access_start);
            if access == Access::Owned && self.eat(",") {
                let mut elements = vec![TypeArgument::TupleField {
                    label: first_label,
                    ty: Box::new(referent),
                }];
                while !self.at(")") && !self.eof() {
                    let label = if self.tuple_label_ahead() {
                        let name = self.name()?;
                        self.expect(":")?;
                        Some(name)
                    } else {
                        None
                    };
                    elements.push(TypeArgument::TupleField {
                        label,
                        ty: Box::new(self.ty()?),
                    });
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
                let mut ty = Type {
                    span: self.span(start),
                    path: vec!["\0tuple".into()],
                    arguments: elements,
                };
                // Optional suffixes bind to a tuple type like any other type.
                while self.eat("?") {
                    ty = Type {
                        span: self.span(start),
                        path: vec!["?".into()],
                        arguments: vec![TypeArgument::Type(ty)],
                    };
                }
                return Ok(ty);
            }
            if first_label.is_some() {
                return self.fail("a labeled tuple type needs tuple delimiters");
            }
            self.expect(")")?;
            if access != Access::Owned {
                if !self.eat("?") {
                    return self.fail("parenthesized reference types require an optional suffix");
                }
                return Ok(Type {
                    span: self.span(start),
                    path: vec!["?".into()],
                    arguments: vec![TypeArgument::Reference {
                        span: reference_span,
                        access,
                        referent,
                    }],
                });
            }
            let mut ty = referent;
            while self.eat("?") {
                ty = Type {
                    span: self.span(start),
                    path: vec!["?".into()],
                    arguments: vec![TypeArgument::Type(ty)],
                };
            }
            return Ok(ty);
        }
        let path = self.path()?;
        let mut arguments = Vec::new();
        if self.eat("<") {
            let template = templates::lookup_applied(&path);
            let mut index = 0;
            while !self.at(">") && !self.eof() {
                if index > 0 {
                    self.expect(",")?;
                }
                let parameter = template.and_then(|t| t.parameters.get(index));
                arguments.push(match parameter {
                    Some(templates::ParameterKind::Integer) => {
                        if matches!(self.current().kind, TokenKind::Number(_)) {
                            TypeArgument::Integer(self.integer_literal()?)
                        } else {
                            let name = self.name()?;
                            if !name.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
                                return self.fail(
                                    "expected nonnegative integer literal or const parameter",
                                );
                            }
                            TypeArgument::Const(name)
                        }
                    }
                    None if matches!(self.current().kind, TokenKind::Number(_)) => {
                        TypeArgument::Integer(self.integer_literal()?)
                    }
                    _ => {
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
                    }
                });
                index += 1;
                if !self.at(",") {
                    break;
                }
            }
            self.expect(">")?;
            if let Some(template) = template {
                if arguments.len() != template.parameters.len() {
                    return self.fail(template.argument_error);
                }
            }
            if path.len() == 1
                && matches!(
                    path[0].as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "f32"
                        | "f64"
                        | "bool"
                        | "string"
                        | "char"
                )
            {
                return self.fail("primitive types do not accept generic arguments");
            }
        } else if path == ["array"] {
            return self.fail("expected array<element type, length>");
        }
        let mut ty = Type {
            span: self.span(start),
            path,
            arguments,
        };
        while self.eat("?") {
            ty = Type {
                span: self.span(start),
                path: vec!["?".into()],
                arguments: vec![TypeArgument::Type(ty)],
            };
        }
        Ok(ty)
    }
    /// `fn(T1, borrow T2) -> R` after the `fn` keyword. Parameters are
    /// `Type` (owned) or `Reference` arguments; the result is always the last
    /// argument (`Unit` when omitted). The path is `\0fn` (`\0fn`, `var` for
    /// `var fn`).
    pub(crate) fn function_type(&mut self, start: usize) -> PResult<Type> {
        self.expect("(")?;
        let mut arguments = Vec::new();
        while !self.at(")") && !self.eof() {
            let parameter_start = self.current().span.start;
            let access = self.access();
            let ty = self.ty()?;
            arguments.push(match access {
                Access::Owned => TypeArgument::Type(ty),
                Access::Borrow | Access::Share => TypeArgument::Reference {
                    span: self.span(parameter_start),
                    access,
                    referent: ty,
                },
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let result = if self.eat("->") {
            self.ty()?
        } else {
            Type {
                span: self.span(start),
                path: vec!["\0unit".into()],
                arguments: Vec::new(),
            }
        };
        arguments.push(TypeArgument::Type(result));
        Ok(Type {
            span: self.span(start),
            path: vec!["\0fn".into()],
            arguments,
        })
    }
    /// `=> expr` after a function head: a block that is only its tail value.
    /// `=> place = expr` (or any compound assignment, `=> total += x`) is a
    /// block that is only that assignment statement, so its value is Unit.
    pub(crate) fn expression_body(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        let tail = self.nested(|p| p.expr(0))?;
        if [
            "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ]
        .iter()
        .any(|symbol| self.at(symbol))
        {
            let operator = match self.bump().kind {
                TokenKind::Symbol(symbol) => symbol,
                _ => unreachable!(),
            };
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
                body,
                expression,
            })),
        })
    }
    /// Report a non-failing warning. The channel (`ParseResult::warnings`, then
    /// `Resolution::warnings`, then the CLI) currently has no producer: the
    /// migration warnings MW001 to MW003 were removed with the old type spellings.
    #[allow(dead_code)]
    pub(crate) fn warn(&mut self, code: DiagnosticCode, start: usize, message: String) {
        let mut warning = Diagnostic::new(code, Severity::Warning, message);
        warning.span = Some(self.span(start));
        self.warnings.push(warning);
    }
    pub(crate) fn access(&mut self) -> Access {
        if self.eat("borrow") {
            Access::Borrow
        } else if self.eat("share") {
            Access::Share
        } else {
            Access::Owned
        }
    }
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
    pub(crate) fn block(&mut self) -> PResult<Block> {
        let saved = std::mem::replace(&mut self.no_struct, false);
        let block = self.block_inner();
        self.no_struct = saved;
        block
    }
    pub(crate) fn block_inner(&mut self) -> PResult<Block> {
        let start = self.current().span.start;
        self.expect("{")?;
        let mut statements = Vec::new();
        let mut tail = None;
        while !self.at("}") && !self.eof() {
            let before = self.pos;
            match self.statement() {
                Ok((Some(s), _)) => statements.push(s),
                Ok((None, Some(e))) => {
                    tail = Some(Box::new(e));
                    break;
                }
                Ok(_) => {}
                Err(()) => {
                    if self.pos == before {
                        self.bump();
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
                        self.bump();
                    }
                }
            }
        }
        self.expect("}")?;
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
                (String::new(), Some(self.tuple_bindings()?))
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
    pub(crate) fn statement(&mut self) -> PResult<(Option<Statement>, Option<Expr>)> {
        let start = self.current().span.start;
        let kind = if self.at("let") || self.at("var") {
            let mutable = self.eat("var");
            if !mutable {
                self.expect("let")?;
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
            self.expect(";")?;
            StatementKind::Binding {
                mutable,
                name,
                annotation,
                value,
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
            if self.at("{") {
                StatementKind::Loop(self.block()?)
            } else if self.eat("if") {
                let saved = std::mem::replace(&mut self.no_struct, true);
                let condition = self.expr(0);
                self.no_struct = saved;
                StatementKind::LoopIf {
                    condition: condition?,
                    body: self.block()?,
                }
            } else {
                let binding = self.name()?;
                self.expect("in")?;
                let saved = std::mem::replace(&mut self.no_struct, true);
                self.range_bound = Some(self.pos);
                let items = self.expr(0);
                self.range_bound = None;
                match items {
                    Ok(start) if self.at("..") || self.at("..=") => {
                        let inclusive = self.at("..=");
                        self.bump();
                        let end = self.expr(0);
                        self.no_struct = saved;
                        StatementKind::RangeLoop {
                            binding,
                            start,
                            end: end?,
                            inclusive,
                            body: self.block()?,
                        }
                    }
                    other => {
                        self.no_struct = saved;
                        StatementKind::ForEach {
                            binding,
                            items: other?,
                            body: self.block()?,
                        }
                    }
                }
            }
        } else if self.eat("break") {
            self.expect(";")?;
            StatementKind::Break
        } else if self.eat("continue") {
            self.expect(";")?;
            StatementKind::Continue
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
            let block_start = self.at("{") || self.at("if") || self.at("match");
            let e = if block_start {
                self.block_like(true)?
            } else {
                self.expr(0)?
            };
            if [
                "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
            ]
            .iter()
            .any(|s| self.at(s))
            {
                let operator = match self.bump().kind {
                    TokenKind::Symbol(s) => s,
                    _ => unreachable!(),
                };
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
        Ok(Node {
            span: self.span(start),
            kind: ExprKind::If {
                condition,
                then_branch,
                else_branch,
            },
        })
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
                let block_start = p.at("{") || p.at("if") || p.at("match");
                let body = if block_start {
                    p.block_like(true)?
                } else if p.at("return") || p.at("break") || p.at("continue") {
                    p.divergent_arm()?
                } else {
                    p.expr(0)?
                };
                arms.push(MatchArm {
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
    fn try_match(span: Span, operand: Expr, arms: TryArms) -> Expr {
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
                    span,
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: value_path(),
                },
                MatchArm {
                    span: handler.span,
                    pattern: marker("$try_err", name.iter().map(|n| binding(n)).collect()),
                    guard: None,
                    body: Node {
                        span: handler.span,
                        kind: ExprKind::Block(handler),
                    },
                },
            ),
            TryArms::Discard => (
                MatchArm {
                    span,
                    // Bound (not `_`) so an owned success value is moved into
                    // the arm and released there.
                    pattern: marker("$try_ok", vec![binding(VALUE)]),
                    guard: None,
                    body: empty_block(),
                },
                MatchArm {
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
            StatementKind::Break
        } else {
            self.expect("continue")?;
            StatementKind::Continue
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
    /// One pattern at any nesting depth, with `|` alternatives.
    pub(crate) fn pattern(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        let first = self.pattern_alternative()?;
        if !self.at("|") {
            return Ok(first);
        }
        let mut alternatives = vec![first];
        while self.eat("|") {
            alternatives.push(self.pattern_alternative()?);
        }
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Or(alternatives),
        })
    }
    /// One alternative: `_`, a literal, a binding name, a variant path with
    /// optional parenthesized sub-patterns, a binding-at pattern, or a tuple.
    pub(crate) fn pattern_alternative(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        if let Some(literal) = self.literal_pattern()? {
            let inclusive = if self.eat("..=") {
                Some(true)
            } else if self.eat("..") {
                Some(false)
            } else {
                None
            };
            if let Some(inclusive) = inclusive {
                let Some(end) = self.literal_pattern()? else {
                    return self
                        .fail("an integer range pattern needs an integer literal end bound");
                };
                return Ok(Pattern {
                    span: self.span(start),
                    kind: PatternKind::Range {
                        start: Box::new(literal),
                        end: Box::new(end),
                        inclusive,
                    },
                });
            }
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Literal(Box::new(literal)),
            });
        }
        if self.at("(") {
            return self.tuple_pattern();
        }
        let type_start = self.pos;
        let ty = self.ty()?;
        if self.at("{") {
            let (fields, rest) = self.struct_match_pattern()?;
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Struct { ty, fields, rest },
            });
        }
        self.pos = type_start;
        let path = self.path()?;
        if self.eat("@") {
            if path.len() != 1 || path[0] == "_" {
                return self.fail("the left side of `@` must be a binding name");
            }
            let nested = self.pattern_alternative()?;
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::At {
                    binding: path.into_iter().next().unwrap(),
                    pattern: Box::new(nested),
                },
            });
        }
        if path == ["_"] {
            return Ok(Pattern {
                span: self.span(start),
                kind: PatternKind::Wildcard,
            });
        }
        if !self.at("(") {
            let kind = if path.len() == 1 {
                PatternKind::Binding(path.into_iter().next().unwrap())
            } else {
                PatternKind::Variant {
                    path,
                    slots: Vec::new(),
                }
            };
            return Ok(Pattern {
                span: self.span(start),
                kind,
            });
        }
        self.expect("(")?;
        let mut slots = Vec::new();
        while !self.at(")") && !self.eof() {
            slots.push(self.pattern()?);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Variant { path, slots },
        })
    }
    pub(crate) fn struct_match_pattern(&mut self) -> PResult<(Vec<StructPatternField>, bool)> {
        self.expect("{")?;
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at("}") && !self.eof() {
            if self.eat("..") {
                rest = true;
                if self.eat(",") && !self.at("}") {
                    return self.fail("`..` must be the final entry in a struct pattern");
                }
                break;
            }
            let start = self.current().span.start;
            let field = self.name()?;
            let pattern = if self.eat(":") {
                self.pattern()?
            } else {
                Pattern {
                    span: self.span(start),
                    kind: PatternKind::Binding(field.clone()),
                }
            };
            fields.push(StructPatternField {
                span: self.span(start),
                field,
                pattern,
            });
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        Ok((fields, rest))
    }
    /// A number (optionally negative), boolean, character or string literal
    /// used as a pattern.
    pub(crate) fn literal_pattern(&mut self) -> PResult<Option<Expr>> {
        let start = self.current().span.start;
        let negative = self.at("-") && matches!(self.next_kind(), Some(TokenKind::Number(_)));
        if negative {
            self.bump();
        }
        let mut number_span = None;
        let kind = match self.current().kind.clone() {
            TokenKind::Number(raw) => {
                number_span = Some(self.current().span);
                self.bump();
                ExprKind::Number(raw)
            }
            _ if negative => unreachable!("a `-` is consumed only before a number"),
            TokenKind::CharLiteral(value) => {
                self.bump();
                ExprKind::CharLiteral(value)
            }
            TokenKind::StringLiteral(text) => {
                let literal = self.current().span;
                self.bump();
                match string_expression(literal, text) {
                    ExprKind::Interpolation(_) => {
                        return self.fail("a string pattern cannot contain `{name}` placeholders; write `{{` and `}}` for literal braces");
                    }
                    kind => kind,
                }
            }
            TokenKind::RawStringLiteral(text) => {
                self.bump();
                ExprKind::StringLiteral(text)
            }
            TokenKind::Word(word) if word == "true" || word == "false" => {
                self.bump();
                ExprKind::Bool(word == "true")
            }
            _ => return Ok(None),
        };
        let span = self.span(start);
        let literal = Node { span, kind };
        Ok(Some(if negative {
            let operand = Node {
                span: number_span.unwrap_or(span),
                kind: literal.kind,
            };
            Node {
                span,
                kind: ExprKind::Unary {
                    operator: "-".into(),
                    operand: Box::new(operand),
                },
            }
        } else {
            literal
        }))
    }
    /// `(p)` groups one pattern; `(p, q)` and `(p,)` are tuple patterns.
    pub(crate) fn tuple_pattern(&mut self) -> PResult<Pattern> {
        let start = self.current().span.start;
        self.expect("(")?;
        let mut elements = Vec::new();
        let mut trailing_comma = false;
        while !self.at(")") && !self.eof() {
            elements.push(self.pattern()?);
            trailing_comma = self.eat(",");
            if !trailing_comma {
                break;
            }
        }
        self.expect(")")?;
        if elements.is_empty() {
            return self.fail("an empty tuple pattern is not supported");
        }
        if elements.len() == 1 && !trailing_comma {
            return Ok(elements.pop().unwrap());
        }
        Ok(Pattern {
            span: self.span(start),
            kind: PatternKind::Tuple(elements),
        })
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
        let saved_range = self.range_bound.take();
        let result = parse(self);
        self.range_bound = saved_range;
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
        if !matches!(&callee.kind, ExprKind::Path(_) | ExprKind::Field { .. })
            || !self.at("<")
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
    pub(crate) fn call_arguments(&mut self) -> PResult<Vec<Expr>> {
        let arguments = self.nested(|p| {
            let mut arguments = Vec::new();
            while !p.at(")") && !p.eof() {
                arguments.push(p.expr(0)?);
                if !p.eat(",") {
                    break;
                }
            }
            Ok(arguments)
        })?;
        self.expect(")")?;
        Ok(arguments)
    }
    pub(crate) fn array_literal_rest(&mut self) -> PResult<ExprKind> {
        if self.eat("]") {
            return Ok(ExprKind::Array(Vec::new()));
        }
        let first = self.expr(0)?;
        if self.eat(";") {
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
            let mut elements = vec![first];
            while self.eat(",") && !self.at("]") {
                elements.push(self.expr(0)?);
            }
            self.expect("]")?;
            Ok(ExprKind::Array(elements))
        }
    }
    /// `{ name: expression, ... }` after a struct literal's path.
    pub(crate) fn struct_fields(&mut self) -> PResult<Vec<FieldInit>> {
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.at("}") && !self.eof() {
            let start = self.current().span.start;
            let name = self.name()?;
            if self.at(",") || self.at("}") {
                return self.fail(format!(
                    "struct literal field '{name}' needs a value: write '{name}: expression' (shorthand is not supported)"
                ));
            }
            self.expect(":")?;
            let value = self.expr(0)?;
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
    pub(crate) fn range_outside_header<T>(&mut self) -> PResult<T> {
        self.fail(
            "a range `a..b` or `a..=b` is not a value; it is only allowed as the iterable of `loop name in a..b { ... }`",
        )
    }
    pub(crate) fn expr(&mut self, minimum: u8) -> PResult<Expr> {
        let start = self.current().span.start;
        if self.at("..") || self.at("..=") {
            return self.range_outside_header();
        }
        let mut left = if self.at("-") || self.at("!") || self.at("+") || self.at("~") {
            let operator = match self.bump().kind {
                TokenKind::Symbol(s) => s,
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
            self.bump();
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
            let kind = match self.current().kind.clone() {
                TokenKind::Number(n) => {
                    self.bump();
                    ExprKind::Number(n)
                }
                TokenKind::StringLiteral(text) => {
                    let literal = self.current().span;
                    self.bump();
                    string_expression(literal, text)
                }
                TokenKind::RawStringLiteral(text) => {
                    self.bump();
                    ExprKind::StringLiteral(text)
                }
                TokenKind::CharLiteral(value) => {
                    self.bump();
                    ExprKind::CharLiteral(value)
                }
                TokenKind::Word(s) if s == "true" || s == "false" => {
                    self.bump();
                    ExprKind::Bool(s == "true")
                }
                TokenKind::Word(_) => {
                    let (path, type_arguments) = if self.generic_struct_literal_ahead() {
                        let ty = self.ty()?;
                        (ty.path, ty.arguments)
                    } else {
                        (self.path()?, Vec::new())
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
        loop {
            if minimum <= 15 && self.generic_call_ahead(&left) {
                let type_arguments = self.call_type_arguments()?;
                self.expect("(")?;
                let arguments = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments,
                        arguments,
                        interface: None,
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
                let arguments = self.call_arguments()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Call {
                        callee: Box::new(left),
                        type_arguments: Vec::new(),
                        arguments,
                        interface: None,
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
            if minimum <= 15 && self.eat(".") {
                let name = self.member_name()?;
                left = Node {
                    span: self.span(start),
                    kind: ExprKind::Field {
                        base: Box::new(left),
                        name,
                    },
                };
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
            let (operator, power) = match &self.current().kind {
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
                        ".." | "..=" => {
                            if self.range_bound.is_some() {
                                break;
                            }
                            return self.range_outside_header();
                        }
                        _ => break,
                    };
                    (operator.to_owned(), power)
                }
                _ => break,
            };
            if power < minimum {
                break;
            }
            self.bump();
            if matches!(operator.as_str(), "<<" | ">>") {
                self.bump();
            }
            let right = Box::new(self.expr(power + 1)?);
            left = Node {
                span: self.span(start),
                kind: ExprKind::Binary {
                    operator,
                    left: Box::new(left),
                    right,
                },
            };
        }
        Ok(left)
    }
}

#[cfg(test)]
mod warning_channel_tests {
    use super::*;

    #[test]
    pub(crate) fn warning_channel_reaches_the_parse_result_without_failing() {
        use memobits_diagnostics::Category;
        let lexed = lex(SourceId(0), "fn main() {}");
        let mut parser = Parser {
            tokens: lexed.tokens,
            pos: 0,
            no_struct: false,
            range_bound: None,
            diagnostics: lexed.diagnostics,
            warnings: Vec::new(),
            pending: Vec::new(),
        };
        parser.warn(
            DiagnosticCode::new(Category::Migration, 1).unwrap(),
            0,
            "test warning".into(),
        );
        assert_eq!(parser.warnings.len(), 1);
        assert_eq!(parser.warnings[0].severity, Severity::Warning);
        assert!(parser.diagnostics.is_empty());
    }
}
