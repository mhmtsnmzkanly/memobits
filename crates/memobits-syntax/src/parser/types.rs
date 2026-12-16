use super::{PResult, Parser};
use crate::ast::{Access, TokenKind, Type, TypeArgument};
use crate::templates;

impl Parser {
    pub(crate) fn ty(&mut self) -> PResult<Type> {
        self.enter_nesting()?;
        let result = self.ty_unbounded();
        self.depth -= 1;
        result
    }

    fn ty_unbounded(&mut self) -> PResult<Type> {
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
            self.advance();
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
            self.advance();
            return self.function_type(start);
        }
        if self.at("var") && self.next_at("fn") {
            // `var fn(...) -> R`: an owned function value whose environment
            // may change when it is called. The path is `\0fn`, `var`.
            self.advance();
            self.advance();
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
        let path = self.projected_path()?;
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
    pub(crate) fn access(&mut self) -> Access {
        if self.eat("borrow") {
            Access::Borrow
        } else if self.eat("share") {
            Access::Share
        } else {
            Access::Owned
        }
    }
}
