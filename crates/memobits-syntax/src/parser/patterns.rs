use super::{PResult, Parser};
use crate::ast::{Expr, ExprKind, Node, Pattern, PatternKind, StructPatternField, TokenKind};

impl Parser {
    /// One pattern at any nesting depth, with `|` alternatives.
    pub(crate) fn pattern(&mut self) -> PResult<Pattern> {
        self.enter_nesting()?;
        let result = self.pattern_unbounded();
        self.depth -= 1;
        result
    }

    fn pattern_unbounded(&mut self) -> PResult<Pattern> {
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
        let path = self.projected_path()?;
        if self.eat("@") {
            if path.len() != 1 || path[0] == "_" {
                return self.fail("the left side of `@` must be a binding name");
            }
            self.enter_nesting()?;
            let nested = self.pattern_alternative();
            self.depth -= 1;
            let nested = nested?;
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
            self.advance();
        }
        let mut number_span = None;
        let kind = match self.current().kind.clone() {
            TokenKind::Number(raw) => {
                number_span = Some(self.current().span);
                self.advance();
                ExprKind::Number(raw)
            }
            _ if negative => unreachable!("a `-` is consumed only before a number"),
            TokenKind::CharLiteral(value) => {
                self.advance();
                ExprKind::CharLiteral(value)
            }
            TokenKind::StringLiteral(text) => {
                let literal = self.current().span;
                self.advance();
                match self.string_expression(literal, text)? {
                    ExprKind::Interpolation(_) => {
                        return self.fail("a string pattern cannot contain `{name}` placeholders; write `{{` and `}}` for literal braces");
                    }
                    kind => kind,
                }
            }
            TokenKind::RawStringLiteral(text) => {
                self.advance();
                ExprKind::StringLiteral(text)
            }
            TokenKind::Word(word) if word == "true" || word == "false" => {
                self.advance();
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
}
