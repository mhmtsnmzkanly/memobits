use crate::ast::{
    Expr, ExprKind, InterpolationAlignment, InterpolationFormat, InterpolationPart,
    InterpolationRadix, LexResult, Token, TokenKind,
};
use crate::literals;
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, SourceId, Span};

pub(crate) fn diagnostic(number: u16, span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Syntax, number).unwrap(),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}
/// Lex UTF-8 text; all locations are byte offsets on scalar boundaries.
/// SE001 denotes a lexical error.
pub fn lex(source: SourceId, text: &str) -> LexResult {
    let mut tokens = Vec::new();
    let mut diagnostics = Vec::new();
    let mut i = 0;
    while i < text.len() {
        let start = i;
        let c = text[i..].chars().next().unwrap();
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        if text[i..].starts_with("//") {
            i = text[i..].find('\n').map_or(text.len(), |n| i + n);
            continue;
        }
        if text[i..].starts_with("/*") {
            i += 2;
            let mut depth = 1;
            while i < text.len() && depth > 0 {
                if text[i..].starts_with("/*") {
                    depth += 1;
                    i += 2;
                } else if text[i..].starts_with("*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += text[i..].chars().next().unwrap().len_utf8();
                }
            }
            if depth > 0 {
                diagnostics.push(diagnostic(
                    1,
                    Span {
                        source,
                        start,
                        end: i,
                    },
                    "unterminated block comment",
                ));
            }
            continue;
        }
        let kind = if c == '`' {
            let (end, token) = lex_raw_string(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '"' {
            let (end, token) = lex_string(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '\'' {
            let (end, token) = lex_char(source, text, start, &mut diagnostics);
            i = end;
            token
        } else if c == '_' || c.is_alphabetic() {
            i += c.len_utf8();
            while let Some(c) = text[i..].chars().next() {
                if c == '_' || c.is_alphanumeric() {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            TokenKind::Word(text[start..i].into())
        } else if c.is_ascii_digit() {
            let (end, number) = literals::lex_number(source, text, start, &mut diagnostics);
            i = end;
            TokenKind::Number(number)
        } else if let Some(op) = [
            "..=", "..", "::", ":=", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=",
            "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
        ]
        .into_iter()
        .find(|op| text[i..].starts_with(op))
        {
            i += op.len();
            TokenKind::Symbol(op.into())
        } else if "(){}[],:;=+-*/%!<>&|^.?~@".contains(c) {
            i += 1;
            TokenKind::Symbol(c.to_string())
        } else {
            i += c.len_utf8();
            diagnostics.push(diagnostic(
                1,
                Span {
                    source,
                    start,
                    end: i,
                },
                format!("unrecognized character {c:?}"),
            ));
            continue;
        };
        tokens.push(Token {
            span: Span {
                source,
                start,
                end: i,
            },
            kind,
        });
    }
    tokens.push(Token {
        span: Span {
            source,
            start: i,
            end: i,
        },
        kind: TokenKind::Eof,
    });
    LexResult {
        tokens,
        diagnostics,
    }
}

fn lex_char(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let mut cursor = start + 1;
    let mut value = None;
    if cursor < text.len() && text.as_bytes()[cursor] == b'\\' {
        cursor += 1;
        if cursor >= text.len() {
            value = None;
        } else {
            let escaped = text[cursor..].chars().next().unwrap();
            cursor += escaped.len_utf8();
            value = Some(match escaped {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '0' => '\0',
                '\\' => '\\',
                '\'' => '\'',
                _ => '\u{fffd}',
            });
            if !matches!(escaped, 'n' | 'r' | 't' | '0' | '\\' | '\'') {
                diagnostics.push(diagnostic(
                    1,
                    Span {
                        source,
                        start,
                        end: cursor,
                    },
                    "unsupported escape in character literal",
                ));
            }
        }
    } else if cursor < text.len() {
        let scalar = text[cursor..].chars().next().unwrap();
        if !matches!(scalar, '\n' | '\r' | '\'') {
            value = Some(scalar);
            cursor += scalar.len_utf8();
        }
    }
    if cursor < text.len() && text.as_bytes()[cursor] == b'\'' {
        cursor += 1;
        if let Some(value) = value {
            return (cursor, TokenKind::CharLiteral(value));
        }
    }
    while cursor < text.len() && !matches!(text.as_bytes()[cursor], b'\'' | b'\n' | b'\r') {
        cursor += text[cursor..].chars().next().unwrap().len_utf8();
    }
    if cursor < text.len() && text.as_bytes()[cursor] == b'\'' {
        cursor += 1;
    }
    diagnostics.push(diagnostic(
        1,
        Span {
            source,
            start,
            end: cursor,
        },
        "character literal must contain exactly one Unicode scalar value",
    ));
    (cursor, TokenKind::CharLiteral('\u{fffd}'))
}

/// One piece of a string literal body after brace handling.
#[derive(Debug, PartialEq)]
enum RawPart {
    Text(String),
    /// An identifier with its byte range inside the literal body.
    Name(String, usize, usize, Option<InterpolationFormat>),
}

struct InterpolationError {
    start: usize,
    end: usize,
    message: &'static str,
}

/// Split a literal body into text and `{identifier[:width]}` placeholders.
/// `{{` and `}}` are literal braces. Unsupported brace contents, a lone `}`
/// and an unterminated `{` are errors.
fn split_interpolation(body: &str) -> Result<Vec<RawPart>, InterpolationError> {
    let mut parts = Vec::new();
    let mut text = String::new();
    let mut chars = body.char_indices().peekable();
    while let Some((offset, c)) = chars.next() {
        match c {
            '{' if matches!(chars.peek(), Some((_, '{'))) => {
                chars.next();
                text.push('{');
            }
            '}' if matches!(chars.peek(), Some((_, '}'))) => {
                chars.next();
                text.push('}');
            }
            '}' => {
                return Err(InterpolationError {
                    start: offset,
                    end: offset + 1,
                    message: "unmatched `}` in string literal; write `}}` for a literal brace",
                });
            }
            '{' => {
                let start = offset + 1;
                let Some(close) = body[start..].find('}').map(|index| start + index) else {
                    return Err(InterpolationError {
                        start: offset,
                        end: body.len().min(offset + 1),
                        message:
                            "unterminated `{` in string literal; write `{{` for a literal brace",
                    });
                };
                let placeholder = &body[start..close];
                let (name, specifier) = placeholder
                    .split_once(':')
                    .map_or((placeholder, None), |(name, specifier)| {
                        (name, Some(specifier))
                    });
                let mut name_chars = name.chars();
                let valid = name_chars
                    .next()
                    .is_some_and(|first| first == '_' || first.is_alphabetic())
                    && name_chars.all(|c| c == '_' || c.is_alphanumeric());
                if name.is_empty() {
                    return Err(InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "empty `{}` in string literal; name a value inside the braces or write `{{` for a literal brace",
                    });
                }
                if !valid {
                    return Err(InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "only a plain identifier and supported width specifier are allowed inside `{}` in a string literal; write `{{` for a literal brace",
                    });
                }
                let format = specifier
                    .map(parse_interpolation_format)
                    .transpose()
                    .map_err(|()| InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: "format specifier accepts alignment and width, `.PRECISION` from 0 to 1024, integer radix `b`, `o`, `x`, or `X`, and `#` radix prefixes",
                    })?;
                if !text.is_empty() {
                    parts.push(RawPart::Text(std::mem::take(&mut text)));
                }
                parts.push(RawPart::Name(
                    name.into(),
                    start,
                    start + name.len(),
                    format,
                ));
                while chars.peek().is_some_and(|(next, _)| *next <= close) {
                    chars.next();
                }
            }
            _ => text.push(c),
        }
    }
    if !text.is_empty() {
        parts.push(RawPart::Text(text));
    }
    Ok(parts)
}

fn parse_interpolation_format(specifier: &str) -> Result<InterpolationFormat, ()> {
    use InterpolationAlignment::{Center, Left, Right};

    let (specifier, radix) = match specifier.as_bytes().last().copied() {
        Some(b'b') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::Binary,
        ),
        Some(b'o') => (&specifier[..specifier.len() - 1], InterpolationRadix::Octal),
        Some(b'x') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::HexLower,
        ),
        Some(b'X') => (
            &specifier[..specifier.len() - 1],
            InterpolationRadix::HexUpper,
        ),
        _ => (specifier, InterpolationRadix::Decimal),
    };

    let (alignment, rest) = match specifier.as_bytes().first().copied() {
        Some(b'<') => (Left, &specifier[1..]),
        Some(b'^') => (Center, &specifier[1..]),
        Some(b'>') => (Right, &specifier[1..]),
        _ => (Right, specifier),
    };
    let (prefix, rest) = match rest.strip_prefix('#') {
        Some(rest) => (true, rest),
        None => (false, rest),
    };
    if prefix && radix == InterpolationRadix::Decimal {
        return Err(());
    }
    let (width_text, precision) = match rest.split_once('.') {
        Some((width, precision))
            if !precision.is_empty()
                && precision.bytes().all(|byte| byte.is_ascii_digit())
                && !precision.contains('.') =>
        {
            (width, Some(precision.parse::<u16>().map_err(|_| ())?))
        }
        Some(_) => return Err(()),
        None => (rest, None),
    };
    if precision.is_some_and(|precision| precision > 1024) {
        return Err(());
    }
    let (fill, digits) = if let Some(digits) = width_text.strip_prefix('0') {
        (b'0', digits)
    } else {
        (b' ', width_text)
    };
    if (digits.is_empty() && precision.is_none() && radix == InterpolationRadix::Decimal)
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(());
    }
    let width = if digits.is_empty() {
        1
    } else {
        digits.parse::<u16>().map_err(|_| ())?
    };
    if !(1..=1024).contains(&width) {
        return Err(());
    }
    Ok(InterpolationFormat {
        width,
        fill,
        alignment,
        radix,
        prefix,
        precision,
    })
}

fn lex_string(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let body = start + 1;
    let mut characters = text[body..].char_indices().peekable();
    while let Some((offset, character)) = characters.next() {
        let end = body + offset;
        match character {
            '\n' | '\r' => {
                diagnostics.push(diagnostic(
                    1,
                    Span { source, start, end },
                    "newline in string literal",
                ));
                return (end, TokenKind::StringLiteral(text[body..end].into()));
            }
            '"' => {
                let raw = &text[body..end];
                if let Err(error) = split_interpolation(raw) {
                    diagnostics.push(diagnostic(
                        1,
                        Span {
                            source,
                            start: body + error.start,
                            end: body + error.end,
                        },
                        error.message,
                    ));
                }
                return (end + 1, TokenKind::StringLiteral(raw.into()));
            }
            '\\' => {
                // Leave physical newlines for the normal recovery path.
                if let Some((escaped_offset, escaped)) =
                    characters.next_if(|(_, escaped)| !matches!(escaped, '\n' | '\r'))
                {
                    if string_escape(escaped).is_none() {
                        diagnostics.push(diagnostic(
                            1,
                            Span {
                                source,
                                start: end,
                                end: body + escaped_offset + escaped.len_utf8(),
                            },
                            r#"invalid string escape; expected \n, \r, \t, \\ or \""#,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    let end = text.len();
    diagnostics.push(diagnostic(
        1,
        Span { source, start, end },
        "unterminated string literal",
    ));
    (end, TokenKind::StringLiteral(text[body..end].into()))
}

fn string_escape(character: char) -> Option<char> {
    match character {
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '\\' | '"' => Some(character),
        _ => None,
    }
}

fn lex_raw_string(
    source: SourceId,
    text: &str,
    start: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, TokenKind) {
    let mut body = String::new();
    let mut cursor = start + 1;
    while cursor < text.len() {
        if text[cursor..].starts_with("``") {
            body.push('`');
            cursor += 2;
        } else if text.as_bytes()[cursor] == b'`' {
            return (cursor + 1, TokenKind::RawStringLiteral(body));
        } else {
            let c = text[cursor..].chars().next().unwrap();
            body.push(c);
            cursor += c.len_utf8();
        }
    }
    diagnostics.push(diagnostic(
        1,
        Span {
            source,
            start,
            end: text.len(),
        },
        "unterminated raw string literal",
    ));
    (text.len(), TokenKind::RawStringLiteral(body))
}

/// Build the expression for a string literal token. A literal without
/// placeholders stays a plain literal (with `{{`/`}}` unescaped); an invalid
/// body was already reported by the lexer and keeps its raw text.
pub(crate) fn string_expression(literal: Span, text: String) -> ExprKind {
    let Ok(parts) = split_interpolation(&text) else {
        return ExprKind::StringLiteral(text);
    };
    if !parts.iter().any(|part| matches!(part, RawPart::Name(..))) {
        return ExprKind::StringLiteral(match parts.into_iter().next() {
            Some(RawPart::Text(text)) => decode_string_escapes(&text),
            _ => String::new(),
        });
    }
    ExprKind::Interpolation(
        parts
            .into_iter()
            .map(|part| match part {
                RawPart::Text(text) => InterpolationPart::Text(decode_string_escapes(&text)),
                RawPart::Name(name, start, end, format) => {
                    let value = Expr {
                        span: Span {
                            source: literal.source,
                            start: literal.start + 1 + start,
                            end: literal.start + 1 + end,
                        },
                        kind: ExprKind::Path(vec![name]),
                    };
                    format.map_or(InterpolationPart::Value(value.clone()), |format| {
                        InterpolationPart::FormattedValue(value, format)
                    })
                }
            })
            .collect(),
    )
}

fn decode_string_escapes(text: &str) -> String {
    let mut decoded = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some(escaped) => {
                    if let Some(character) = string_escape(escaped) {
                        decoded.push(character);
                    } else {
                        decoded.push('\\');
                        decoded.push(escaped);
                    }
                }
                None => decoded.push('\\'),
            }
        } else {
            decoded.push(c);
        }
    }
    decoded
}
