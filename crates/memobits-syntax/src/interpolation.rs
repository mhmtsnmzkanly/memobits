use crate::ast::{
    ExprKind, InterpolationAlignment, InterpolationFormat, InterpolationPart, InterpolationRadix,
};
use memobits_diagnostics::Span;

/// One piece of a string literal body after brace handling.
#[derive(Debug, PartialEq)]
pub(crate) enum RawPart {
    Text(String),
    /// An expression with its starting byte offset inside the literal body.
    Expression(String, usize, Option<InterpolationFormat>),
}

pub(crate) struct InterpolationError {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) message: &'static str,
}

/// Split a literal body into text and `{expression[:format]}` placeholders.
/// `{{` and `}}` are literal braces. Unsupported brace contents, a lone `}`
/// and an unterminated `{` are errors.
pub(crate) fn split_interpolation(body: &str) -> Result<Vec<RawPart>, InterpolationError> {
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
                let (name, specifier) = split_format(placeholder);
                if name.trim().is_empty() || name.contains(['{', '"']) {
                    return Err(InterpolationError {
                        start: offset,
                        end: close + 1,
                        message: if name.trim().is_empty() {
                            "empty `{}` in string literal; write an expression or escape the braces"
                        } else {
                            "nested braces and string literals are not supported in an interpolation expression"
                        },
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
                parts.push(RawPart::Expression(name.into(), start, format));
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

// A format starts at a top-level colon outside a qualified path.
// Calls may themselves contain named arguments.
fn split_format(input: &str) -> (&str, Option<&str>) {
    let mut depth = 0usize;
    let mut chars = input.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        match c {
            '/' if chars.peek().is_some_and(|(_, next)| *next == '/') => break,
            '/' if chars.peek().is_some_and(|(_, next)| *next == '*') => {
                chars.next();
                let mut comments = 1usize;
                while let Some((_, c)) = chars.next() {
                    match (c, chars.peek()) {
                        ('/', Some((_, '*'))) => {
                            chars.next();
                            comments += 1;
                        }
                        ('*', Some((_, '/'))) => {
                            chars.next();
                            comments -= 1;
                            if comments == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
            }
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            '\'' => {
                while let Some((_, c)) = chars.next() {
                    if c == '\\' {
                        chars.next();
                    } else if c == '\'' {
                        break;
                    }
                }
            }
            ':' if depth == 0 => {
                if input[i..]
                    .strip_prefix("::")
                    .and_then(|s| s.trim_start().chars().next())
                    .is_some_and(|c| c == '_' || c.is_alphabetic())
                {
                    chars.next();
                } else {
                    return (&input[..i], Some(&input[i + 1..]));
                }
            }
            _ => {}
        }
    }
    (input, None)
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

pub(crate) fn string_escape(character: char) -> Option<char> {
    match character {
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '\\' | '"' => Some(character),
        _ => None,
    }
}

/// Build the expression for a string literal token. A literal without
/// placeholders stays a plain literal (with `{{`/`}}` unescaped); an invalid
/// body was already reported by the lexer and keeps its raw text.
impl crate::parser::Parser {
    pub(crate) fn string_expression(
        &mut self,
        literal: Span,
        text: String,
    ) -> crate::parser::PResult<ExprKind> {
        let Ok(parts) = split_interpolation(&text) else {
            return Ok(ExprKind::StringLiteral(text));
        };
        if !parts
            .iter()
            .any(|part| matches!(part, RawPart::Expression(..)))
        {
            return Ok(ExprKind::StringLiteral(match parts.into_iter().next() {
                Some(RawPart::Text(text)) => decode_string_escapes(&text),
                _ => String::new(),
            }));
        }
        let mut result = Vec::with_capacity(parts.len());
        for part in parts {
            result.push(match part {
                RawPart::Text(text) => InterpolationPart::Text(decode_string_escapes(&text)),
                RawPart::Expression(text, start, format) => {
                    let value = self.placeholder(literal, start, &text)?;
                    match format {
                        Some(format) => InterpolationPart::FormattedValue(value, format),
                        None => InterpolationPart::Value(value),
                    }
                }
            });
        }
        Ok(ExprKind::Interpolation(result))
    }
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
