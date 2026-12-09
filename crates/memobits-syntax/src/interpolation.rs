use crate::ast::{
    Expr, ExprKind, InterpolationAlignment, InterpolationFormat, InterpolationPart,
    InterpolationRadix,
};
use memobits_diagnostics::Span;

/// One piece of a string literal body after brace handling.
#[derive(Debug, PartialEq)]
pub(crate) enum RawPart {
    Text(String),
    /// An identifier with its byte range inside the literal body.
    Name(String, usize, usize, Option<InterpolationFormat>),
}

pub(crate) struct InterpolationError {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) message: &'static str,
}

/// Split a literal body into text and `{identifier[:width]}` placeholders.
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
