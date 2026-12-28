//! Numeric literal lexing.
//!
//! Integers may be written in decimal, hexadecimal (`0x`, `0X`), binary (`0b`)
//! or octal (`0o`); `_` separates digits in every integer and float literal.
//! The lexer hands the rest of the compiler one canonical spelling: radix
//! literals become decimal and separators are removed, so contextual typing,
//! range checks, constants and patterns see the same text as for a plain
//! decimal literal. Source spans still cover the original spelling.

use crate::{Diagnostic, SourceId, Span};
use std::{fmt, ops::Deref};

/// A numeric literal: the canonical spelling every check uses, an optional
/// type suffix (such as `u32` or `f64`), and, when the source spelling differs
/// (radix prefix, `_` separators, suffix), the text as written, so diagnostics
/// can echo what the user typed.
#[cfg_attr(feature = "syntax-cache", derive(serde::Serialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NumberLiteral {
    /// Decimal digits (or the float text) without separators or suffix.
    pub canonical: String,
    /// Optional numeric type suffix. The shorthand `f` is stored as `f32`.
    pub suffix: Option<&'static str>,
    /// The source spelling, only when it differs from `canonical`.
    pub written: Option<String>,
}

// Restore the lexer's static spellings without retaining snapshot bytes.
#[cfg(feature = "syntax-cache")]
impl<'de> serde::Deserialize<'de> for NumberLiteral {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(serde::Deserialize)]
        struct CachedNumber<'a> {
            canonical: String,
            #[serde(borrow)]
            suffix: Option<&'a str>,
            written: Option<String>,
        }

        let number = CachedNumber::deserialize(decoder)?;
        let suffix = number
            .suffix
            .map(|suffix| {
                parse_int_suffix(suffix)
                    .or_else(|| parse_float_suffix(suffix))
                    .filter(|canonical| *canonical == suffix)
                    .ok_or_else(|| <D::Error as serde::de::Error>::custom("invalid number suffix"))
            })
            .transpose()?;
        Ok(Self {
            canonical: number.canonical,
            suffix,
            written: number.written,
        })
    }
}

impl NumberLiteral {
    /// A literal spelled exactly like its canonical text.
    pub fn plain(canonical: impl Into<String>) -> Self {
        Self {
            canonical: canonical.into(),
            suffix: None,
            written: None,
        }
    }

    fn spelled(text: &str, canonical: String, suffix: Option<&'static str>) -> Self {
        let written = (text != canonical).then(|| text.to_owned());
        Self {
            canonical,
            suffix,
            written,
        }
    }

    pub fn as_str(&self) -> &str {
        &self.canonical
    }

    /// The literal as the user wrote it.
    pub fn written(&self) -> &str {
        self.written.as_deref().unwrap_or(&self.canonical)
    }

    /// Whether this literal denotes a floating-point value (either by syntax or
    /// by an `f32`/`f64` suffix).
    pub fn is_float(&self) -> bool {
        self.canonical.contains(['.', 'e', 'E']) || matches!(self.suffix, Some("f32" | "f64"))
    }

    /// Whether this is an unsuffixed integer literal.
    pub fn is_untyped_integer(&self) -> bool {
        self.suffix.is_none() && !self.canonical.contains(['.', 'e', 'E'])
    }
}

impl Deref for NumberLiteral {
    type Target = str;
    fn deref(&self) -> &str {
        &self.canonical
    }
}

impl fmt::Display for NumberLiteral {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.canonical)
    }
}

impl From<&str> for NumberLiteral {
    fn from(canonical: &str) -> Self {
        Self::plain(canonical)
    }
}

impl From<String> for NumberLiteral {
    fn from(canonical: String) -> Self {
        Self::plain(canonical)
    }
}

impl PartialEq<str> for NumberLiteral {
    fn eq(&self, other: &str) -> bool {
        self.canonical == other
    }
}

impl PartialEq<&str> for NumberLiteral {
    fn eq(&self, other: &&str) -> bool {
        self.canonical == *other
    }
}

fn parse_int_suffix(suffix: &str) -> Option<&'static str> {
    match suffix {
        "i8" => Some("i8"),
        "i16" => Some("i16"),
        "i32" => Some("i32"),
        "i64" => Some("i64"),
        "u8" => Some("u8"),
        "u16" => Some("u16"),
        "u32" => Some("u32"),
        "u64" => Some("u64"),
        _ => None,
    }
}

fn parse_float_suffix(suffix: &str) -> Option<&'static str> {
    match suffix {
        "f" | "f32" => Some("f32"),
        "f64" => Some("f64"),
        _ => None,
    }
}

/// Lex a number that starts with an ASCII digit at `start`. Returns the end
/// offset and the canonical spelling. Malformed forms push SE001 and yield
/// `"0"` so later phases do not cascade.
pub(crate) fn lex_number(
    source: SourceId,
    text: &str,
    start: usize,
    projection: bool,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, NumberLiteral) {
    let bytes = text.as_bytes();
    if bytes[start] == b'0' {
        let radix = match bytes.get(start + 1) {
            Some(b'x' | b'X') => Some((16, "hexadecimal", "0x")),
            Some(b'b') => Some((2, "binary", "0b")),
            Some(b'o') => Some((8, "octal", "0o")),
            _ => None,
        };
        if let Some((radix, name, prefix)) = radix {
            return lex_radix(source, text, start, radix, name, prefix, diagnostics);
        }
    }
    let mut i = start;
    let mut error: Option<String> = None;
    let (next_i, mut trailing_underscore) = digit_run(bytes, i);
    i = next_i;
    let mut has_dot = false;
    let mut has_exp = false;
    if !projection
        && bytes.get(i) == Some(&b'.')
        && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)
    {
        if trailing_underscore && error.is_none() {
            error = Some("a digit separator must be followed by a digit".into());
        }
        has_dot = true;
        i += 1;
        let (next_i, frac_trailing) = digit_run(bytes, i);
        i = next_i;
        trailing_underscore = frac_trailing;
    }
    if matches!(bytes.get(i), Some(b'e' | b'E')) {
        if trailing_underscore && error.is_none() {
            error = Some("a digit separator must be followed by a digit".into());
        }
        has_exp = true;
        i += 1;
        if matches!(bytes.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        if bytes.get(i).is_some_and(u8::is_ascii_digit) {
            let (next_i, exp_trailing) = digit_run(bytes, i);
            i = next_i;
            trailing_underscore = exp_trailing;
        } else {
            error = Some("expected exponent digits".into());
            trailing_underscore = false;
            while bytes
                .get(i)
                .is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
            {
                i += 1;
            }
        }
    }
    let num_end = i;
    let mut suffix = None;
    if text[i..].chars().next().is_some_and(char::is_alphabetic) {
        while let Some(c) = text[i..].chars().next() {
            if c == '_' || c.is_alphanumeric() {
                i += c.len_utf8();
            } else {
                break;
            }
        }
        let suffix_text = &text[num_end..i];
        if error.is_none() {
            if let Some(int_suffix) = parse_int_suffix(suffix_text) {
                if has_dot || has_exp {
                    error = Some(format!(
                        "integer suffix `{int_suffix}` is not allowed on a floating-point literal"
                    ));
                } else {
                    suffix = Some(int_suffix);
                }
            } else if let Some(float_suffix) = parse_float_suffix(suffix_text) {
                suffix = Some(float_suffix);
            } else {
                error = Some(format!("invalid numeric literal suffix `{suffix_text}`"));
            }
        }
    } else if trailing_underscore && error.is_none() {
        error = Some("a digit separator must be followed by a digit".into());
    }
    let span = Span {
        source,
        start,
        end: i,
    };
    if let Some(message) = error {
        diagnostics.push(crate::diagnostic(1, span, message));
        return (i, "0".into());
    }
    let canonical = text[start..num_end].replace('_', "");
    (
        i,
        NumberLiteral::spelled(&text[start..i], canonical, suffix),
    )
}

/// A run of digits and `_` starting at a digit; reports whether it ended with `_`.
fn digit_run(bytes: &[u8], mut i: usize) -> (usize, bool) {
    while bytes
        .get(i)
        .is_some_and(|byte| byte.is_ascii_digit() || *byte == b'_')
    {
        i += 1;
    }
    (i, bytes[i - 1] == b'_')
}

fn lex_radix(
    source: SourceId,
    text: &str,
    start: usize,
    radix: u32,
    name: &str,
    prefix: &str,
    diagnostics: &mut Vec<Diagnostic>,
) -> (usize, NumberLiteral) {
    let digits_start = start + 2;
    let mut i = digits_start;
    while text[i..]
        .chars()
        .next()
        .is_some_and(|c| c == '_' || c.is_alphanumeric())
    {
        i += text[i..].chars().next().unwrap().len_utf8();
    }
    let span = Span {
        source,
        start,
        end: i,
    };
    let body = &text[digits_start..i];
    let first_non_digit = body
        .char_indices()
        .find(|&(_, c)| c != '_' && !c.is_digit(radix));
    let (digits_part, suffix, message) = if body.starts_with('_') {
        (
            body,
            None,
            Some(format!(
                "a digit separator is not allowed directly after `{prefix}`"
            )),
        )
    } else if body.is_empty() {
        (
            body,
            None,
            Some(format!("expected {name} digits after `{prefix}`")),
        )
    } else if let Some((pos, bad)) = first_non_digit {
        let digits_part = &body[..pos];
        let rest = &body[pos..];
        let has_digits = digits_part.chars().any(|c| c.is_digit(radix));
        if has_digits {
            if let Some(int_suffix) = parse_int_suffix(rest) {
                (digits_part, Some(int_suffix), None)
            } else if parse_float_suffix(rest).is_some() {
                (
                    digits_part,
                    None,
                    Some(format!(
                        "floating-point suffix `{rest}` is not allowed on a {name} literal"
                    )),
                )
            } else if matches!(bad, 'i' | 'u' | 'f') && rest.len() > 1 {
                (
                    digits_part,
                    None,
                    Some(format!("invalid numeric literal suffix `{rest}`")),
                )
            } else {
                (
                    digits_part,
                    None,
                    Some(format!("invalid digit '{bad}' in {name} literal")),
                )
            }
        } else {
            (
                digits_part,
                None,
                Some(format!("invalid digit '{bad}' in {name} literal")),
            )
        }
    } else if body.ends_with('_') {
        (
            body,
            None,
            Some("a digit separator must be followed by a digit".to_owned()),
        )
    } else {
        (body, None, None)
    };
    if let Some(message) = message {
        diagnostics.push(crate::diagnostic(1, span, message));
        return (i, "0".into());
    }
    let digits: String = digits_part.chars().filter(|c| *c != '_').collect();
    match u128::from_str_radix(&digits, radix) {
        Ok(value) => (
            i,
            NumberLiteral::spelled(&text[start..i], value.to_string(), suffix),
        ),
        Err(_) => {
            diagnostics.push(crate::diagnostic(
                1,
                span,
                format!("{name} literal is too large"),
            ));
            (i, "0".into())
        }
    }
}
