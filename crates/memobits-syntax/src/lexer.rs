use crate::ast::{LexResult, Token, TokenKind};
use crate::interpolation::{split_interpolation, string_escape};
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
// Merge adjacent signs only before a semicolon, after skipping comments.
// Elsewhere `a--b` still means subtraction of a negated operand.
fn join_update_signs(tokens: &mut Vec<Token>) {
    let [.., first, second] = tokens.as_mut_slice() else {
        return;
    };
    let (TokenKind::Symbol(left), TokenKind::Symbol(right)) = (&mut first.kind, &second.kind)
    else {
        return;
    };
    if first.span.end == second.span.start && matches!(left.as_str(), "+" | "-") && left == right {
        left.push_str(right);
        first.span.end = second.span.end;
        tokens.pop();
    }
}

/// Lex UTF-8 text; all locations are byte offsets on scalar boundaries.
/// SE001 denotes a lexical error.
pub fn lex(source: SourceId, text: &str) -> LexResult {
    lex_from(source, text, 0)
}

pub(crate) fn lex_from(source: SourceId, text: &str, start: usize) -> LexResult {
    memobits_diagnostics::compiler_phase!(Lex);
    // Avoid reserving a full token array for large comments or literals.
    let mut tokens = Vec::with_capacity(((text.len() - start) / 4).min(16384));
    let mut diagnostics = Vec::new();
    let mut i = start;
    while i < text.len() {
        let start = i;
        let byte = text.as_bytes()[i];
        if matches!(byte, b' ' | b'\t'..=b'\r') {
            i += 1;
            continue;
        }
        let c = if byte.is_ascii() {
            char::from(byte)
        } else {
            text[i..].chars().next().unwrap()
        };
        if !byte.is_ascii() && c.is_whitespace() {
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
            while let Some(&next) = text.as_bytes().get(i) {
                if next == b'_' || next.is_ascii_alphanumeric() {
                    i += 1;
                } else if next.is_ascii() {
                    break;
                } else {
                    let scalar = text[i..].chars().next().unwrap();
                    if !scalar.is_alphanumeric() {
                        break;
                    }
                    i += scalar.len_utf8();
                }
            }
            TokenKind::Word(text[start..i].into())
        } else if c.is_ascii_digit() {
            // After a projection dot, 0.1 denotes two tuple ordinals.
            // A range token (.. or ..=) still permits a decimal endpoint.
            let projection = matches!(
                tokens.last(),
                Some(Token { kind: TokenKind::Symbol(op), .. }) if op == "." || op == "?."
            );
            let (end, number) =
                literals::lex_number(source, text, start, projection, &mut diagnostics);
            i = end;
            TokenKind::Number(number)
        } else if "(){}[],:;=+-*/%!<>&|^.?~@".contains(c) {
            i += symbol_width(&text.as_bytes()[i..]);
            TokenKind::Symbol(text[start..i].into())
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
        if c == ';' {
            join_update_signs(&mut tokens);
        }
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

// Called only for ASCII punctuation. Keep bare shifts split for nested
// type arguments and let the parser distinguish optional assignments.
fn symbol_width(rest: &[u8]) -> usize {
    match rest {
        [b'.', b'.', b'=', ..] | [b'<', b'<', b'=', ..] | [b'>', b'>', b'=', ..] => 3,
        [b'.' | b'?', b'.', ..]
        | [b':', b':', ..]
        | [b'-' | b'=', b'>', ..]
        | [b'&', b'&', ..]
        | [b'|', b'|', ..]
        | [b':' | b'=' | b'!' | b'<' | b'>' | b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|'
        | b'^', b'=', ..] => 2,
        _ => 1,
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

#[test]
fn punctuation_preserves_longest_matches_and_split_shifts() {
    let ops = [
        "..=", "..", "::", ":=", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=",
        "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "?.",
    ];
    for a in "(){}[],:;=+-*/%!<>&|^.?~@".chars() {
        for b in "(){}[],:;=+-*/%!<>&|^.?~@".chars() {
            for tail in ["", "=", "λ"] {
                let input = format!("{a}{b}{tail}");
                let expected = ops
                    .iter()
                    .find(|op| input.starts_with(**op))
                    .map_or(1, |op| op.len());
                assert_eq!(symbol_width(input.as_bytes()), expected, "{input}");
            }
        }
    }
}

#[test]
fn ascii_runs_preserve_unicode_boundaries_and_whitespace() {
    let text = "a9_β2λ\u{b}İsim_0\u{2003}x";
    let result = lex(SourceId(7), text);
    assert!(result.diagnostics.is_empty());
    for (token, expected) in result.tokens.iter().zip(["a9_β2λ", "İsim_0", "x"]) {
        assert_eq!(&text[token.span.start..token.span.end], expected);
        assert_eq!(token.kind, TokenKind::Word(expected.into()));
    }
    assert_eq!(result.tokens.len(), 4);
    let comment = format!("//{}", "x".repeat(1 << 20));
    let result = lex(SourceId(0), &comment);
    assert_eq!(result.tokens.len(), 1);
    assert!(result.tokens.capacity() <= 16384);
}
