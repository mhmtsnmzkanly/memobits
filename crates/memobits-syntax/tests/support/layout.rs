//! Keep source-significant adjacency in generic calls and question-mark pairs.
pub fn significant_gaps(tokens: &[&memobits_syntax::Token]) -> Vec<bool> {
    let mut gaps = vec![false; tokens.len() + 1];
    // The lexer leaves question marks separate for nested optional
    // types and postfix propagation. Both the pair and its attachment
    // to the preceding token can affect expression parsing.
    let question =
        |i: usize| matches!(&tokens[i].kind, memobits_syntax::TokenKind::Symbol(s) if s == "?");
    for open in 1..tokens.len() {
        if question(open - 1)
            && question(open)
            && tokens[open - 1].span.end == tokens[open].span.start
        {
            gaps[open] = true;
            // Separating the final token turns ??= into a different expression.
            if tokens.get(open + 1).is_some_and(|next| {
                tokens[open].span.end == next.span.start
                    && matches!(&next.kind, memobits_syntax::TokenKind::Symbol(s) if s == "=")
            }) {
                gaps[open + 1] = true;
            }
            if open >= 2 && tokens[open - 2].span.end == tokens[open - 1].span.start {
                gaps[open - 1] = true;
            }
        }
        if !matches!(tokens[open - 1].kind, memobits_syntax::TokenKind::Word(_))
            || !matches!(tokens[open].kind, memobits_syntax::TokenKind::Symbol(ref symbol) if symbol == "<")
            || tokens[open - 1].span.end != tokens[open].span.start
        {
            continue;
        }
        let mut depth = 0usize;
        for close in open..tokens.len() {
            match &tokens[close].kind {
                memobits_syntax::TokenKind::Symbol(symbol) if symbol == "<" => depth += 1,
                memobits_syntax::TokenKind::Symbol(symbol) if symbol == ">" => {
                    depth -= 1;
                    if depth == 0 {
                        if matches!(tokens.get(close + 1).map(|token| &token.kind), Some(memobits_syntax::TokenKind::Symbol(symbol)) if symbol == "(")
                        {
                            gaps[open] = true;
                            gaps[close + 1] = true;
                        }
                        break;
                    }
                }
                _ => {}
            }
        }
    }
    gaps
}
