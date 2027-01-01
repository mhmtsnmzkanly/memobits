mod revision;
pub use revision::ParsedSource;
mod counter;
mod exprs;
mod lists;
mod patterns;
#[cfg(test)]
mod snapshots;
mod stmts;
mod tasks;
mod types;

use crate::ast::{Block, Expr, Item, ItemKind, Module, Node, ParseResult, Token, TokenKind};
use crate::lexer::{diagnostic, lex};
use crate::{associated, self_type};
use memobits_diagnostics::{Diagnostic, DiagnosticCode, Severity, SourceId, Span};

#[cfg(feature = "editor-timings")]
thread_local! {
    static PARSES: std::cell::Cell<(u64, std::time::Duration)> = const {
        std::cell::Cell::new((0, std::time::Duration::ZERO))
    };
}

/// Drain parse count and elapsed time on this thread, including lexing.
#[cfg(feature = "editor-timings")]
pub fn take_parse_timings() -> (u64, std::time::Duration) {
    PARSES.take()
}

/// Parse declarations, recovering at declaration and statement boundaries.
/// SE002 denotes an unexpected token or a missing required token.
pub fn parse(source: SourceId, text: &str) -> ParseResult {
    parse_with(source, text, true).0
}

/// Return the original lexer tokens alongside the rewritten module.
/// Both have the same source identity, even after parser recovery.
pub fn parse_with_tokens(source: SourceId, text: &str) -> (ParseResult, Vec<Token>) {
    let (parsed, _, tokens) = parse_with(source, text, true);
    (parsed, tokens)
}

/// The tree as written, without rewriting associated functions into module
/// functions; the formatter needs the source layout.
pub(crate) fn parse_surface(source: SourceId, text: &str) -> (ParseResult, Vec<usize>) {
    let (parsed, coalescing, _) = parse_with(source, text, false);
    (parsed, coalescing)
}

fn parse_with(
    source: SourceId,
    text: &str,
    rewrite: bool,
) -> (ParseResult, Vec<usize>, Vec<Token>) {
    memobits_diagnostics::compiler_phase!(Parse);
    #[cfg(feature = "editor-timings")]
    let started = std::time::Instant::now();
    // A complete source can disprove both Self substitution and
    // imported Box qualification. Retain the general path for fragments.
    let resolve_types = text.contains("Self") || text.contains("Box");
    let result = parse_tokens(lex(source, text), rewrite, resolve_types, |_, _| {});
    #[cfg(feature = "editor-timings")]
    record_parse(started);
    result
}

#[cfg(feature = "editor-timings")]
fn record_parse(started: std::time::Instant) {
    let (count, elapsed) = PARSES.get();
    PARSES.set((count + 1, elapsed + started.elapsed()));
}

// Report source declarations before grouped imports and associated functions
// are rewritten. Recovery ranges include the tokens skipped by the parser.
fn parse_tokens(
    lexed: crate::LexResult,
    rewrite: bool,
    resolve_types: bool,
    event: impl FnMut(Span, Option<&Item>),
) -> (ParseResult, Vec<usize>, Vec<Token>) {
    let (mut parsed, coalescing, tokens) = parse_items(lexed, Vec::new(), event);
    finish(&mut parsed, rewrite, resolve_types);
    (parsed, coalescing, tokens)
}

fn finish(parsed: &mut ParseResult, rewrite: bool, resolve_types: bool) {
    if resolve_types {
        self_type::resolve(&mut parsed.module, &mut parsed.diagnostics);
    }
    if rewrite {
        associated::resolve(&mut parsed.module, &mut parsed.diagnostics);
    }
}

fn parse_items(
    lexed: crate::LexResult,
    mut items: Vec<Item>,
    mut event: impl FnMut(Span, Option<&Item>),
) -> (ParseResult, Vec<usize>, Vec<Token>) {
    let mut p = Parser {
        tokens: lexed.tokens,
        pos: 0,
        no_struct: false,
        in_task: false,
        loop_labels: Vec::new(),
        counter_used: false,
        next_counter: 0,
        active_counter: 0,
        label_spans: Vec::new(),
        coalescing: Vec::new(),
        diagnostics: lexed.diagnostics,
        warnings: Vec::new(),
        pending: Vec::new(),
        depth: 0,
        height: 0,
        nesting_reported: false,
    };
    while !p.eof() {
        p.next_counter = 0;
        let before = p.pos;
        let start = p.current().span;
        match p.item() {
            Ok(item) => {
                event(item.span, Some(&item));
                match &item.kind {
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
                }
            }
            Err(()) => {
                if p.pos == before {
                    p.advance();
                }
                while !p.eof()
                    && !["pub", "fn", "use", "type", "interface", "extend"]
                        .iter()
                        .any(|s| p.at(s))
                    && !(p.at("test") && p.next_at("fn"))
                {
                    p.advance();
                }
                event(
                    Span {
                        end: p.current().span.start,
                        ..start
                    },
                    None,
                );
            }
        }
        items.append(&mut p.pending);
    }
    tasks::resolve_saved_calls(&mut items, &mut p.diagnostics);
    let module = Module { items };
    (
        ParseResult {
            loop_labels: p.label_spans,
            module,
            diagnostics: p.diagnostics,
            warnings: p.warnings,
        },
        p.coalescing,
        p.tokens,
    )
}
pub(crate) struct Parser {
    pub(crate) tokens: Vec<Token>,
    pub(crate) pos: usize,
    /// A following brace starts a control-flow block. Struct literals need parentheses.
    pub(crate) no_struct: bool,
    in_task: bool,
    loop_labels: Vec<Option<(String, Span)>>,
    counter_used: bool,
    next_counter: usize,
    active_counter: usize,
    /// First token of each infix ?? for the formatter.
    coalescing: Vec<usize>,
    label_spans: Vec<(Span, Option<Span>)>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
    pub(crate) pending: Vec<Item>,
    /// Active expression, type and pattern parses (recursion depth).
    pub(crate) depth: usize,
    /// Height of the tallest expression completed inside the current one.
    pub(crate) height: usize,
    /// Only the first nesting-limit error of a file is reported.
    pub(crate) nesting_reported: bool,
}
pub(crate) type PResult<T> = Result<T, ()>;

/// Deepest supported nesting of expressions, types and patterns. Later
/// stages walk the tree recursively; the limit keeps pathological input from
/// overflowing the stack. Long operator, call or `else if` chains count one
/// level per link.
pub const MAX_NESTING: usize = 256;
/// How a parsed `try` is lowered to match arms.
enum TryArms {
    Coalesce(Expr),
    /// `try e else [name] { handler }`.
    Handler((Option<String>, Block)),
    /// `try e;` discards a failure and the success value.
    Discard,
    /// `target = try e;` assigns the success value and leaves the target alone
    /// on failure.
    Assign(Expr),
}
impl Parser {
    // Keep the enclosing nesting budget and source coordinates. Formatter
    // token indices inside a literal belong only to this temporary stream.
    pub(crate) fn placeholder(&mut self, literal: Span, start: usize, text: &str) -> PResult<Expr> {
        let offset = literal.start + 1 + start;
        let mut lexed = lex(literal.source, text);
        let shift = |span: &mut Span| {
            span.start += offset;
            span.end += offset;
        };
        if !lexed.diagnostics.is_empty() {
            for mut diagnostic in lexed.diagnostics {
                if let Some(span) = &mut diagnostic.span {
                    shift(span);
                }
                self.diagnostics.push(diagnostic);
            }
            return Err(());
        }
        for token in &mut lexed.tokens {
            shift(&mut token.span);
            // Interpolation tokens are temporary and invisible to the task
            // body's outer scan. Never expose the generated poll receiver.
            if self.in_task
                && matches!(&token.kind, TokenKind::Word(name)
                if name == "self" || name.starts_with("__task"))
            {
                self.diagnostics
                    .push(diagnostic(2, token.span, "reserved task binding"));
                return Err(());
            }
            if matches!(token.kind, TokenKind::RawStringLiteral(_)) {
                self.diagnostics.push(diagnostic(
                    2,
                    token.span,
                    "bind a raw string to a local before interpolation",
                ));
                return Err(());
            }
        }
        let tokens = std::mem::replace(&mut self.tokens, lexed.tokens);
        let pos = std::mem::take(&mut self.pos);
        let no_struct = std::mem::take(&mut self.no_struct);
        let operators = self.coalescing.len();
        let result = self.expr(0).and_then(|expr| {
            if self.eof() {
                Ok(expr)
            } else {
                self.fail("expected the end of the interpolation expression")
            }
        });
        self.tokens = tokens;
        self.pos = pos;
        self.no_struct = no_struct;
        self.coalescing.truncate(operators);
        result
    }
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
        !matches!(
            word,
            "pub"
                | "fn"
                | "use"
                | "as"
                | "type"
                | "let"
                | "var"
                | "borrow"
                | "share"
                | "return"
                | "loop"
                | "loop_counter"
                | "break"
                | "continue"
                | "if"
                | "else"
                | "true"
                | "false"
                | "while"
                | "struct"
                | "enum"
                | "import"
                | "export"
                | "match"
                | "try"
                | "const"
        )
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
    pub(crate) fn advance(&mut self) {
        if !self.eof() {
            self.pos += 1;
        }
    }
    pub(crate) fn bump(&mut self) -> &Token {
        let pos = self.pos;
        self.advance();
        &self.tokens[pos]
    }
    pub(crate) fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.advance();
            true
        } else {
            false
        }
    }
    /// Enter one nested expression, type or pattern; fail past `MAX_NESTING`.
    pub(crate) fn enter_nesting(&mut self) -> PResult<()> {
        if self.depth >= MAX_NESTING {
            return self.nesting_error(self.current().span);
        }
        self.depth += 1;
        Ok(())
    }
    pub(crate) fn nesting_error<T>(&mut self, span: Span) -> PResult<T> {
        if !std::mem::replace(&mut self.nesting_reported, true) {
            self.diagnostics.push(diagnostic(
                2,
                span,
                format!("syntax nesting is too deep (limit: {MAX_NESTING} nested expressions, blocks, types or patterns); split the code into smaller expressions or functions"),
            ));
        }
        // Stop here: recovery inside such input would only add noise.
        self.pos = self.tokens.len() - 1;
        Err(())
    }
    pub(crate) fn fail<T>(&mut self, message: impl Into<String>) -> PResult<T> {
        if self.nesting_reported {
            return Err(());
        }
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
                self.advance();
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
                self.advance();
                return Ok(member);
            }
        }
        if self.at("borrow") || self.at("share") {
            let name = match &self.current().kind {
                TokenKind::Word(name) => name.clone(),
                _ => unreachable!("keyword token must be a word"),
            };
            self.advance();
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
            self.advance();
            path.push(self.name()?);
        }
        Ok(path)
    }
    /// A type including the `T ! E` fallible operator (`Result<T, E>`).
    /// `?` binds tighter than `!`; the error side is a single postfix type.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn warn(&mut self, code: DiagnosticCode, start: usize, message: String) {
        let mut warning = Diagnostic::new(code, Severity::Warning, message);
        warning.span = Some(self.span(start));
        self.warnings.push(warning);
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
            in_task: false,
            loop_labels: Vec::new(),
            counter_used: false,
            next_counter: 0,
            active_counter: 0,
            label_spans: Vec::new(),
            coalescing: Vec::new(),
            diagnostics: lexed.diagnostics,
            warnings: Vec::new(),
            pending: Vec::new(),
            depth: 0,
            height: 0,
            nesting_reported: false,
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
