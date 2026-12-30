//! Reuse a clean prefix up to an unambiguous top-level closing brace.
use super::*;

/// One source revision. The boolean returned by update counts whole-file hits.
#[derive(Default)]
pub struct ParsedSource {
    previous: Option<(SourceId, String, ParseResult)>,
    prefix: usize,
}

impl ParsedSource {
    pub fn source_id(&self) -> Option<SourceId> {
        self.previous.as_ref().map(|(id, _, _)| *id)
    }

    pub fn update(&mut self, source: SourceId, text: &str) -> (ParseResult, bool) {
        let mut start = 0;
        let mut items = Vec::new();
        if let Some((id, old, previous)) = self.previous.take() {
            if old == text {
                let rebound = if id == source {
                    Some(previous)
                } else {
                    previous.rebase_source(id, source)
                };
                if let Some(previous) = rebound {
                    let mut result = previous.clone();
                    self.previous = Some((source, old, previous));
                    if self.prefix != 0 {
                        finish(&mut result, true, true);
                    }
                    return (result, true);
                }
            } else if id == source && self.prefix != 0 {
                let mut count = 0;
                for item in previous.module.items.iter().take(self.prefix) {
                    let end = item.span.end;
                    if text.get(start..end) != old.get(start..end) {
                        break;
                    }
                    count += 1;
                    start = end;
                }
                if count != 0 {
                    items = previous.module.items;
                    items.truncate(count);
                }
            }
        }
        #[cfg(feature = "editor-timings")]
        let started = std::time::Instant::now();
        let tokens = crate::lexer::lex_from(source, text, start);
        let (mut parsed, _, _) = parse_items(tokens, items, |_, _| {});
        self.prefix = reusable_prefix(&parsed, text);
        // Save the tree before module-wide rewrites. A later import can
        // change the meaning of Box even in the first unchanged function.
        if self.prefix == 0 {
            finish(&mut parsed, true, true);
        }
        self.previous = Some((source, text.to_owned(), parsed.clone()));
        if self.prefix != 0 {
            finish(&mut parsed, true, true);
        }
        #[cfg(feature = "editor-timings")]
        record_parse(started);
        (parsed, false)
    }
}

fn reusable_prefix(parsed: &ParseResult, text: &str) -> usize {
    if !parsed.diagnostics.is_empty()
        || !parsed.warnings.is_empty()
        || !parsed.loop_labels.is_empty()
        || parsed.module.items.len() < 2
    {
        return 0;
    }
    // Expression bodies can extend into the next edit. Generated items,
    // grouped constants and recovery may have shared or synthetic spans.
    parsed
        .module
        .items
        .iter()
        .take_while(|item| {
            // Grouped imports share their complete semicolon-delimited span.
            if matches!(item.kind, ItemKind::Use { .. }) {
                return true;
            }
            let ItemKind::Function {
                external: false,
                body,
                ..
            } = &item.kind
            else {
                return false;
            };
            text.get(item.span.start..body.span.start)
                .is_some_and(|header| {
                    (header.starts_with("fn") || header.starts_with("pub"))
                        && !header.contains("=>")
                })
                && text.as_bytes().get(body.span.start) == Some(&b'{')
                && body.span.end == item.span.end
        })
        .count()
}

#[test]
fn suffix_edits_reapply_imports_and_keep_cold_diagnostics() {
    let mut cache = ParsedSource::default();
    let prefix = "// π\r\nfn first(x: Box<i32>) -> i32 { 1 }";
    for (id, suffix) in [
        (1, " fn last() -> i32 { 42 }"),
        (1, " use alloc::Box;"),
        (1, " use alloc::Box;"),
        (129, " use alloc::Box;"),
        (129, " fn last() -> i32 { 142 }"),
        (1, "fn last() -> i32 { 142 }"),
        (1, "fn bad("),
        (1, " fn last() -> i32 { 43 }"),
        (1, "/*"),
        (2, " fn last() -> i32 { 43 }"),
        (2, ""),
    ] {
        let text = format!("{prefix}{suffix}");
        let (parsed, hit) = cache.update(SourceId(id), &text);
        let cold = parse(SourceId(id), &text);
        assert_eq!(parsed.module, cold.module);
        assert_eq!(parsed.diagnostics, cold.diagnostics);
        assert_eq!(parsed.warnings, cold.warnings);
        assert_eq!(parsed.loop_labels, cold.loop_labels);
        if hit || suffix.contains("42") {
            assert!(cache.prefix > 0);
        }
    }
}

#[test]
fn moved_files_retain_loop_labels_recovery_and_utf8_offsets() {
    for (text, invalid) in [
        (
            "fn f() { loop outer: i in 0..3 { loop if true { continue outer; } break outer; } }",
            false,
        ),
        (r#"fn f() { "é\n{bad:q}"; }"#, true),
    ] {
        let mut cache = ParsedSource::default();
        for (i, id) in [127, 128, 128, 16384, 127].into_iter().enumerate() {
            let source = SourceId(id);
            let (parsed, hit) = cache.update(source, text);
            assert_eq!(hit, i > 0);
            assert_eq!(cache.source_id(), Some(source));
            let cold = parse(source, text);
            assert_eq!(cold.diagnostics.is_empty(), !invalid);
            if !invalid {
                assert!(cold.loop_labels.iter().any(|(_, label)| label.is_some()));
            }
            assert_eq!(parsed.module, cold.module);
            assert_eq!(parsed.diagnostics, cold.diagnostics);
            assert_eq!(parsed.loop_labels, cold.loop_labels);
        }
    }
}

#[test]
fn import_groups_and_expression_continuations_match_fresh_parses() {
    let mut cache = ParsedSource::default();
    let id = SourceId(9);
    for suffix in ["", " + 2", ";", " + 3", " +", ""] {
        let text =
            format!("use a::{{b, c}}; pub fn f() -> i32 {{ 0 }} fn g() -> i32 => {{ 1 }}{suffix}");
        let (parsed, _) = cache.update(id, &text);
        let cold = parse(id, &text);
        assert_eq!(parsed.module, cold.module);
        assert_eq!(parsed.diagnostics, cold.diagnostics);
        if cold.diagnostics.is_empty() {
            assert_eq!(cache.prefix, 3);
        }
    }
}
