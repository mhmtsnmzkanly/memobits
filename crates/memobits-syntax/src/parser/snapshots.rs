//! Isolated E3 experiments. No production cache or second grammar.
use super::*;
use crate::format::format_source;
use std::{collections::VecDeque, rc::Rc, time::Instant};

#[derive(Debug, PartialEq)]
enum Declaration {
    Import(usize),
    Item,
    Recovery,
}

struct Snapshot {
    source: SourceId,
    text: String,
    // Each significant token carries the exact preceding trivia or skipped
    // input. EOF holds the final gap. String spellings stay in the source.
    pieces: Vec<(usize, Span)>,
    events: Vec<(Span, Declaration)>,
    parsed: ParseResult,
}

impl Snapshot {
    fn new(source: SourceId, text: &str) -> Self {
        let tokens = lex(source, text);
        let mut cursor = 0;
        let pieces = tokens
            .tokens
            .iter()
            .map(|token| {
                let start = cursor;
                cursor = token.span.end;
                (start, token.span)
            })
            .collect();
        let mut events = Vec::new();
        let parsed = parse_tokens(tokens, true, true, |span, item| {
            events.push((
                span,
                match item.map(|item| &item.kind) {
                    Some(ItemKind::Use { group, .. }) => Declaration::Import(group.len()),
                    Some(_) => Declaration::Item,
                    None => Declaration::Recovery,
                },
            ));
        })
        .0;
        Self {
            source,
            text: text.into(),
            pieces,
            events,
            parsed,
        }
    }

    fn reconstruct(&self) -> String {
        let mut output = String::new();
        for &(gap, span) in &self.pieces {
            output.push_str(&self.text[gap..span.start]);
            output.push_str(&self.text[span.start..span.end]);
        }
        output
    }

    // Only a same-width decimal token inside an ordinary function can use
    // this path. All other edits fall back to the normal parser.
    fn edit(&self, text: &str) -> (ParseResult, bool) {
        let cold = || (parse(self.source, text), false);
        if self.text.len() != text.len()
            || !self.parsed.diagnostics.is_empty()
            || !self.parsed.warnings.is_empty()
            || !self.parsed.loop_labels.is_empty()
        {
            return cold();
        }
        let Some(at) = self
            .text
            .bytes()
            .zip(text.bytes())
            .position(|(a, b)| a != b)
        else {
            return cold();
        };
        let Some((_, token)) = self
            .pieces
            .iter()
            .find(|(_, s)| s.start <= at && at < s.end)
        else {
            return cold();
        };
        let Some(next) = text.get(token.start..token.end) else {
            return cold();
        };
        if !self.text[token.start..token.end]
            .bytes()
            .all(|b| b.is_ascii_digit())
            || !next.bytes().all(|b| b.is_ascii_digit())
            || self.text[token.end..] != text[token.end..]
        {
            return cold();
        }
        let Some((index, item)) = self
            .parsed
            .module
            .items
            .iter()
            .enumerate()
            .find(|(_, i)| i.span.start <= token.start && token.end <= i.span.end)
        else {
            return cold();
        };
        let ItemKind::Function { name, .. } = &item.kind else {
            return cold();
        };
        if name.contains("::")
            || !self
                .events
                .iter()
                .any(|(s, k)| *s == item.span && *k == Declaration::Item)
        {
            return cold();
        }
        // Preserve absolute byte offsets without rewriting the AST.
        let mut part = " ".repeat(item.span.start);
        part.push_str(&text[item.span.start..item.span.end]);
        let mut updated = parse(self.source, &part);
        if !updated.diagnostics.is_empty()
            || !updated.warnings.is_empty()
            || !updated.loop_labels.is_empty()
            || updated.module.items.len() != 1
            || updated.module.items[0].span != item.span
        {
            return cold();
        }
        let mut module = self.parsed.module.clone();
        module.items[index] = updated.module.items.remove(0);
        updated.module = module;
        (updated, true)
    }
}

fn compare(a: &ParseResult, b: &ParseResult) {
    assert_eq!(a.module, b.module);
    assert_eq!(a.loop_labels, b.loop_labels);
    assert_eq!(a.diagnostics, b.diagnostics);
    assert_eq!(a.warnings, b.warnings);
}

#[test]
fn lossless_declarations_and_recovery() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(check_declarations)
        .unwrap()
        .join()
        .unwrap();
}

fn check_declarations() {
    let id = SourceId(42);
    let source = "// café\r\nuse graphics::{Color as Hue, Draw};\r\nfn f(a:i32,b:i32)->i32 { var x:=a--b; x--; x } /* end */";
    let snapshot = Snapshot::new(id, source);
    assert_eq!(snapshot.events[0].1, Declaration::Import(2));
    assert_eq!(snapshot.parsed.module.items.len(), 3);
    let bad = Snapshot::new(id, "fn ( } fn good() {}");
    assert!(bad.events.iter().any(|(_, k)| *k == Declaration::Recovery));
    assert!(!bad.parsed.diagnostics.is_empty());
    let deep = format!(
        "fn f() {{ {}1{} }}",
        "(".repeat(MAX_NESTING + 1),
        ")".repeat(MAX_NESTING + 1)
    );
    for text in [
        source,
        &bad.text,
        "",
        " /* only */\r\n",
        "fn f() { §; }",
        "fn broken() { /*",
        r#"fn text() -> string { "π {f((1 + 2))}" }"#,
        r#"fn text() -> string { "outer {f({1})}" }"#,
        &deep,
    ] {
        let snapshot = Snapshot::new(id, text);
        assert_eq!(snapshot.reconstruct(), text);
        compare(&snapshot.parsed, &parse(id, text));
        if text == deep || text.contains("outer {") {
            assert!(!snapshot.parsed.diagnostics.is_empty());
        }
        if snapshot.parsed.diagnostics.is_empty() {
            let formatted = format_source(id, text).unwrap();
            assert_eq!(format_source(id, &formatted).unwrap(), formatted);
        }
    }
}

#[test]
fn decimal_edits_and_fallback_match_cold_parse() {
    let source = "use a::{b, c};\r\n// π\nfn f() -> i32 { 123 } fn g() -> i32 { 456 }";
    let snapshot = Snapshot::new(SourceId(7), source);
    for (from, to, local) in [
        ("123", "789", true),
        ("456", "123", true),
        ("123", "1", false),
        ("123", "1+2", false),
        ("123", "/*1", false),
        ("}", "(", false),
        ("π", "ü", false),
        (
            "123 } fn g() -> i32 { 456",
            "321 } fn g() -> i32 { 654",
            false,
        ),
    ] {
        let changed = source.replace(from, to);
        let (parsed, used_local) = snapshot.edit(&changed);
        assert_eq!(local, used_local, "{changed}");
        compare(&parsed, &parse(snapshot.source, &changed));
    }
}

#[test]
fn grouped_declarations_and_membership_keep_absolute_spans_after_local_edits() {
    let id = SourceId(43);
    let text = "// Δ\r\npub const { A: u32 = B, B: u32 = 123 };\r\nconst fn twice(n: u32) -> u32 { n * 2 }\r\nfn f(x: u32) -> bool { x not in 10..99 }";
    let original = Snapshot::new(id, text);
    assert!(original.parsed.diagnostics.is_empty());
    assert_eq!(original.events.len(), 3);
    assert_eq!(original.parsed.module.items.len(), 4);
    for (old, new, local) in [
        ("123", "456", false),
        ("* 2", "* 3", true),
        ("99", "77", true),
        ("99", "100", false),
        ("99", "??", false),
        ("not in", "in", false),
        ("Δ", "π", false),
    ] {
        let changed = text.replace(old, new);
        let (edited, reused) = original.edit(&changed);
        assert_eq!(local, reused, "{changed}");
        compare(&edited, &parse(id, &changed));
        let snapshot = Snapshot::new(id, &changed);
        assert_eq!(snapshot.reconstruct(), changed);
        if edited.diagnostics.is_empty() {
            let formatted = format_source(id, &changed).unwrap();
            assert_eq!(format_source(id, &formatted).unwrap(), formatted);
        }
    }
}

#[test]
fn recovery_keeps_the_following_declaration_and_uses_a_full_reparse() {
    let id = SourceId(44);
    let source = "const { A: i32 = 1, B: i32 = };\nfn good() -> i32 { 123 }";
    let broken = Snapshot::new(id, source);
    assert_eq!(broken.reconstruct(), source);
    assert!(!broken.parsed.diagnostics.is_empty());
    assert_eq!(broken.parsed.module.items.len(), 1);
    assert_eq!(
        broken.parsed.module.items[0].span.start,
        source.find("fn good").unwrap()
    );
    for changed in [source.replace("123", "234"), source.replace("= }", "= 2 }")] {
        let (parsed, reused) = broken.edit(&changed);
        assert!(!reused);
        compare(&parsed, &parse(id, &changed));
    }
}

// Workspace-local, immutable snapshots. Target, manifest, imports, host
// settings and Core selection are applied after parsing and never cached.
#[derive(Default)]
struct Cache(VecDeque<(String, Rc<Snapshot>)>);

impl Cache {
    fn lookup(
        &mut self,
        file: &str,
        source: SourceId,
        text: &str,
        cancelled: bool,
    ) -> Option<Rc<Snapshot>> {
        if cancelled {
            return None;
        }
        if let Some((_, prior)) = self
            .0
            .iter()
            .find(|(name, s)| name == file && s.source == source && s.text == text)
        {
            return Some(Rc::clone(prior));
        }
        let snapshot = Rc::new(Snapshot::new(source, text));
        self.delete(file);
        if text.len() <= 64 * 1024 {
            if self.0.len() == 8 {
                self.0.pop_front();
            }
            self.0.push_back((file.to_owned(), Rc::clone(&snapshot)));
        }
        Some(snapshot)
    }

    fn delete(&mut self, file: &str) {
        self.0.retain(|(name, _)| name != file);
    }
}

#[test]
fn snapshot_identity_invalidation_and_eviction() {
    let mut cache = Cache::default();
    let text = "fn f() {}";
    let id = SourceId(1);
    let first = cache.lookup("a", id, text, false).unwrap();
    let same = cache.lookup("a", id, text, false).unwrap();
    assert!(Rc::ptr_eq(&first, &same));
    assert!(cache.lookup("a", id, "fn broken(", true).is_none());
    assert!(Rc::ptr_eq(
        &first,
        &cache.lookup("a", id, text, false).unwrap()
    ));
    for (source, content) in [(SourceId(2), text), (id, "fn broken("), (id, text)] {
        let snapshot = cache.lookup("a", source, content, false).unwrap();
        compare(&snapshot.parsed, &parse(source, content));
        assert!(!Rc::ptr_eq(&snapshot, &first));
    }
    cache.delete("a");
    assert!(cache.0.is_empty());
    for index in 0..12 {
        cache.lookup(&index.to_string(), id, text, false);
    }
    assert_eq!(cache.0.len(), 8);
    assert_eq!(cache.0[0].0, "4");
    cache.lookup("large", id, &" ".repeat(65537), false);
    assert_eq!(cache.0.len(), 8);
}

#[test]
fn changing_target_does_not_filter_the_cached_module() {
    let mut cache = Cache::default();
    let source = SourceId(1);
    let text = "fn main() {} test fn check() { assert(true); }";
    for tests in [false, true, false] {
        let select = |mut module: Module| {
            if !tests {
                module
                    .items
                    .retain(|item| !matches!(item.kind, ItemKind::Function { test: true, .. }));
            }
            module
        };
        let snapshot = cache.lookup("main", source, text, false).unwrap();
        assert_eq!(
            select(snapshot.parsed.module.clone()),
            select(parse(source, text).module)
        );
        assert_eq!(snapshot.parsed.module.items.len(), 2);
    }
}

#[test]
fn measure_snapshot_paths() {
    let Ok(mode) = std::env::var("MEMOBITS_SYNTAX_PROBE") else {
        return;
    };
    let source = (0..300)
        .map(|n| format!("// π {n}\r\nfn f{n}() -> i32 {{ 123 }}\r\n"))
        .collect::<String>();
    let changed = source.replace("f150() -> i32 { 123", "f150() -> i32 { 987");
    let id = SourceId(3);
    let mut cache = Cache::default();
    let original =
        matches!(mode.as_str(), "local" | "fallback").then(|| Snapshot::new(id, &source));
    let changed = if matches!(mode.as_str(), "cold-wide" | "fallback") {
        changed.replace("987", "9876")
    } else {
        changed
    };
    if mode == "retained" || mode == "trees" {
        // Keep many distinct modules alive so RSS rises above harness overhead.
        let mut snapshots = Vec::new();
        let mut trees = Vec::new();
        for i in 0..32 {
            let text = format!("// module {i}\n{source}");
            if mode == "retained" {
                snapshots.push(Snapshot::new(id, &text));
            } else {
                trees.push((parse(id, &text), text));
            }
        }
        std::hint::black_box((&snapshots, &trees));
        println!("{mode} modules=32 functions=9600");
        return;
    }
    let mut times = Vec::new();
    for i in 0..105 {
        let start = Instant::now();
        match mode.as_str() {
            "cold" | "cold-wide" => {
                std::hint::black_box(parse(id, &changed));
            }
            "events" => {
                std::hint::black_box(Snapshot::new(id, &changed));
            }
            "local" | "fallback" => {
                let (updated, local) = original.as_ref().unwrap().edit(&changed);
                assert_eq!(local, mode == "local");
                std::hint::black_box(updated);
            }
            "cached" => {
                let snapshot = cache.lookup("main", id, &changed, false).unwrap();
                // The resolver mutates a per-request module after parsing.
                std::hint::black_box(snapshot.parsed.module.clone());
            }
            _ => panic!("unknown mode"),
        }
        if i >= 5 {
            times.push(start.elapsed().as_nanos())
        }
    }
    println!("{mode} samples_ns={times:?}");
    times.sort_unstable();
    println!("{mode} p50={} p95={} ns", times[49], times[94]);
}

#[test]
fn complete_source_shortcuts_match_full_type_resolution() {
    for text in [
        include_str!("../../../../examples/topics/numeric/src/main.mb"),
        include_str!("../../../../examples/apps/stock-ledger/src/main.mb"),
        include_str!("../../../../examples/guide/src/collections.mb"),
        include_str!("../../../../examples/guide/src/generics.mb"),
    ] {
        let id = SourceId(9);
        let (parsed, tokens) = parse_with_tokens(id, text);
        let (full, _, original) = parse_tokens(lex(id, text), true, true, |_, _| {});
        compare(&parsed, &full);
        assert_eq!(tokens, original);
    }
}
