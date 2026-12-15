//! Front-end robustness: malformed source and manifests must produce
//! diagnostics, never an internal compiler error (panic).
//!
//! Every `examples/**/*.mb` file is truncated and mutated deterministically,
//! then fed through lexing, parsing, formatting, standalone checking and
//! lowering. Mutations of a few example projects also run through package
//! loading, resolution, type checking, diagnostic lowering and ownership
//! checking with in-memory source overrides, as the CLI and LSP do.
//!
//! `MB_ROBUSTNESS_SCALE` (default 1) multiplies the number of mutations for
//! longer local exploration runs; the default stays fast enough for CI.

use memobits_diagnostics::SourceId;
use memobits_project::{Manifest, PackageGraph, Project};
use memobits_resolve::{resolve_packages_with_source_overrides, Target};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, Once};

thread_local! {
    /// Set while a mutated input runs, so expected panics stay silent.
    static EXPECTING_PANIC: Cell<bool> = const { Cell::new(false) };
    /// Source location of the last expected panic on this thread.
    static PANIC_LOCATION: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

/// Stack size of the worker thread, matching the CLI's compiler thread
/// (`COMPILER_STACK_SIZE` in memobits-cli); test threads default to 2 MiB.
const STACK_SIZE: usize = 256 << 20;

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn scale() -> usize {
    std::env::var("MB_ROBUSTNESS_SCALE")
        .ok()
        .and_then(|value| value.parse().ok())
        .filter(|value| *value > 0)
        .unwrap_or(1)
}

fn collect_files(directory: &Path, extension: &str, output: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    let mut entries = entries.filter_map(Result::ok).collect::<Vec<_>>();
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let path = entry.path();
        if path.is_dir() {
            collect_files(&path, extension, output);
        } else if path.extension().is_some_and(|found| found == extension) {
            output.push(path);
        }
    }
}

/// A small deterministic generator (SplitMix64), so failures reproduce.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next() % bound as u64) as usize
        }
    }
}

fn floor_boundary(text: &str, mut index: usize) -> usize {
    index = index.min(text.len());
    while !text.is_char_boundary(index) {
        index -= 1;
    }
    index
}

const FRAGMENTS: &[&str] = &[
    "(",
    ")",
    "{",
    "}",
    "[",
    "]",
    "<",
    ">",
    ";",
    ",",
    ":",
    "::",
    ":=",
    "=",
    ".",
    "..",
    "..=",
    "?",
    "&",
    "|",
    "=>",
    "->",
    "\"",
    "'",
    "`",
    "#",
    "fn",
    "let",
    "var",
    "type",
    "use",
    "pub",
    "match",
    "if",
    "else",
    "loop",
    "for",
    "in",
    "try",
    "return",
    "break",
    "continue",
    "extend",
    "of",
    "interface",
    "where",
    "const",
    "test",
    "self",
    "Self",
    "Box",
    "List",
    "0",
    "-1",
    "1e999",
    "0xFFFF_FFFF_FFFF_FFFF_FF",
    "'\\u{110000}'",
    "\"{\"",
    "\"\\{x}\"",
    "_",
    "@",
    "\\",
    "é",
    "\0",
];

/// Deterministic truncations and local edits of `text`.
fn mutations(text: &str, seed: u64, count: usize) -> Vec<String> {
    let mut rng = Rng(seed);
    let mut output = Vec::new();
    let len = text.len();
    // Prefixes at evenly spaced cut points.
    for k in 1..=count {
        let cut = floor_boundary(text, len * k / (count + 1));
        output.push(text[..cut].to_owned());
    }
    if len == 0 {
        return output;
    }
    let tokens = memobits_syntax::lex(SourceId(0), text).tokens;
    for _ in 0..count {
        // Remove a short byte range.
        let start = floor_boundary(text, rng.below(len));
        let end = floor_boundary(text, start + 1 + rng.below(12));
        output.push(format!("{}{}", &text[..start], &text[end..]));
        // Insert a fragment.
        let at = floor_boundary(text, rng.below(len));
        let fragment = FRAGMENTS[rng.below(FRAGMENTS.len())];
        output.push(format!("{}{}{}", &text[..at], fragment, &text[at..]));
        // Token-level edits: delete, duplicate, or replace one token.
        if tokens.len() > 1 {
            let token = &tokens[rng.below(tokens.len() - 1)];
            let (start, end) = (token.span.start.min(len), token.span.end.min(len));
            if text.is_char_boundary(start) && text.is_char_boundary(end) && start <= end {
                let piece = &text[start..end];
                output.push(format!("{}{}", &text[..start], &text[end..]));
                output.push(format!("{}{piece}{}", &text[..end], &text[end..]));
                let fragment = FRAGMENTS[rng.below(FRAGMENTS.len())];
                output.push(format!("{}{fragment}{}", &text[..start], &text[end..]));
            }
        }
    }
    output
}

fn quiet_panics() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let default = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if let Some(location) = info.location() {
                PANIC_LOCATION.with(|slot| *slot.borrow_mut() = location.to_string());
            }
            if !EXPECTING_PANIC.with(Cell::get)
                || std::env::var_os("MB_ROBUSTNESS_VERBOSE").is_some()
            {
                default(info);
            }
        }));
    });
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|text| (*text).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "non-string panic payload".into())
}

#[derive(Default)]
struct Failures(Mutex<Vec<(String, String, String)>>);

impl Failures {
    fn run(&self, label: &str, input: &str, action: impl FnOnce()) {
        // With a dump directory, keep the running input on disk so a hang can
        // be reproduced after the process is stopped.
        if let Some(directory) = std::env::var_os("MB_ROBUSTNESS_DUMP") {
            let directory = PathBuf::from(directory);
            std::fs::create_dir_all(&directory).unwrap();
            let name = format!("current-{:?}.txt", std::thread::current().id());
            std::fs::write(directory.join(name), format!("// {label}\n{input}")).unwrap();
        }
        let started = std::time::Instant::now();
        EXPECTING_PANIC.with(|flag| flag.set(true));
        let result = catch_unwind(AssertUnwindSafe(action));
        EXPECTING_PANIC.with(|flag| flag.set(false));
        if started.elapsed() > std::time::Duration::from_secs(10) {
            eprintln!(
                "slow input ({label}, {} bytes): {:?}",
                input.len(),
                started.elapsed()
            );
        }
        if let Err(payload) = result {
            self.0.lock().unwrap().push((
                label.to_owned(),
                format!(
                    "{} at {}",
                    panic_message(payload.as_ref()),
                    PANIC_LOCATION.with(|slot| slot.borrow().clone())
                ),
                input.to_owned(),
            ));
        }
    }

    fn assert_none(self) {
        let failures = self.0.into_inner().unwrap();
        if let Some(directory) = std::env::var_os("MB_ROBUSTNESS_DUMP") {
            let directory = PathBuf::from(directory);
            std::fs::create_dir_all(&directory).unwrap();
            for (index, (label, message, input)) in failures.iter().enumerate() {
                std::fs::write(
                    directory.join(format!("{index:04}.txt")),
                    format!("// {label}\n// {message}\n{input}"),
                )
                .unwrap();
            }
        }
        let mut summary = String::new();
        let mut messages = BTreeMap::<&str, usize>::new();
        for (_, message, _) in &failures {
            *messages.entry(message).or_default() += 1;
        }
        for (message, count) in &messages {
            summary.push_str(&format!("  {count} x {message}\n"));
        }
        if let Some((label, message, input)) = failures.iter().min_by_key(|f| f.2.len()) {
            summary.push_str(&format!(
                "smallest failing input ({label}: {message}):\n{input}\n"
            ));
        }
        assert!(failures.is_empty(), "{} panics:\n{summary}", failures.len());
    }
}

/// Run `body` on a thread with the CLI compiler thread's stack size.
fn with_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// Formatting dominates the run time of the unoptimized test build, so only
/// smaller inputs are formatted; truncated and mutated parse failures of the
/// larger files still go through the parser and checker.
const FORMAT_LIMIT: usize = 8 * 1024;

fn standalone_front_end(text: &str) {
    if text.len() <= FORMAT_LIMIT {
        let _ = memobits_syntax::format::format_source(SourceId(1), text);
    }
    let parsed = memobits_syntax::parse(SourceId(1), text);
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let mut module = parsed.module;
    if !memobits_resolve::fold_standalone_constants(&mut module).is_empty() {
        return;
    }
    let _ = memobits_analysis::check_control_flow(&module);
    if !memobits_analysis::check_types(&module).is_empty() {
        return;
    }
    if let Ok(program) = memobits_analysis::lower_module(&module, "fuzz", &["main".into()]) {
        let _ = memobits_ownership::check_ownership(&program);
    }
}

/// Mutate every `shards`-th example source file, starting at `shard`. The
/// corpus is split over several tests so the harness runs them in parallel.
fn mutated_example_sources(shard: usize) {
    quiet_panics();
    with_stack(move || {
        let mut files = Vec::new();
        collect_files(&workspace_root().join("examples"), "mb", &mut files);
        assert!(files.len() > 50, "examples were not found");
        let count = 2 * scale();
        let failures = Failures::default();
        for (index, path) in files.iter().enumerate().skip(shard).step_by(SOURCE_SHARDS) {
            let text = std::fs::read_to_string(path).unwrap();
            for mutated in mutations(&text, index as u64, count) {
                failures.run(&path.display().to_string(), &mutated, || {
                    standalone_front_end(&mutated)
                });
            }
        }
        failures.assert_none();
    });
}

const SOURCE_SHARDS: usize = 4;

#[test]
fn mutated_example_sources_do_not_panic_0() {
    mutated_example_sources(0);
}

#[test]
fn mutated_example_sources_do_not_panic_1() {
    mutated_example_sources(1);
}

#[test]
fn mutated_example_sources_do_not_panic_2() {
    mutated_example_sources(2);
}

#[test]
fn mutated_example_sources_do_not_panic_3() {
    mutated_example_sources(3);
}

/// Resolve and analyze a project with one module replaced in memory, as
/// `mb check` and the language server do.
fn project_front_end(project: &Path, overrides: BTreeMap<PathBuf, String>) {
    let Ok(project) = Project::load(project, None) else {
        return;
    };
    let Ok(graph) = PackageGraph::load_with_source_overrides(project, overrides.clone()) else {
        return;
    };
    let compilation = graph.compilation();
    for target in [Target::Application, Target::Test] {
        let resolution = resolve_packages_with_source_overrides(&compilation, target, &overrides);
        if !resolution.diagnostics.is_empty() {
            continue;
        }
        let _ = memobits_analysis::check_resolved_types(&compilation.project, &resolution);
        let _ = memobits_analysis::lower_resolved_for_check(
            &compilation.project,
            &resolution,
            memobits_ownership::check_ownership,
        );
    }
}

#[test]
fn mutated_example_projects_do_not_panic() {
    quiet_panics();
    with_stack(|| {
        let root = workspace_root().join("examples");
        let mut projects = vec![
            root.join("topics/module-imports"),
            root.join("topics/generics-operators"),
            root.join("topics/enums"),
            root.join("apps/ini-config"),
        ];
        if scale() > 1 {
            let mut manifests = Vec::new();
            collect_files(&root, "toml", &mut manifests);
            projects = manifests
                .into_iter()
                .filter(|path| path.file_name().is_some_and(|name| name == "project.toml"))
                .filter_map(|path| path.parent().map(Path::to_path_buf))
                .collect();
        }
        let count = 2 * scale();
        let failures = Failures::default();
        for project in projects
            .iter()
            .filter(|path| path.join("project.toml").exists())
        {
            let Ok(loaded) = Project::load(project, None) else {
                continue;
            };
            for (index, module) in loaded.modules.iter().enumerate() {
                let text = std::fs::read_to_string(&module.path).unwrap();
                for mutated in mutations(&text, 1000 + index as u64, count) {
                    let overrides = BTreeMap::from([(module.path.clone(), mutated.clone())]);
                    failures.run(&module.path.display().to_string(), &mutated, || {
                        project_front_end(project, overrides)
                    });
                }
            }
        }
        failures.assert_none();
    });
}

#[test]
fn malformed_manifests_do_not_panic() {
    quiet_panics();
    let mut files = Vec::new();
    collect_files(&workspace_root().join("examples"), "toml", &mut files);
    let mut inputs = vec![
        String::new(),
        "[package]".into(),
        "[package]\nname = \"\"\nversion = \"\"\n".into(),
        "[package]\nname = \"a\"\n[host.cli]\nentry = \"::\"\n".into(),
        "[package]\nname = \"a\"\n[host.cli]\nentry = \"main::main\"\nstack_size = -1\n".into(),
        "[package]\nname = \"a\"\n[host.cli]\nstack_size = 9223372036854775807\n".into(),
        "[package]\nname = \"a\"\n[host.cli]\nallocator='fixed'\nfixed_heap_pages = 0\n".into(),
        "[package]\nname = \"a\"\n[host]\nprofile = \"cli\"\n[[host.imports]]\n".into(),
        "[package]\nname = \"a\"\n[dependencies.x]\ntype = \"binary\"\n".into(),
        "[package]\nname = \"a\"\n[exports]\n\"\" = \"\"\n".into(),
    ];
    for (index, path) in files.iter().enumerate() {
        let text = std::fs::read_to_string(path).unwrap();
        inputs.push(text.clone());
        inputs.extend(mutations(&text, 5000 + index as u64, 2 * scale()));
    }
    let failures = Failures::default();
    for input in &inputs {
        failures.run("project.toml", input, || {
            let _ = Manifest::parse(input);
        });
    }
    failures.assert_none();
}

/// Input just inside `memobits_syntax::MAX_NESTING` must pass every
/// recursive stage on the CLI's stack, including in unoptimized builds.
#[test]
fn near_limit_nesting_passes_every_stage() {
    with_stack(|| {
        let depth = memobits_syntax::MAX_NESTING - 8;
        for source in [
            format!(
                "fn main() -> i32 {{ {}1{} }}",
                "(".repeat(depth),
                ")".repeat(depth)
            ),
            format!(
                "fn main() -> i32 {{ {}1{} }}",
                "{ ".repeat(depth),
                " }".repeat(depth)
            ),
            format!("fn main() -> i32 {{ {}1 }}", "-".repeat(depth)),
            format!("fn main() -> i32 {{ 1{} }}", " + 1".repeat(depth)),
            format!(
                "fn main() -> i32 {{ {}0{} }}",
                "if false { 1 } else { ".repeat(depth / 2),
                " }".repeat(depth / 2)
            ),
        ] {
            let parsed = memobits_syntax::parse(SourceId(1), &source);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let program = memobits_analysis::lower_module(&parsed.module, "deep", &["main".into()])
                .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}"));
            assert!(memobits_ownership::check_ownership(&program).is_empty());
            let formatted = memobits_syntax::format::format_source(SourceId(1), &source)
                .unwrap_or_else(|error| panic!("{error:?}"));
            assert!(memobits_syntax::parse(SourceId(1), &formatted)
                .diagnostics
                .is_empty());
        }
    });
}
