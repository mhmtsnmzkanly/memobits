# CLI modernization: baseline and migration rules

Baseline source: main at 247f320b73ff0029d18d6ba0be5805c55509521f.
The modernization branch temporarily builds on CI PR #2 (f59f2617e39dadcb357c1bc5d05b933b55860e13), which is not merged yet. Integrate the approved CI baseline before the final modernization PR.

## WP-01 — baseline inventory

- CLI sources: main.rs (1,441 lines), component.rs (376), component/outcome.rs (351).
- tests/: 54 Rust test files, 1,506,472 bytes. tests/cli.rs alone accounts for 530,057 bytes.
- main.rs includes a manually maintained HELP constant, string-based dispatch and argument parsing, compiler/runtime orchestration, output formatting, diagnostic rendering and filesystem operations.
- run() contains 430 lines; main() separately dispatches fmt and test. Command families share flags but parse them independently.
- Sampled tests show repeated temporary-directory fixtures and process launch helpers, embedded raw Memobits programs, formatted dynamic programs and manifest strings.
- Examples/documented tests already demonstrate the usefulness of real source files. Numeric and stress tests also generate data programmatically, so not every fixture is a literal.

### Behavior to preserve

All existing command names and valid argument combinations, PE diagnostic codes (including PE004), stdout/stderr routing, exit statuses, warning ordering, fuel validation, atomic artifact replacement, test filtering, source/artifact execution, and both CLI feature configurations. Preserve OsString/PathBuf handling; do not introduce lossy path conversion. Keep compiler diagnostics and guest output distinct from CLI presentation. Preserve default plain output for existing automation, and make new styles/progress machine-safe and optional. Do not standardize displayed Windows paths in this branch.

### CI baseline

The first Windows run (46203075879) failed five tests in the cli integration binary: expected forward slash source locations while actual Windows paths used backslashes. 295 passed in that test binary. This is a known baseline failure, not permission to suppress tests. The new full matrix (46203898618) was still running when this inventory was recorded. No final cross-platform baseline is claimed.

## WP-02 onward

1. Extract static source fixtures into tests/fixtures/<suite>/<case>.mb using include_str!. Preserve exact bytes including trailing newlines and deliberately invalid input; do not autoformat fixtures.
2. Preserve short meaningful literals next to assertions. Externalize substantial manifests, output samples, and help prose; use include_bytes! for exact byte snapshots when needed. Keep dynamic fixture templates separately where practical, with explicit validated substitution; do not silently alter escaping, generated values, or diagnostic spans.
3. Move shared temporary-directory, project and CLI execution helpers into tests/common/ incrementally. Keep unique temporary directories and cleanup, and preserve test isolation.
4. Split command modules and shared argument types; migrate to clap with explicit compatibility tests for parser behavior, error mapping, help and feature gates.
5. Introduce typed errors and structured reports; separate compiler/runtime coordination from presentation. Add opt-in color/progress/JSON and completions without changing existing output contracts.
6. Run targeted integration tests for each migration, Fast CI for each small commit, and Full CI at architectural checkpoints. Release CI is required for final validation; record known baseline failures separately. Defer path normalization to its own branch after modernization.

Do not add dependencies or empty abstraction modules just to match a proposed directory tree. Keep implementation and documentation in English.
