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

## WP-02q.18 — architectural checkpoint

Verified on 2026-11-29 at 262d41106c119cfdbd05465272ec3aef6e4533a4.

- Test migration: 761 tracked .mb fixtures, 74 Rust test files; the original cli.rs is now a 62-line module registry with 19 test modules and one support module. The 302 test declarations and 574 include references were audited at 23d07d5. Feature gates mean fewer tests execute in each configuration.
- Full CI run 46219727919 passed all nine validation stages on Linux, Windows and macOS. Fast CI run 46219724260 passed. Windows baseline failures were resolved with test-only diagnostic path comparisons, LF checkout attributes for .mb sources and an 8 MiB native stack reservation for the MSVC mb executable. Displayed diagnostic paths and guest Wasm stack settings were not changed.
- Production architecture remains largely at the baseline: main.rs (1,441 lines excluding terminal newline) and the existing component modules. The command dispatcher, hand-written argument parsing, compilation, formatting, error rendering and output remain coupled. No clap migration, typed CLI error model, structured output or completion support has been implemented.
- Shared helpers inside cli_cases/support.rs serve the cli test target only. Other integration targets still maintain independent fixtures; tests/common does not exist. Large operator and component test modules remain, but further fixture splitting is lower priority than production architecture.
- Full CI Clippy succeeded with non-fatal CLI test warnings: redundant replacement, unused constant, excessive float precision, single-element loops and manual divisibility checks. Remove only demonstrably redundant code in this checkpoint; avoid changing numeric test intent or minimum toolchain requirements without review.
- PR #3 remains open and includes the unmerged CI baseline PR #2. Do not merge while the parallel feature branch is being developed without coordinating integration. Release CI has not been verified. A successful Full CI is not evidence that the whole original modernization plan is complete.

### Remaining implementation sequence

1. WP-03a: extract the fmt command and its outcome into a focused module, preserving stdout/stderr and help behavior.
2. WP-03b: separate test command, run/exec and project/standalone command orchestration in small, independently validated moves.
3. WP-03c: consolidate shared parsing and add compatibility tests for duplicate/missing flags, command-specific help, exit codes and OS-native paths. Evaluate clap migration against those tests before introducing dependencies.
4. WP-04: extract typed errors and structured reports; introduce opt-in presentation features only with explicit compatibility coverage.
5. WP-05: consolidate duplicated test helpers incrementally, run Full and Release CI, and coordinate final integration.

Keep CLI production changes and test changes in separate small commits where practical. No new output format or dependency is authorized by this audit alone.

## WP-03c.6 — parser architecture decision (2026-11-29)

Decision: retain the shared hand-written parser for production during this modernization. Defer Clap adoption rather than add a compatibility shim and a second grammar without measured benefit. Reconsider when a concrete completion/help requirement justifies it or a prototype meets the compatibility gates.

Evidence:
- WP-03c.1 and .2 centralized project/fuel, help, duplicate flags and option values in args.rs. Fast and Full CI passed at 83128aa9108e4648bfa873537a68b5800f36ba8c.
- WP-03c.3 added seven integration tests at f99e75a518b407665503175023d5fb38184a61a4. Fast CI 46286425799 passed; Full CI 46286430457 passed on Linux and Windows but failed on macOS in both feature configurations because APFS rejected the deliberately invalid UTF-8 output filename (PE001, os error 92). The integration test now uses invalid UTF-8 on Linux and a Unicode filename with spaces elsewhere. The Unix parser unit test still verifies unmodified non-UTF-8 OsString values without filesystem I/O. Revalidation is required.
- Isolated research/cli-clap-prototype at edbd492341f7fc92cac1b0923ee3f887094f46be, Clap 4.6.10. Probe CI 46287181376 succeeded in all six OS/feature combinations. Every job reported 24 matching parse outcome classes and six differences out of 30. Passing the probe means it measured differences, not that migration succeeded.

| Argument array (excluding mb) | Existing parser | Clap prototype |
| --- | --- | --- |
| --help extra | UsageError | Help |
| build --help extra | UsageError | Help |
| project --project=project.toml | UsageError | Accepted |
| project --project "" | UsageError | Accepted |
| syntax src/app.mb --help | UsageError | Help |
| test one two | UsageError | Accepted |

Limits: the probe compares outcome classes only, not byte-exact stdout/stderr, typed values, runtime side effects or exhaustive argument permutations. No binary-size/build-time comparison or production lockfile was generated. The prototype's separate workspace and workflow must not be merged into the modernization branch as a production dependency. Existing diagnostics, help, feature gating and native paths remain the compatibility contract.

Next: after the corrected Full CI passes, close WP-03c and begin WP-04a with a small typed CLI error boundary. Keep PE codes, rendering, output streams and exit status unchanged. No new presentation modes or dependencies in that first step. PR #2 remains an integration dependency; do not merge PR #3 until coordinated review.
