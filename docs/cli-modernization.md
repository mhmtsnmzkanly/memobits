# CLI modernization: baseline and migration rules

> **Historical work log.** WP-01 through WP-05 are closed. The PR, CI and
> validation notes below record the migration sequence and are not the current
> CLI status. Use [the CLI reference](../crates/memobits-cli/README.md) and
> [roadmap](roadmap.md) for current behavior.

Baseline source: main at 247f320b73ff0029d18d6ba0be5805c55509521f. The modernization work has since landed on main; the branch and PR state below is preserved as historical migration context.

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

## WP-04a — typed CLI errors (2026-11-29)

WP-03c closure: corrected Full CI 46287778455 passed on all three platforms at a2306441beddf21c4e211524d7d837bfaf310861.

WP-04a.1–.6 implemented a shared CliResult<T> for the CLI command boundaries, with usage, file, project, temporary output, runtime, export, source diagnostic and formatter variants. Runtime errors retain the original RunError; source diagnostics retain Diagnostic objects and only the referenced source files. Project and filesystem errors retain their classification and formatted detail, not the underlying error objects. The temporary Rendered variant and From<CliError> for String bridge were removed. The component module's two private String-returning helpers still feed its structured ComponentError at the command boundary. No new dependencies, public output formats or changes to other crates were introduced.

Static review at 01402d851223cddb8b2f7ac90d5f26cd50a81eaa:
- All public CLI command entry points return CliResult. The test command's per-test guest failure remains a report outcome, not a CLI usage error. fmt --check differences likewise remain an unsuccessful outcome, and per-file failures accumulate in input order.
- Existing PE/RE code mappings, diagnostic ordering, source fallback and path presentation were retained by the implementation. Warnings continue to print before subsequent command errors. fmt prints its stdout report before rendering accumulated errors to stderr. Runtime source-location rendering continues using the same renderer.
- No remaining automatic conversion from CliError to String or legacy Rendered variant. Existing private component helpers are not a command-boundary bypass.
- 24 CLI binary unit test declarations across args, errors, standalone, formatting and project_commands (10 + 9 + 2 + 2 + 1). Fast CI 46302730651 passed, but its quick test selection does not execute these binary unit tests or the complete CLI integration suite. Full CI is required before claiming compatibility across configurations.
- Compared with the WP-03 checkpoint, the changes touch only 11 CLI source files (including new errors.rs). No Cargo manifest, lockfile, runtime crate or compiler crate edits. This checkpoint adds only documentation.

Validation: advance the existing PR #3 branch by fast-forward from the validated WP-03 commit to the WP-04a checkpoint so its ready-for-review PR triggers Full CI on Linux, Windows and macOS, with and without default features. Do not merge into main. The independent PR #2 remains open. Full and Release CI have not yet been verified for this checkpoint. Next: resolve any Full CI failure; after WP-04a validation, proceed to WP-04b structured command reports without changing default output or introducing an unsolicited new format.

## WP-04b — structured command outcomes

WP-04b.1–.3: all command entry points now return CliResult<CommandOutcome>. The shared process boundary emits the stdout report, then the ordered typed errors, and maps the outcome to the exit status. Warnings and guest output still stream at their original execution points. Fast CI 46464223478 and Full CI 46464244356 passed at a6545f3814cb4410229f5294ec567412625ab7b5 on Linux, Windows and macOS, with both CLI feature configurations covered by Full CI.

WP-04b.4: separate test execution from report rendering. TestReport retains the ordered test names, original runtime failures, and filtered count until conversion to CommandOutcome. The existing plain report and failure status remain the compatibility contract; guest failures stay on stdout, while compilation, usage and artifact errors remain typed CLI errors. This step intentionally does not introduce a public output format, change warning timing, or modify the runtime crate. The new report tests cover zero and one test, mixed outcomes, source locations and non-checked runtime failures. Validation is pending for this step.

Next: apply the same structured-report separation to formatter results, then review the remaining output boundary before introducing any optional presentation modes.

WP-04b.5: FormatReport retains ordered per-file results before rendering. Read, syntax and internal failures do not increment the changed or unchanged counts; failed writes increment the changed count but produce no per-file stdout line, preserving the legacy summary. Check-mode differences remain unsuccessful without a CLI error. Error rendering, write behavior and the default plain output are unchanged. Five report tests cover empty reports, unchanged files, check-mode differences, successful writes and mixed failures. Validation is pending. The previous WP-04b.4 Fast CI 46844912767 passed; its Full CI 46844921911 is still running at the time of preparation.

Next: validate both reports on the modernization PR, then audit the remaining output boundary before adding optional presentation modes.

## WP-04b.6 — output boundary audit (2026-12-02)

Static audit of the formatter preparation branch at c06177b24250fb3ea2b7fab9cded693ec39595ad. WP-04b.4 Full CI 46844921911 and corrected WP-04b.5 Fast CI 46845490270 are still running. The initial formatter Fast CI 46845171606 failed only at the formatting step; its reported rustfmt difference was corrected in c06177b. Do not treat this audit as completed cross-platform validation.

Findings:
- Every command entry point returns CliResult<CommandOutcome>. main.rs is the sole final report/error emitter. Help and ordinary command reports use the same success path; usage and compilation failures retain CliError.
- TestReport and FormatReport separate execution from plain report rendering, but convert to a String-backed CommandOutcome inside the command. The structured data is no longer available to a downstream renderer. The formatter currently keeps names and line counts for successfully changed files only; unchanged entries have no names, and failed writes retain the error but not the line counts. Do not promise complete machine-readable per-file records yet.
- CommandOutcome exposes stdout, errors and ok to sibling modules. The formatter can set ok directly. A future change should enforce the invariant that recorded CLI errors imply failure, while still permitting unsuccessful reports without CLI errors.
- Immediate diagnostics bypass the final report: diagnostics.rs::print_warnings is called by compiler.rs, execution.rs and project_commands.rs; standalone.rs also emits parser warnings directly. Moving these to a late buffer would change warning timing and can change their ordering relative to guest output. Preserve their text and non-failing semantics.
- Guest console output is not a CLI report. The Wasmi, Wasmtime core and Wasmtime component host implementations write directly to process stdout (memobits-runtime/src/lib.rs, wasmtime_engine.rs and component_engine.rs). Do not redirect, capture or reclassify guest output in this CLI-only work package. A JSON stream on the same stdout could therefore be invalid even if the CLI report itself is serialized correctly.
- The help text and the project, build, check and execution summaries are still strings. This is not a defect in the current plain-output contract, but limits later presentation extensibility.

Recommended next increments (proposed, not implemented):
1. WP-04c.1: centralize final plain-output presentation behind a testable boundary and protect CommandOutcome invariants; keep existing print timing, PE/RE text, status codes and feature gates.
2. WP-04c.2: add compatibility coverage for warning-before-error, warnings on success, guest-output-before-report, formatter mixed outcomes, and both test failure and fatal command error paths. Reuse existing integration coverage in check_cli.rs, host_capability_cli.rs, s5_fmt.rs and test_command.rs; identify missing cases before adding tests.
3. Decide whether structured payloads must survive to the presentation boundary. Define complete field semantics before implementing any machine-readable format. Require an explicit guest-output stream policy and compatibility tests; defer changes to runtime crates and new public options until approved.

No production code, public options, dependencies or runtime behavior are changed by this audit. Integrate WP-04b.5 only after its Fast CI and the preceding Full CI pass, then require Full CI for the integrated checkpoint. Release CI and coordinated PR #2 / PR #3 integration remain outstanding.

## WP-04c.1 — final plain presentation boundary

WP-04b.4 Full CI 46844921911 passed on all three platforms. The corrected formatter Fast CI 46845490270 and audit Fast CI 46845684950 passed. The modernization branch was advanced to eae6d06; its integrated Full CI is required before closing WP-04b.

WP-04c.1 preparation: presentation.rs owns final stdout/stderr emission and exit-status propagation, with injectable output callbacks for tests. CommandOutcome fields are private; callers use read-only accessors and record_error, which always marks the outcome unsuccessful. FormatReport builds its plain text and ordered errors before constructing the outcome; test and formatter report semantics remain unchanged. Immediate warnings and guest console output intentionally retain their existing execution points. Three presentation tests cover report-before-error ordering, reports without CLI errors, and fatal errors. No new format, dependency, CLI option or runtime change is introduced. CI validation is pending.

## WP-04c.2 — output compatibility coverage

The first WP-04c.1 Fast CI 46847257033 failed rustfmt on two formatter report expressions; 7a05833 applies the exact reported formatting. Its validation is pending.

The existing CLI integration tests already verify guest output before a successful result, source/artifact report equivalence, test failure on stdout, fatal compilation errors on stderr, and formatter check-mode file preservation. Added regressions for guest output surviving a subsequent runtime trap without a result line, mixed formatter results with ordered stdout and stderr and no writes, and stricter empty-filter and usage-error stream assertions. Tests reuse existing fixtures; no production behavior changed.

Warning compatibility remains an explicit coverage gap: memobits-syntax/src/lib.rs::warn documents that the migration warning producers MW001–MW003 were removed, and the current warning channel has no producer. Do not reintroduce deprecated syntax merely to manufacture an integration test. Add synthetic warning-boundary coverage when that boundary is refactored or a real warning producer exists. Cross-stream temporal ordering cannot be inferred from separately captured stdout and stderr buffers.

Validate WP-04c.1 and the WP-04b integrated checkpoint before integrating this preparation branch. Full CI must exercise the added integration coverage in both feature configurations.

## WP-04c.3 — retain structured command reports until presentation

WP-04b integrated Full CI 46847145862 passed all three platforms. WP-04c.1 corrected Fast CI 46848658486 and WP-04c.2 Fast CI 46848859130 passed. Their commits were integrated into the modernization branch, then efb5671 corrected stale stdout references in formatter unit tests that the Fast CI selection does not compile. Full CI is required for the corrected checkpoint.

A new internal CommandReport enum carries plain outcomes, TestReport and FormatReport across dispatch. Test and formatting commands no longer call into_outcome; presentation::render chooses the existing plain renderer at the final boundary. The prior CommandOutcome remains the rendered text, ordered typed errors and exit status. Two new unit tests exercise rendering of structured payloads at that boundary. The structured formatter model still lacks names for unchanged entries and full failed-write details; other commands remain plain text. This change is not a JSON schema or an authorization for new output options. Immediate diagnostics and guest output remain untouched. Validation is pending. Next: validate this checkpoint and audit the remaining static text / shared helper work before WP-05.

## WP-04 closeout / WP-05.1 — shared CLI integration fixtures

WP-04c.1–.2 corrected Full CI 46852544026 passed all three platforms at efb5671. WP-04c.3 Fast CI 46852674547 passed at 401043e; that commit was advanced to the modernization branch for its final Full CI. WP-04 implementation is complete, but final validation remains pending. Optional JSON, color and progress modes remain deferred: immediate warnings and guest output need a defined stream policy, and some report payloads are incomplete. No new public options have been added.

WP-05.1 introduces tests/common/mod.rs, a minimal reusable temporary directory, file-writing and subprocess helper. check_cli, host_capability_cli and test_command use it with their original directory prefixes and manifest/source setup. Existing test cases, assertions and fixtures remain unchanged. Directory cleanup uses Drop, including on unwind; file writes accept text or bytes and preserve the input. The helper is compiled separately into each integration test target. No new dependency or production code change is introduced. The CLI cases support module and other fixture families remain separate for incremental migration.

Validation pending for WP-05.1. Next: migrate the cli_cases fixture to the common helper, then sample the remaining integration test targets for compatible helpers; avoid flattening distinct fixture semantics or weakening assertions. Final Full and Release CI and coordinated integration are still required.

## WP-05.2 — share the CLI cases fixture

WP-05.1 Fast CI 46858329838 passed at 54a4e66. WP-04c.3 final Full CI 46858185297 is still required before integrating the helper changes.

The cli integration target now imports tests/common/mod.rs. cli_cases/support.rs re-exports the shared Fixture and retains its suite-specific assertions, Wasm export inspection and run-both helper. Every existing fixture constructor uses the original memobits-cli directory prefix explicitly. File content, subprocess arguments, cleanup semantics and test assertions are otherwise unchanged. No new dependency, wrapper fixture type or production source change is introduced. Validation pending.

Next: inspect the other integration test fixture families and consolidate only those with compatible directory, file and subprocess semantics. Keep their domain-specific setup and assertions local.

## WP-05.3a — shared fixtures for owner and memory transport suites

The first batch of other integration targets migrates six compatible fixture implementations: d1_anonymous_shapes, d1_cleanup, d2_nested_owner_transport, d2_owned_struct_transport, d2_owner_placement and d2_record_owner_transport. Their original prefixes, sources, assertions and subprocess arguments remain unchanged. The shared Fixture replaces only directory creation, file writing, command execution and cleanup. Specialized Wasm memory manipulation and explicit timeout/process handling remain local. Other fixture families, including suites with custom process timeout semantics, are deferred to subsequent small batches. Validation pending; do not cancel the previous integrated Full CI.

## WP-05.3b — shared fixtures for additional language integration suites

WP-04c.3 Full CI 46858185297 completed successfully. The WP-05.3a checkpoint 08517c0 is the base of this preparation branch; its push CI has not been independently verified here.

Six more test targets now use tests/common/mod.rs: d2_nested_result_storage, d3_optional_spellings, e1_owned_elements, e1b_lists, f3_floats and f4_followups. All 39 existing test declarations, fixture include paths, manifest contents, command arguments and assertions are retained. Suite-specific project setup and Wasm memory manipulation remain local. The nested-result suite creates the source directory on its first source write through the common helper. No production code, dependencies or CLI behavior changed. The suites with explicit wall-clock guards and other specialized helpers remain for a later batch.

Static review only; Full CI is required for both CLI feature configurations and all three platforms before integration. The modernization PR and its CI dependency must not be merged out of order.

## WP-05.3c — shared fixtures for G1–G5 integration suites

WP-05.3b Full CI 46864805362 failed formatting on all three platforms; CLI builds, smoke checks and no-default-features CLI tests passed on each platform. Workspace checks, Clippy and default-feature workspace tests were skipped. Commit affb00f applies the two rustfmt changes reported for d3_optional_spellings. Corrected Full CI is required before integration.

Five further test targets (g1_limits, g2_try, g3_ranges, g4_interpolation and g5_const) use the shared Fixture. All 44 test declarations and their bodies are preserved except for the explicit original directory prefix passed to Fixture::new. Suite-specific project setup, memory caps and assertions remain local. No production code or dependencies changed. More specialized constructors, process timeout guards and other domain helpers remain for subsequent work.

This is a preparation branch based on the corrected WP-05.3b checkpoint; do not advance the modernization branch until the preceding and integrated Full CI checks pass.

## WP-05.3d — shared project constructors (G6, G8, H1, H2)

Corrected WP-05.3b Full CI 46870468203 passed on Linux, Windows and macOS. PR #5 was merged into the preparation branch at 3688b73, not main. The integrated WP-05.3c Full CI is required before advancing that checkpoint.

The opt-in tests/common/project.rs helper creates an explicit manifest and named source modules using common::Fixture, preserving source directory creation and cleanup. G6 numerics, G8 complement/Self, H1 function values and H2 closures now use it through small suite-local constructors; original prefixes, manifests, module names, optional build settings, test assertions and command arguments are retained. All 76 test declarations remain. The helper is imported only by suites using it, avoiding unused methods in other integration targets. No production code or dependencies changed. H3–H5b and custom timeout suites remain for later batches.

Static review only; the WP-05.3d preparation branch must pass integrated Full CI before any main integration.

## WP-05.3e — shared project constructors (H3–H5b)

H3 generics, H4 Box, H5 owned closures and H5b function ownership now use the opt-in common/project.rs constructor introduced in WP-05.3d. All 64 test declarations are retained; the test bodies differ only in their fixture constructor calls. Original package names, source modules, build settings, subprocess arguments and assertions are preserved. No production code or dependencies changed. The next batch should inspect F1/F2/G7 and custom timeout fixtures without weakening subprocess termination guarantees.

This preparation branch depends on WP-05.3d. Static source comparison is complete; runtime and cross-platform validation remain pending. Do not merge to main independently.

## WP-05.3f — shared app fixtures and assertions (F1, F2, G7)

F1 followups, F2 payloads and G7 patterns had identical source/artifact result and rejection helpers. The opt-in tests/common/app.rs module now owns these helpers and the small-stack app fixture setup. The original package names, temporary directory prefixes, manifest bytes, source paths, subprocess arguments, diagnostic assertions and source/Wasm output comparison remain unchanged. All 45 test declarations and their bodies remain, except for the fixture constructor calls. Memory-cap manipulation and stress programs remain local. No production code or dependencies changed.

This preparation branch depends on WP-05.3e. Static source comparison is complete; Rust formatting, compilation and runtime tests require CI. Next: inspect remaining specialized and timeout-aware fixtures, preserving process termination and output semantics.

## WP-05.3g — bounded subprocess helpers

WP-05.3c integrated Full CI 46873513488 completed successfully. PR #6 (WP-05.3d) was merged into the preparation branch, not main, at 031e410; integrated Full CI for that checkpoint remains required.

The D1 nested generics and D2 owned struct transport tests now share tests/common/timeout.rs. Both retain their 60-second wall-clock limit, original polling intervals (20 ms and 50 ms), command arguments, timeout messages and assertions. The helper captures stdout and stderr concurrently to avoid pipe-buffer backpressure causing false timeouts and kills and reaps the direct child on timeout. D1 retains strict UTF-8 conversion, while D2 retains byte output. All 12 existing test declarations remain. Added timeout_helpers.rs with two regression cases (large stdout/stderr and termination on deadline) and a subprocess-only harness entry. No production code or dependencies changed. The helper bounds the direct child, not arbitrary descendant processes.

The branch depends on WP-05.3f; static review complete, formatting and runtime validation pending. Next: inspect remaining non-timeout integration fixture variants, including D2 tuple acceptance and allocator suites.

## WP-05.3h — tuple and allocator fixture variants

Six integration targets (d2_tuple_acceptance, tuple_nested_arrays, tuple_owned_temporaries, r1_replace_swap, bk1_allocator and alloc_layer) now use common::Fixture and, where applicable, the existing opt-in project_fixture helper. All 37 test declarations are retained; test bodies differ only in fixture constructor calls. Original manifests, directory prefixes, source directory creation, artifact comparisons, allocator memory caps and performance assertions remain unchanged. Suite-specific methods remain local. No production code or dependencies changed.

This preparation branch depends on WP-05.3g. Static source comparison is complete; integrated formatting, compilation and runtime verification remain pending. Next: inventory remaining integration fixture variants and migrate the next compatible group before closing WP-05.3.

## WP-05.3i — basic app fixtures for aggregate and pattern suites

The remaining known fixture variants were inspected across 13 integration targets. Five suites (structs_cli, enums_cli, match_cli, nesting_cli and destructure_cli) have identical result and error helper bodies. The opt-in tests/common/basic_app.rs module now owns those implementations and the default app manifest setup. All 60 test declarations remain; test bodies differ only in constructor calls. Package names, directory prefixes, source paths, command arguments, exit status checks and stdout/stderr assertions are preserved. This helper intentionally remains separate from the small-stack app helper, whose assertions and build settings differ. No production code or dependencies changed.

Remaining inspected variants: c1_text_traversal, loan_diagnostics_cli, wp20_s_gaps, wp22_residual_fixes, trap_reports_cli and nested_patterns have suite-specific fixtures; examples_documented and s5_fmt use explicit paths or scratch directories. These are candidates for a subsequent batch, not a complete inventory of the repository. Static source comparison is complete; integrated Full CI remains required. This branch depends on WP-05.3h.

## WP-05.3j — remaining specialized fixture variants

Six integration targets (c1_text_traversal, loan_diagnostics_cli, wp20_s_gaps, wp22_residual_fixes, trap_reports_cli and nested_patterns) now use common::Fixture. WP20 and WP22 share an opt-in common/reconciliation.rs module for source/artifact assertions, project setup and diagnostic checks; the original analyze-project and run commands remain distinct. The loan and trap suites retain their source-directory initialization through project_fixture. Nested patterns retains its stricter stderr and byte-equality checks rather than adopting incompatible app helpers. All 57 existing test declarations remain; test bodies differ only in fixture constructor calls. No production code or dependencies changed.

The explicit-path examples_documented and s5_fmt scratch-directory helpers remain for final inventory and separate evaluation; changing their working-directory semantics is not part of this patch. This preparation branch depends on WP-05.3i. Static comparison is complete; integrated formatting, compilation and runtime validation remain pending.

## WP-05.3k — integration fixture inventory and closeout preparation

Integrated WP-05.3d Full CI 46875712662 passed on all three platforms. PR #7 and its forwarding PR #13 were merged into preparation branches; the WP-05.3e validation checkpoint is 7ff30ab (Full CI 46877782357). No main merge occurred.

The full top-level integration target inventory contains 55 Rust files, including the cli.rs module harness and timeout_helpers.rs. All 55 files and all 21 cli_cases modules were inspected for local fixture declarations and direct temp_dir usage. After migrating generic_const_evidence_cli, tuple_destructure_memory_stress, examples_documented, s5_fmt and the remaining scratch copy in test_command, no duplicate Fixture/TempDir/Scratch struct declarations or direct temp_dir calls remain in those 76 files. 54 top-level files import common; timeout_helpers intentionally exercises the standalone bounded runner without a project fixture. The cli_cases support module re-exports common::Fixture. The source scan counts 840 test declarations (531 top-level, 309 cli_cases), not executed test results.

The explicit-path CLI runner is shared in opt-in common/command.rs. Example and formatting tests retain inherited working-directory semantics for explicit paths, and use the common directory guard for scratch directories; the mixed-output formatting test retains its explicit current directory. The test_command example-copy case uses Fixture::run in its copied project. All 51 existing test declarations in the five changed targets remain. Temporary paths now include a uniqueness counter and are cleaned on unwind. No production code or dependencies changed.

WP-05.3 code closeout candidate only: the remaining stacked PRs and integrated Full CI must be verified before marking the work package complete. Specialized assertion and Wasm memory-cap helpers are intentionally not forced into a single generic implementation; review their remaining duplication separately if useful. Local Rust runtime verification was not performed.

## WP-05.4 — final Full CI validation (2026-12-03)

Integrated main checkpoint: `ce0686196021faa28648f7fb6ad6d3c2bfdee36a`. [Full CI 46897865122](https://github.com/mhmtsnmzkanly/memobits/actions/runs/46897865122) completed successfully on Linux x64, Windows x64 and macOS ARM64 (3/3 jobs). This closes the integrated WP-05.3 validation requirement.

## WP-05.5 — final Release CI validation

[Release CI 46904811854](https://github.com/mhmtsnmzkanly/memobits/actions/runs/46904811854) completed successfully (6/6 jobs: Full and Release jobs on each of the three platforms). This is workflow validation, not publication of a release or creation of a version tag.

## WP-05.6 — final architectural audit

The final static review of the integrated CLI checkpoint found no blocking architectural defect. Command dispatch, shared argument parsing, artifact handling, compiler coordination, typed errors, command outcomes and final presentation have distinct responsibilities. Test and formatter reports retain structured payloads until presentation; ordinary command reports remain plain text. Immediate warnings and guest output intentionally retain their original timing. Shared integration fixtures preserve specialized suite behavior rather than forcing incompatible helpers into one abstraction.

The WP-05.3k inventory records 840 test declarations across 76 inspected Rust files; this is not an executed-test count. The final integration diff exposed no removed test attributes, but a complete baseline-to-final test identity comparison was not performed. No fresh local Rust execution or exhaustive automated duplication analysis was performed during this final audit; validation relies on the recorded successful CI runs and static review.

### Deferred improvements and known limitations

- Retain the handwritten parser per WP-03c.6; Clap and shell completions remain deferred.
- JSON, color and progress modes remain deferred pending explicit output-stream and payload contracts.
- The large HELP constant, small repeated project-loading and diagnostic lookup sequences, and reciprocal errors/diagnostics module references are non-blocking maintenance candidates.
- Warning ordering integration coverage remains limited by the absence of a current warning producer. The timeout helper bounds the direct child, not arbitrary descendants.
- Full machine-readable formatter records are not yet available; unchanged entries lack names and failed writes lack complete line-count details.

## Modernization closeout

WP-01 through WP-05 are closed for the implemented and explicitly deferred scope. The final source checkpoint is the main commit identified above; the closeout update is documentation-only. No new public output format, dependency, source change, release publication or version tag is introduced by this closeout. Historical pending-validation notes above describe their original checkpoints and are superseded by the final integrated validation recorded here.
