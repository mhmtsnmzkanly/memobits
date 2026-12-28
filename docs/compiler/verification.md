# Verification and measurement contract

For each compiler change, start from the [roadmap](../roadmap.md#work-list).
Identify the affected contract, baseline revision and acceptance tests.
Keep each change independently buildable. Preserve the language rules,
diagnostic order and supported ABI unless an explicit decision changes them.
See the [Full CI workflow](../../.github/workflows/full-ci.yml),
[smoke script](../../.github/scripts/cli-smoke.sh), and
[repository guidance](../../AGENTS.md).

## Regression corpus

For package loading changes, check the
[source dependency cases and release comparison](../development/source-loading.md).
Run `cargo test --locked -p memobits-project` and
`cargo test --locked -p memobits-cli --test cli --test cache_tests --test lsp`.
Preserve the order of graph and lock errors, source locations, artifact
companions and the result of closing an unsaved dependency buffer.
Measure export validation separately from target resolution.

See [portable library and compiler verification](portable-phases.md) for
collection, browser, editor and Component evidence and scope limits.

For static resources, native grants and the browser adapter, run the
[embedded host probes](embedded-hosts.md#reproduce) and
`cargo test --locked -p memobits-cli --test embedded_resources --test process_inputs --test launch_boundaries`.
When a compiler test constructs a project manually and reads real assets,
canonicalize the temporary project root after creating it, as the project
loader does. Run `cargo test --locked -p memobits-compiler --test snapshot`
with a symlinked temporary directory on Unix to exercise path aliases.
Keep the resource containment check against the canonical root.

For the [portable source package](../../crates/memobits-core/portable/README.md), run
`cargo test --locked -p memobits-cli --test portable --test portable_v3`.
This covers the package tests, owned records and one-page refusal and
cleanup. Run `bash docs/compiler/tools/v3-matrix.sh` with a default debug
build and Playwright for [source and standalone checks](../development/core.md).
Use the [Unicode verifier](../../crates/memobits-core/unicode/README.md)
for full data conformance. Check the [isolated Web SDK](../../crates/memobits-runner/web/README.md#isolated-execution)
separately with Chromium for deadlines, import checks and memory budgets.

The [documented examples test](../../crates/memobits-cli/tests/examples_documented.rs)
covers the guide and each project directly under `examples/topics` or
`examples/apps`, including [mini-games](../../examples/apps/mini-games/README.md).
It compares the project's documented test summary with `mb test` and its
expected output with both source and standalone Wasm runs. The test harness
grants requested console access with `--allow console`. Document the reason
for any change in expected output.

`masterclass_task_list_matches_transcript` extracts the three project files
from the [Masterclass](../agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#3-build-the-task-list).
It tests the project and compares its documented session with source,
Core on Wasmi and, when enabled, both Core and Component on Wasmtime. Keep the file
headings, input and transcript together with the tutorial.

```sh
cargo test --locked -p memobits-cli --test examples_documented
```

For [trusted browser list sessions](../../crates/memobits-runner/web/list-session.md#reproduce), run the standalone library tests, Node lifecycle checks and Chromium transfer benchmark. Check final values and payload counters independently of elapsed time.

For [typed browser state](../../crates/memobits-runner/web/state-session.md#reproduce), check malformed layouts, ownership transitions, growth and cleanup in Node. Compare the same library in Chromium page and Worker, including save and restore in a fresh instance.
Compare fixed-array projections with equal-length list queries under both
allocator policies. Check one projection allocation for repeated calls.
For owned row lists run `cargo test --locked -p memobits-cli --test cli core_record_with_list`
and `cargo test --locked -p memobits-cli --test structs_cli core_row_lists`.
Run `cargo test --locked -p memobits-cli --test cli nested_owned_row_lists`
for Wasmtime post-return cleanup and independent WIT parsing. Check private
owners with `cargo test --locked -p memobits-cli --test structs_cli opaque_session`
and the [extended browser fixture](../../crates/memobits-runner/web/state-session.md#verify-private-and-nested-owners).

For the generated Web platform, run the [Chromium verification](../../crates/memobits-runner/web/platform/README.md#chromium-verification) including the notebook, integration probe, stream, GPU and hardware guests. Record which devices and adapters were simulated. Use the [hardware checklist](../../crates/memobits-runner/web/platform/hardware/README.md) for physical validation. For earlier persistent browser applications, run the [loopback checks](browser-applications.md#reproduce-on-loopback) in addition to the isolated Worker checks.

For mixed owners, run the [V2 checks](../development/owners.md) with
`cargo test --locked -p memobits-cli --test owner_composition` and
`cargo test --locked -p memobits-wasm --lib`. Run
`bash docs/compiler/tools/owner-matrix.sh` after the default build to
compare each Core artifact in both native engines and in Chromium.
The script also checks the source and the separate Component artifact.

## Local and CI checks

Run from the repository root, adapting only executable paths to the OS.
Record exact toolchain, SHA, feature configuration, command, exit status and
test counts. Separate results for the current checkout from historical logs.

```sh
cargo fmt --all -- --check
cargo check --locked --workspace
cargo clippy --locked --workspace --all-targets
cargo test --locked --workspace --no-fail-fast
cargo build --locked -p memobits-cli -p memobits-runner
bash .github/scripts/cli-smoke.sh debug default
cargo test --locked -p memobits-cli -p memobits-runner --no-default-features --no-fail-fast
cargo build --locked -p memobits-cli -p memobits-runner --no-default-features
bash .github/scripts/cli-smoke.sh debug light
```

Run default and light builds sequentially when sharing the same target
directory. The smoke script uses `mb` and `mb-runtime` under `target/<profile>`
and appends `.exe` when `RUNNER_OS=Windows`. After the light checks,
rebuild both with default features before using Wasmtime.

The [Full CI workflow](../../.github/workflows/full-ci.yml) selects checks
by change scope. Compiler changes run on Linux x86-64, Windows x86-64 and
macOS ARM64. Record the actual checks run on the tested revision. Verify
release CI when release packaging or artifacts change.

For compiler packages, check the exact PR head, base, reviews and conflicts.
A ready PR must pass Full CI on all three platforms before merge. Merge
only with authorization. Never weaken tests or CI to clear a failure.
For documentation-only changes use the [CI documentation checks](../../.github/CI.md).

For host changes, run the [provider matrix](../../crates/memobits-runner/README.md#host-conformance)
and compare core Wasm, supported component imports and startup errors.

## Behavioral equivalence

Run the [equivalence script](tools/equivalence.sh) with both binaries
against the same example sources at the same path. Build the baseline in
a separate worktree or target directory. Use absolute paths to the binaries
and fresh output directories. Run sequentially because the script recreates
`target/equivalence-work`.

```sh
MBBIN=/absolute/path/to/baseline/mb bash docs/compiler/tools/equivalence.sh /tmp/mb-before
MBBIN=/absolute/path/to/candidate/mb bash docs/compiler/tools/equivalence.sh /tmp/mb-after
diff -r -x build.log /tmp/mb-before /tmp/mb-after
```

Inspect recorded exit codes even if the directory diff is empty. The script
records normal and `--tests` hashes in `wasm.sha256` and reports the
comparison of two test builds for each example in `*.comparetests.exit`.
After each run, check that `test-build-failures.txt` exists and is empty.
For any listed project inspect [both build statuses and the byte comparison](tools/README.md).
Two snapshots can contain the same failure.

Keep existing invalid examples and unsupported modes visible. Compare diagnostics (codes, ordering,
spans and stable message contracts), output, exit status, traps, test filtering,
artifact preservation on failure, exported names/signatures and WIT, metadata
versions/legacy decoding, deterministic output, and locks/sidecars.
Wasm byte identity is required where a pure extraction claims it; a different
hash alone is not a semantic failure when a justified layout/codegen/
optimization change is intended. Explain changed bytes and compare externally
observable behavior, Wasm validity and resource contracts. Do not normalize
away meaningful differences. Add targeted source/core/Component and
binary package parity beyond the script, which does not exhaust these modes.

### Guide test artifact

To reproduce a test-module mismatch, use the same CLI and source path
in fresh processes. Compare bytes and run both test modules. A matching
test report alone cannot establish byte identity.

```sh
target/debug/mb build --tests --project examples/guide/project.toml --output target/guide-a.wasm
target/debug/mb build --tests --project examples/guide/project.toml --output target/guide-b.wasm
cmp target/guide-a.wasm target/guide-b.wasm
target/debug/mb test target/guide-a.wasm
target/debug/mb test target/guide-b.wasm
```

Check the actual count against the [guide README](../../examples/guide/README.md).
For language changes, follow [repository guidance](../../AGENTS.md) and
update the tests and documented count together. Verify that the source and
standalone guide runs return `Ok(i32(42))`, including the documented
Component run when Wasmtime is enabled. Preserve diagnostics and source
spans for invalid programs.

## Ownership and ABI adversarial cases

Every relevant change checks valid moves, use-after-move, overlapping borrow/
share, aliasing, scope/branch/loop exits, early return, trap behavior, nested
owner cleanup, view provenance and invalid UTF-8 boundaries. For ABI changes,
validate against invalid metadata, wrong signatures, lengths, overflow,
alignment, active variant discriminants, partial failure and repeated calls on
one instance. Exercise source/bundled/external packages with both engines and
old supported metadata versions. Preserve existing limits and reject
unsupported shapes instead of guessing representations. Use capped-memory
stress tests for release/reuse and allocation failure. Host memory and guest
linear memory must be measured separately.

## Benchmarks and quantitative gates

Establish a baseline before making performance claims.
Use release binaries for guest performance comparisons and matched debug
profiles for compiler iteration cost. Pin toolchain, CPU/OS, Wasmi/Wasmtime
versions, feature flags, fuel/stack/memory limits, input bytes and seeds.
Measure compilation separately from guest execution (including cold engine
setup and warmed execution where APIs allow). Reuse the same fixtures and
execution mode. Record raw samples, median, spread and sample count; use at
least three warmups and ten measured trials for stable workloads or explain
why a different method is needed. Keep benchmark output and scripts
reproducible; avoid committing large generated artifacts.

| Metric | Required coverage |
| --- | --- |
| Source complexity | Rust production LOC/bytes, responsibility clusters, repeated semantic rules, dependency edges; distinguish moved code from removed duplication |
| Build cost | Clean and incremental compiler build time and memory where available |
| Compilation | Check/build time, peak compiler memory, generic specialization count where relevant |
| Artifact | Core Wasm bytes, Component bytes, function count, helper presence and instruction counts |
| Guest execution | Wasmi and Wasmtime independently, wall time and available fuel/operation count |
| Guest memory | Initial/max pages, memory.grow, peak/retained allocations or instrumented equivalent, repeated-call cleanup |
| Correctness | Outputs, traps, spans, ABI compatibility, all supported execution modes |

Representative workloads: primitive checked arithmetic, overloaded Add,
generic calls, fixed arrays and loops, core-only UTF-8 search, string concat/
growth, List of owners, deep Box release, CSV, ASCII regex, nested options,
public record/enum/array adapters, binary-package borrowed view results,
repeated calls and memory exhaustion. Use deterministic workloads and
same-instance tests for lifecycle measurements. If a metric is not exposed,
implement a focused test-only counter or record the limitation; do not
invent numbers.

Use the following proposed review thresholds when comparing results.

- For pure refactors, add no primitive arithmetic dispatch or guest
  allocations. Keep allocator helpers out of known allocation-free
  artifacts and `memory.grow` out of fixed-memory artifacts. For pure
  source declaration moves, target identical Wasm and no measurable
  runtime cost.
- Preserve memory safety, supported shapes and cleanup. Optimization
  passes need a demonstrated improvement in the target metric.
- Investigate a repeatable median regression greater than 5% in compiler
  or guest runtime, artifact size or peak guest memory on representative
  workloads. Smaller regressions still need review. Report variance and
  examine outliers.

## Merge and stop conditions

Stop the current implementation package on unexpected semantic/ABI changes,
a failing baseline, a new ownership/memory safety issue, unreviewed language
decisions, unresolvable dependency cycles or unexplained benchmark regression.
Capture reproducer and affected files; split the package or seek a design
decision. Do not continue dependent work on a red main. A test that cannot
be run is unverified, not passed. Keep the current branch reviewable;
do not overwrite user work, force-push or perform unrelated cleanup.

For each package, record: baseline and final SHAs, precise changed scope,
tests added, commands and counts, CI links at exact head, parity/benchmark
evidence, any approved deviations, review/merge status and remaining risks.
Recheck main CI after merge; a green PR does not guarantee green main.

## Repeated map measurements

Run the [measurement test](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
on a quiet CPU. Adjust the CPU index for the machine.

```sh
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=32
MEMOBITS_REVIEW=1 taskset -c 2 nice -n 15 cargo test --release --locked -p memobits-cli --test alloc_layer repeated_map_replacements -- --nocapture
```

The harness checks fixed and growable memory, measures CLI subprocesses
and records engine setup separately from repeated calls. It adds a memory
export only to the execution copy. Fuel comes from each engine's first
call on a separate metered instance under the same page limit. The units
are specific to each engine. The instruction count covers decoded operators
in all Core function bodies. Leave `MEMOBITS_BASELINE_CLI` unset unless
the two compilers should produce identical artifacts.

## Application workloads

Run the [fast checks](../../crates/memobits-cli/tests/fixtures/workloads/mod.rs)
with the fixed package suite. On a constrained machine, run the larger case
separately with one test thread. Each engine executes the same artifact.

```sh
cargo test --locked -p memobits-cli --test fixed_memory_packages -- --test-threads=1
cargo test --locked -p memobits-cli --test fixed_memory_packages workloads::extended_fixed_workloads -- --ignored --test-threads=1
```

| Workload | Independent check | Expected scalar transcript |
| --- | --- | --- |
| Two consumers of [one HTTP router](../../crates/memobits-cli/tests/fixtures/http_router/src/router.mb) | Allow and deny middleware see a valid report, missing route and malformed request. Pack three status codes into one integer. | 200404400 and 403403400 |
| [Knapsack solver](../../crates/memobits-cli/tests/fixtures/workloads/solver.mb) | Check the single-row dynamic program against exhaustive enumeration of 256 subsets at capacities 0 through 32. | 429797 at 66 rounds, 342130 at 4096 |
| [Seeded stack machine](../../crates/memobits-cli/tests/fixtures/workloads/machine.mb) | Compare each final stack digest folded into the transcript against an array-based interpreter. Exercise 128 instructions per seed. | 976192 at 66 seeds, 830587 at 4096 |

The solver and machine use one fixed heap page. Inspect the memory
declaration for equal initial and maximum pages and reject any
`memory.grow` instruction. The machine keeps capacity constant, checks
refusal of an oversized reserve and drains the stack after refusal.
The extended case allocates and releases 4096 stacks, enough to exceed
the heap if each allocation leaks.

Use the existing [closure ownership tests](../../crates/memobits-cli/tests/h5_owned_closures.rs),
[HTTP parser](../../examples/apps/http11-parser/README.md),
[generic interface tests](../../crates/memobits-cli/tests/generic_interfaces.rs)
and [query parser](../../examples/apps/minisql/README.md) for capture
lifetimes, framing, generic dispatch and malformed syntax. Add another
workload only for a failure mode these checks cannot expose.

See the [remediation record](remediation.md) for phase-specific checks and reference inputs.
