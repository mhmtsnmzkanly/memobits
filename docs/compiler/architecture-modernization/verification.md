# Verification and measurement contract

Apply this contract to every implementation WP. The plan is not permission
to change public behavior or skip existing checks. See the repository's
[Full CI workflow](../../../.github/workflows/full-ci.yml),
[smoke script](../../../.github/scripts/cli-smoke.sh), and
[repository guidance](../../../AGENTS.md).

## Regression corpus

The [documented examples test](../../../crates/memobits-cli/tests/examples_documented.rs)
covers the guide and each project directly under `examples/topics` or
`examples/apps`, including [mini-games](../../../examples/apps/mini-games/README.md).
It compares the project's documented test summary with `mb test` and its
expected output with both source and standalone Wasm runs. The test harness
grants requested console access with `--allow console`. Document the reason
for any change in expected output.

```sh
cargo test --locked -p memobits-cli --test examples_documented
```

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

The [Full CI workflow](../../../.github/workflows/full-ci.yml) selects checks
by change scope. Compiler changes run on Linux x86-64, Windows x86-64 and
macOS ARM64. Record the actual checks run on the tested revision. Verify
release CI when release packaging or artifacts change.

If package dependency tests become flaky again, compare repeated parallel
runs of `cargo test --locked -p memobits-analysis --test package_dependencies`
with a diagnostic run using `-- --test-threads=1`. The [WP-00 archive](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md)
records the original fixture isolation fix and its validation. Keep the
parallel check for acceptance.

## Behavioral equivalence

Run the [equivalence script](../tools/equivalence.sh) with both binaries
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
For any listed project inspect [both build statuses and the byte comparison](../tools/README.md).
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

Check the actual count against the [guide README](../../../examples/guide/README.md).
For language changes, follow [repository guidance](../../../AGENTS.md) and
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

WP-01c establishes a benchmark baseline; no speed claims without measurements.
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

Run the [measurement test](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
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
