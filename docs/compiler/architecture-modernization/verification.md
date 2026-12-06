# Verification and measurement contract

Apply this contract to every implementation WP. The plan is not permission
to change public behavior or skip existing checks. See the repository's
[Full CI workflow](../../../.github/workflows/full-ci.yml),
[smoke script](../../../.github/scripts/cli-smoke.sh), and
[repository guidance](../../../AGENTS.md).

## Regression corpus

The stress-test programs are the regression gate for every package: the
runnable guide (`mb test --project examples/guide/project.toml`) and every
project under `examples/topics`, `examples/apps` and `examples/games`, run from
source and as standalone Wasm by
`cargo test -p memobits-cli --test examples_documented`. A package that changes
an expected output must say why. Counts are recorded in FW-00 and compared in
every ledger entry.

## Local and CI checks

Run from the repository root, adapting only executable paths to the OS.
Record exact toolchain, SHA, feature configuration, command, exit status and
test counts. Separate results for the current checkout from historical logs.

```sh
cargo fmt --all -- --check
cargo check --locked --workspace
cargo clippy --locked --workspace --all-targets
cargo test --locked --workspace --no-fail-fast
cargo build --locked -p memobits-cli
bash .github/scripts/cli-smoke.sh debug default
cargo test --locked -p memobits-cli --no-default-features --no-fail-fast
cargo build --locked -p memobits-cli --no-default-features
bash .github/scripts/cli-smoke.sh debug light
```

The smoke script chooses mb.exe on Windows with RUNNER_OS=Windows. If running
locally outside GitHub Actions, set that variable accordingly or invoke the
equivalent commands manually. Do not run default and light binaries
concurrently into the same target directory. Use distinct CARGO_TARGET_DIR
values for parallel builds; the smoke script expects target/<profile>/mb,
so adapt its invocation or use separate sequential builds.
For WP-00 specifically:

```sh
cargo test --locked -p memobits-analysis --test package_dependencies
cargo test --locked -p memobits-analysis --test package_dependencies -- --test-threads=1
cargo test --locked -p memobits-cli --test lsp
cargo test --locked -p memobits-cli --test g6_numerics
cargo test --locked -p memobits-cli --no-default-features --test g6_numerics
```

The serial run is a diagnostic only. Repeat the default parallel package
test several times on the affected platform after the fix. Full CI must retain
Linux x86-64, Windows x86-64 and macOS ARM64, both CLI feature modes, formatting,
check, Clippy, workspace and CLI tests, and smoke tests. Release CI is required
at the final checkpoint if release packaging/artifacts are affected. A locally
passing command does not replace hosted platform CI.

## Behavioral equivalence

Use the existing [equivalence script](../tools/equivalence.sh) on the same
example source tree and path with separate baseline/candidate binaries:
build the baseline in a separate worktree/target directory before changing
code; use absolute paths for MBBIN and output directories.

```sh
MBBIN=/absolute/path/to/baseline/mb bash docs/compiler/tools/equivalence.sh /tmp/mb-before
MBBIN=/absolute/path/to/candidate/mb bash docs/compiler/tools/equivalence.sh /tmp/mb-after
diff -r -x build.log /tmp/mb-before /tmp/mb-after
```

Use a disposable checkout: the script recreates target/equivalence-work.
Inspect captured exit codes as well as stdout/stderr; the script intentionally
captures failed commands. Existing invalid examples and unsupported modes
must not be mistaken for new successes. Compare diagnostics (codes, ordering,
spans and stable message contracts), output, exit status, traps, test filtering,
artifact preservation on failure, exported names/signatures and WIT, metadata
versions/legacy decoding, deterministic output, and locks/sidecars.
Wasm byte identity is required where a pure extraction claims it; a different
hash alone is not a semantic failure when a justified layout/codegen/
optimization change is intended. Explain changed bytes and compare externally
observable behavior, Wasm validity and resource contracts. Do not normalize
away meaningful differences. Add targeted source/core/Component and
binary package parity beyond the script, which does not exhaust these modes.

For a feature change, the guide test count must reflect actual executions,
not a hard-coded historical count. At the planning baseline it is 187.
The guide's source and core artifact run return Ok(i32(42)); verify the
documented Component run where Wasmtime is enabled. Follow AGENTS.md when
adding/changing language features. Preserve diagnostics and source spans
for invalid programs as well as successful ones.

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

Initial proposed review thresholds (not measured baseline results):
no added primitive arithmetic dispatch/guest allocations for pure
refactors; no allocator or memory.grow in known core-only artifacts;
no regression in memory safety, supported shapes or cleanup; investigate
repeatable >5% median regression in compiler or guest runtime, artifact size
or peak guest memory on representative workloads. The 5% threshold is an
investigation trigger, not automatic acceptance below it. For pure source
declaration moves target identical Wasm and no measurable runtime cost.
Report variance and examine outliers; any justified regression requires
explicit review. Optimization passes need a demonstrated improvement in
their target metric without violating other invariants.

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
