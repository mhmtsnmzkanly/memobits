# Development tools

Helper scripts used while developing the compiler. They are not part of the
`mb` tool and are not run by the test suite.

| Script | Purpose |
| --- | --- |
| [web-sdk-matrix.sh](web-sdk-matrix.sh) | Run the [Web SDK discovery checks](../verification.md#web-sdk-discovery) on Cargo 1.99.0 and 1.101.0 with both CLI profiles. |
| [v3-matrix.sh](v3-matrix.sh) | Verify seven [portable workloads](../../development/core.md) across source, Wasmi, Wasmtime, Component and Chromium page and Worker. Set `MBBIN` to choose a default-profile compiler. |
| [source_shapes.py](source_shapes.py) | Run with two release compiler paths on Linux. Measures 1, 4 and 100 source files, including a diamond and a combined single-module control. Requires GNU time and strace with -yy. Source read bytes count successful read calls in a separate uncached build. This excludes in-process copies and AST allocations. |
| [source_load.py](source_load.py) | Measure [source dependency loading](../../development/syntax-reuse.md#source-loading) with two release CLIs. Requires Linux, Python and GNU time. Checks exact cache hits, Wasm equality and accompanying JSON digests. |
| [syntax_reuse.py](syntax_reuse.py) | Compare [parse reuse](../../development/syntax-reuse.md) in fresh processes with the cache off, during population, on hits and after a single-file edit. |
| [revision_reuse.py](revision_reuse.py) | Measure [source ID changes and checked body reuse](../../development/syntax-reuse.md#editor-revisions) with two release CLIs, GNU time and cold output checks. Use `--reference-rebinds` when [both builds rebind trees](../../development/syntax-reuse.md#editor-revisions). Use `--modes hit retained --trials 120` to compare fresh destinations and intact outputs on exact hits. |
| [syntax_matrix.sh](syntax_matrix.sh) | Compare cached Core and Component outputs of each example with an uncached reference tool. Append `--renumber` to insert an earlier module in temporary copies and compare the rebuilt artifacts again. |
| `editor_projects.py` | [Project publication and navigation replay](../../development/editor.md) with ordered diagnostics, timing counters and Linux memory samples. |
| `owner-matrix.sh` | [Mixed-owner examples](../../development/owners.md) on source, both Core engines, Component, Chromium page and Worker. Requires the default CLI, Node and Playwright. |
| `owner_graphs.py` | Linux comparison for two compiler binaries. Generates repeated List and enum subgraphs, measures Core size, elapsed time and peak RSS, and runs the generated List cases. |
| `paired_core.cjs` | [Paired Chromium measurements](../embedded-hosts.md#cost-of-sharing-core-code) for two trusted Core modules with the same expected i32 result. |
| `embedded_hosts.py` | [Native and Chromium acceptance](../embedded-hosts.md) with asset-only rebuilds, source removal, SHA-256, PNG decoding and permission denial. |
| `equivalence.sh` | Captures the output of `mb check/run/test/build`, standalone Wasm runs and `syntax/analyze/ownership` for every example project, plus Wasm hashes. Run it with two compiler builds (`MBBIN=<other mb>`) and `diff -r -x build.log` the outputs to prove a change is behavior-preserving. |
| `fmt-snapshot.sh` | Records check/test/run output of every example and analysis input; used to show `mb fmt` changed no behavior. |

Run the snapshot tools from the repository root. For example:

```sh
cargo build -j1 -p memobits-cli
docs/compiler/tools/fmt-snapshot.sh /tmp/memobits-fmt-snapshot
MBBIN="$PWD/target/debug/mb" docs/compiler/tools/equivalence.sh /tmp/memobits-equivalence
```

`equivalence.sh` removes and recreates `target/equivalence-work` during its
run; do not store files there. It records individual command exit statuses in
its output, so inspect those results as well as the directory diff. Standalone
Wasm runs use the artifact header. Runs and tests grant the requested console capability with `--allow console`.

`wasm.sha256` records both normal (`*.wasm`) and test (`*.tests.wasm`) builds.
Each `mb build --tests` runs twice in separate processes. For each example,
check `*.buildtests.exit` and `*.rebuildtests.exit` for build failures.
`*.comparetests.exit` records the byte comparison (`0` for identical builds,
`1` for different bytes, greater than `1` for an error such as a missing file).
`test-build-failures.txt` lists each failed test build or comparison with
its project, step and exit code. Check that it is empty even if the two
snapshots are identical.

## Architecture review

Run `python3 -B docs/compiler/tools/review.py 4db2049 HEAD` from the repository
root with Python 3.11 or newer. It reads committed trees without switching
branches and prints JSON. Counts include comments, blank lines and inline
tests under `crates/*/src`. The graph counts direct path entries in each
crate's ordinary dependencies, including optional entries. Use Cargo's
resolved tree to inspect active features and transitive dependencies.

The [measurement contract](../verification.md#repeated-map-measurements)
describes the separate execution benchmark.

## Map comparison

Run `python3 -B docs/compiler/tools/compare_maps.py target/debug/mb` from
the repository root after building the CLI. The script creates a temporary
project and compares EqMap with the LRU application's chained table for
5, 8, 64 and 256 keys. It checks the hit count and prints stripped Wasm
bytes, ten wall times and their median in milliseconds after three warmups.
Each sample includes starting the CLI. Use a release binary for performance
decisions. See the [workload limits](../research.md#collections).

For warmed same-instance queries on both engines, run
`MEMOBITS_REVIEW=1 cargo test --locked --release -p memobits-cli --test alloc_layer map_index_cost -- --nocapture`.
The [index fixture](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
checks each hit and miss, exercises a single bucket as well as distributed
keys, and prints the initial page count, memory cap, code size and fuel.
The regular test uses 8 and 128 keys. Review mode also covers 5, 64 and
256 keys. The cold CLI script repeatedly probes the last key. The warm
fixture uses a strided hit sequence. Compare each series independently.

## Editor measurements

The manual [Compiler probes workflow](../../../.github/workflows/compiler-probes.yml)
records the machine and revision and runs one workload at a time. On an idle
Linux machine, reproduce the editor probe from the repository root.

```sh
CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -p memobits-cli --features editor-timings
python3 docs/compiler/tools/idle_runner.py
timeout 120 python3 docs/compiler/tools/editor_profile.py target/debug/mb
```

The idle check requires five consecutive one-second samples at or above
95% aggregate CPU idle. It times out after a minute. The optional Cargo
feature writes per-update timings to stderr only when the probe sets
`MEMOBITS_EDITOR_TIMINGS`. Regular builds omit the
counters. The probe checks diagnostic equivalence for serial edits and
bursts of ten, recovery from malformed input, a stale document version
and a queued cancellation. The first ten edits warm up the process.
Each series measures 100 edits to a module with 100 helper functions.

Queue time starts after decoding a complete request and ends at dispatch.
Parse time includes lexing and all synchronous parses on the editor thread,
including those nested inside project analysis. Semantic time includes
project loading, resolution, checking and diagnostics minus nested parses.
Publication covers the remaining work in diagnostic publication including
serialization and writing to stdout. Handler time includes applying the
edit and the timing log write for publication. It excludes queue time.
Use [editor_latency.py](editor_latency.py) with two ordinary binaries for
end-to-end comparisons without instrumentation. On Linux, add `--memory`
to read RSS and the resident high-water mark in KiB after the first versioned
diagnostic publication and again after 100 edits. The driver skips unversioned
project publications and rejects unexpected document versions. The first
publication time starts at didOpen, excluding server initialization. Use
the same binary twice for a control. Keep the memory run separate from
latency comparisons.

```sh
python3 docs/compiler/tools/editor_latency.py --memory target/release/mb target/release/mb
python3 docs/compiler/tools/editor_burst.py target/release/mb --versions 101 --functions 100 --burst 2 --cancel-every 2
```

## Syntax measurements

Run `bash docs/compiler/tools/snapshot_probe.sh --idle` on Linux with GNU
time. Without `--idle` the same script runs a functional check on a busy
developer machine. The script locates the test binary from Cargo output,
checks equivalence and measures each mode in a fresh process. Compilation
and Cargo are outside the timed region.

For 300 functions with comments, CRLF and Unicode, compare `cold` full
parsing with `events` lossless snapshots and `local` same-width decimal
replacement. Compare `cold-wide` and `fallback` on the same wider edit.
`cached` looks up unchanged text and clones the module for resolution.
Each mode discards five warmups and reports p50 and p95 over 100 samples.
Peak resident memory includes the harness. Compare `trees` (text and
AST) with `retained` (full snapshots) for 32 simultaneously retained
modules. This stress case exceeds the test cache's eight-entry limit.

## Compiler and guest baselines

Use the manual [Compiler probes workflow](../../../.github/workflows/compiler-probes.yml)
for an isolated build and execution baseline. It records a clean build
and a rebuild after touching only the CLI entry source on the disposable
runner. Each is a single observation. GNU time reports peak resident
memory for the largest process, not the sum of parallel workers.

For the compilation samples, build the default CLI with
`CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=1 CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -p memobits-cli`.
Run `python3 docs/compiler/tools/compiler_baseline.py target/debug/mb`
from the repository root on Linux. Each project runs three warmups and
ten samples per command. JSON records include wall time in nanoseconds
(including starting GNU time and the CLI), resident memory in KiB, output
bytes and artifact hashes. Repeated commands must have identical output.
Compare hashes only at identical source paths. The fixtures cover arithmetic,
arrays, generic operators, a fixed List, Core text, CSV and regex compilation.
The current regex fixture builds both Core and Component artifacts. The
older PE006 result in the research table is historical. See the [measurement procedure](../refactor/README.md) for comparisons.

The final step runs the [repeated map test](../verification.md#repeated-map-measurements)
with a release build. It reports Core and component bytes, Core function
and operator counts, first-call fuel per engine, page limits and retention,
and separate setup and warm-call times. Refusal and growth are checked
under both engines. Stable page counts establish a bound on guest memory.
Use the [live-block tests](../../../crates/memobits-wasm/src/tests.rs)
to investigate individual allocations. The baseline measures complete
programs without instrumenting generic specialization or helper counts.
