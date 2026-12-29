# Compiler artifact and guest measurements

Compare the release tools from `db64990f` and `2d7cb0c5` with the same
project sources. These revisions include library and compiler changes.
A cross-revision byte difference alone cannot identify a compiler pass or
prove a behavioral regression. Preserve exact-byte checks for repeated
builds with the same tool and input. Check the observable contract across
versions separately.

## Artifact inspection

The unstripped Stock Ledger Core artifact was 9,910 bytes on both tools and
returned `i32(42)`. The Wasm type section has 19 types and the function
section 24 functions on both. Their type and function indices differ.
The code section has the same length (6,135 bytes) but different bytes.
Memory, table, globals, exports and element sections match. The source
location custom section also changes. The revisions change demand-driven
receiver specialization and collection implementations, so internal
indices are not a stable ABI. These observations do not isolate the
contribution of each change. The optimized code section is 6,087 bytes on
both tools. Compare output semantics and repeated hashes rather than
requiring old and new binaries to match.

## Measurement procedure

The [independent comparison](../../../benchmarks/development/codegen/run.cjs)
builds Stock Ledger, Event Replay and Mini Games in Core and Component
formats with and without optimization. It compares source output with
Wasmi and Wasmtime Core execution and Wasmtime Component execution.
Mini Games receives a scripted quit on stdin. Every build starts with an
empty output directory. Two warmups precede three recorded process wall
and peak RSS samples. For the import-free scalar applications, the harness
also measures calls in Node and Chromium, excluding module compilation and
instance creation. It exposes the existing memory for observation without
changing instructions. Each batch uses a fresh instance. Initial and final
linear memory sizes are reported separately from process RSS. Short guest
calls are sensitive to timer resolution and engine warmup.

Run from the repository root with two release `mb` binaries and Playwright
Chromium installed.

```sh
node benchmarks/development/codegen/run.cjs /path/to/before/mb /path/to/after/mb
```

The [historical paired harness](../../../benchmarks/optimizer/paired.py)
requires byte equality in its preflight. It remains suitable for same-tool
controls and refuses different outputs. An unchanged build can retain its
destination inode, so inode reuse cannot establish stale output. The
historical harness restores a different valid artifact and its companions
before each timed invocation. This measures replacement, including
publication checks. It verifies the required outputs, rejects the seed
artifact and checks repeated hashes. Untimed preflight builds use empty
destinations. Use the independent harness for
cross-revision semantic comparisons.

The [collection matrix](../../../benchmarks/development/data/run.mjs)
covered 60 cases per tool with Wasmi and Wasmtime parity. Fifty-six hashes
changed. Median artifact-size change was 0%, with a range from −0.08% to
+0.03%. Initial and final page counts, high-water bytes and copied bytes
were unchanged in every pair. The median of per-case Node time changes was
−0.79%, with a range of −42.63% to +56.52%. The two revisions were measured
in separate runs, so the time distribution is descriptive and does not
establish a speedup. Run each revision against its matching source tree
with `node benchmarks/development/data/run.mjs /path/to/mb --matrix --parity`.

## Application results

[Raw samples](codegen-samples.jsonl) record the tool hashes, output hashes,
build wall time and peak RSS, guest samples and memory. Linux x86-64,
Node 20.20.2 and Chromium 161.0.8219.4. Core results below use
plain → `--optimize`. All source and artifact outputs matched, including
the scripted Mini Games session. Each tool and mode produced identical
bytes across its five builds. Component and Core both ran on Wasmtime.
Core also ran on Wasmi.

| Project | Tool | Core bytes | Component bytes | Core build ms | Core peak KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| Stock Ledger | before | 9910 → 9862 | 9966 → 9918 | 15.9 → 15.6 | 16128 → 16128 |
| Stock Ledger | after | 9910 → 9862 | 9966 → 9918 | 15.9 → 15.9 | 16512 → 16384 |
| Event Replay | before | 10093 → 10077 | 10149 → 10133 | 17.0 → 15.3 | 16512 → 16640 |
| Event Replay | after | 10090 → 10074 | 10146 → 10130 | 17.0 → 15.8 | 16384 → 16512 |
| Mini Games | before | 229938 → 228405 | 230185 → 228652 | 150.0 → 158.5 | 28856 → 28848 |
| Mini Games | after | 229938 → 228405 | 230185 → 228652 | 139.6 → 152.6 | 29104 → 28844 |

Guest timings are medians of 12 batches of 1,000 calls after three warmup
batches. Values below are µs per call, plain → optimized. The existing
linear memory was 18 pages for Stock Ledger and 19 for Event Replay,
with no growth during the batches. Mini Games requires console imports and
is verified through the native hosts with scripted input. Its guest time
is unmeasured.

| Project | Tool | Node µs | Chromium µs |
| --- | --- | ---: | ---: |
| Stock Ledger | before | 0.312 → 0.348 | 0.30 → 0.20 |
| Stock Ledger | after | 0.514 → 0.332 | 0.25 → 0.20 |
| Event Replay | before | 0.566 → 0.535 | 0.40 → 0.40 |
| Event Replay | after | 0.524 → 0.546 | 0.40 → 0.40 |

These short calls are sensitive to timer granularity, JIT behavior and
measurement order. Builds and tools ran sequentially. The small sample
does not support a performance guarantee. Build wall time includes process
startup and artifact publication. Guest time excludes both.

The same-tool historical controls passed for Core, Component and optimized
Core in both starting orders. The cross-tool historical preflight refused
the differing Stock Ledger hashes as expected.
