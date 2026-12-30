# Compiler and runtime measurements

## Release comparison

Linux x86-64, baseline `6badcb8c`, candidate `ba9382f3`, same Cargo release
profile and input files. Each process sample includes startup. After three
warmups per side, six rounds in candidate, baseline, baseline, candidate
order gave 12 samples per side. Times include GNU time. Memory is the
median process peak RSS in KiB. Small differences may be noise.

| Operation | Median ms before → after | RSS before → after |
| --- | ---: | ---: |
| Guide Core build | 18.10 → 17.17 | 17,788 → 17,788 |
| Stock Ledger Core build | 12.14 → 11.66 | 16,256 → 16,256 |
| Event Replay Core build | 11.69 → 11.29 | 16,128 → 16,128 |
| Reading Parser Core build | 21.15 → 20.97 | 17,204 → 17,266 |
| Search on Wasmi | 103.22 → 52.48 | 8,320 → 8,192 |
| Search on Wasmtime | 8.95 → 9.01 | 13,952 → 13,952 |

Run `mb build --core --project PATH/project.toml --output OUT.wasm` with
each compiler at the same source path. All four projects produced identical
Core bytes across both versions and repeats. The separate guide `mb check`
probe includes test bodies and took 539.6 → 302.5 ms in one alternating
run and 535.6 → 311.5 ms with the frame change before the search rewrite.
Those probes used one warmup and 12 samples per side without GNU time.

The emitter borrows the module type layouts instead of copying every
struct and variant for each frame. The [ownership checker](../../../crates/memobits-ownership/README.md#loan-dataflow)
borrows converged loan metadata and checks conflicts in identity order.
The [parity driver](ownership_parity.py) matched status, stdout and stderr
for 181 accepted and 366 rejected CLI inputs.

The search workload fills a `List<u32>` with 0 through 8,191. For each
`j` in 0 through 1,023, require `contains(8192 + j)` to miss and sum the
first positions of `8191 - j`. Both engines returned 7,863,808 with the
baseline runner and `--no-fuel-limit`. The artifact grew from 2,179 to
2,181 bytes. The [loop](../../../crates/memobits-wasm/src/emit/instructions/lists.rs)
walks initialized bytes by element width and computes a position only on
a hit. The [generated cases](../../../crates/memobits-wasm/tests/list_search.rs)
check both layouts and all widths. This workload favors long scans. It
establishes no general Wasmtime improvement or fuel equivalence.

## Package transfers

[Wasmi](../../../crates/memobits-runtime/src/lib.rs) and
[Wasmtime](../../../crates/memobits-runtime/src/wasmtime_engine.rs) used
separate release sequences at 15 rollback sites per engine, after guest
entry and after result copying. The private [transfer helper](../../../crates/memobits-runtime/src/transfer.rs)
now tracks strings and aggregate inputs in insertion order. It requests
block or nested contents release through a callback. Each adapter retains
its handles, engine error type, memory checks, copy and view translation.
There is no global state or cross-call reuse.

| Path | Order and ownership |
| --- | --- |
| Rollback before entry | For each pending aggregate, attempt nested cleanup when owned, then release the block. Release string cells before their data. Ignore nested errors here and stop on a block failure. |
| After entry | Release string cells. Transferred payloads now belong to the callee. Release input blocks and, for borrowed aggregates, their copied contents first. Attempt the block even after a contents error, reporting the contents error first. |
| Trap | After inputs, release the result block and then its optional view. A cleanup failure takes precedence over the trap. |
| Ordinary aggregate result | Copy, attempt contents cleanup, then release the result block. Report a block failure first, then a copy failure, then a contents failure. |
| Borrowed result | Defer input cleanup. Attempt to redirect the view to caller storage. When applicable, attempt aggregate contents cleanup. Release result block, view block, then inputs. A failure in this last sequence precedes copy, redirection and contents errors. |

Validate every reservation against current memory after possible growth.
Check alignment, header and payload extents, and owned storage capacity.
Enroll a complete copy before releasing its source. Only enter the callee
after preparation succeeds. The [failure tests](../../../crates/memobits-cli/tests/fixed_memory_packages.rs)
cover refusal and cleanup. See the [package contract](../../language/package-dependencies.md).

## Host transfers

The [native probe](host-measure.py) streams 1,120,000 bytes into the CSV
guest. Against `7a3921a6`, fixed arguments, typed callbacks and a cached
length reduced median time from 532 to 446 ms on Wasmi and 149 to 65 ms
on Wasmtime. [Packed wire checks](packed-wire.cjs) compare one-, two- and three-byte host writes.
The [browser probe](browser-turns.cjs) measures payload storage separately
from latency. A 64 KiB event and forward dropped from five nonempty
buffers to two. Transfer only exact private snapshots across Workers.

## Storage

A 20,000-item Queue retained nine pages under the fixed policy and two
under growable memory in the earlier append comparison. Faster append
did not change the linear dequeue cost. The [queue trials](../queue-measurements.md)
compare alternative layouts and the [storage study](../segmented-storage.md)
covers refusal and cleanup. Retain FIFO order and failure ownership.

## Acceptance for future changes

1. Record the candidate commit, baseline, toolchain, workloads, flags and
   memory/fuel settings. Alternate matched runs in a quiet environment.
   Retain raw samples, median and spread. Use at least three warmups and
   ten trials for stable timings. Repeat single setup and suite observations
   before treating differences as actionable.
2. Run the [equivalence procedure](../verification.md#behavioral-equivalence)
   on both revisions. Compare status, diagnostics including spans and order,
   WIT, exports, traps, refusal, locks, hashes and output. Check identical
   Wasm for pure refactors. Explain and validate intentional codegen changes.
3. Run [generated comparisons](../differential-generation.md), negative
   ownership cases, boundary sizes and repeated calls with cleanup checks.
   Include fixed and growable memory and the separately ignored workload.
   Use independent oracles because both engines consume the same compiler output.
4. Run workspace, feature-reduced CLI/runner, guide, example and Component
   checks. Run [platform parity](../../../crates/memobits-runner/platform/README.md)
   with the same artifact on both engines, Chromium page and Worker, and
   the [browser suites](../../../crates/memobits-runner/web/platform/README.md).
5. Apply the [measurement contract](../verification.md#benchmarks-and-quantitative-gates).
   Investigate repeatable median regressions above 5% and review smaller
   changes against noise. Accept performance work only for demonstrated
   gains in a named metric. Reject any unauthorized behavior or safety
   change regardless of speed. Keep each change independently reversible.
