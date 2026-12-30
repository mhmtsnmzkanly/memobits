# Compiler and runtime measurements

## Release comparison

Linux x86-64, baseline `5c9939d9`, candidate `a969b9c0`, Cargo release
with identical inputs. The guide check includes test bodies. Three
warmups and 16 measured samples per side, four BAAB and four ABBA
rounds. Times include process startup and GNU time. Memory is median peak
RSS in KiB. Small differences may be noise.

| Operation | Median ms before → after | RSS before → after |
| --- | ---: | ---: |
| Guide check | 320.21 → 289.16 | 72,936 → 72,928 |
| Guide Core build | 18.22 → 16.21 | 17,928 → 17,932 |
| Reading Parser | 22.03 → 19.96 | 17,204 → 17,456 |
| Stock Ledger | 13.59 → 13.12 | 16,256 → 16,384 |
| Event Replay | 13.22 → 13.00 | 16,128 → 16,256 |
| Collection Report | 28.09 → 25.90 | 17,458 → 17,714 |
| List shifts on Wasmi | 12.96 → 12.15 | 8,320 → 8,192 |
| List shifts on Wasmtime | 8.69 → 8.57 | 13,952 → 14,080 |

Run `mb check --project examples/guide/project.toml` and
`mb build --core --project PATH/project.toml --output OUT.wasm`.
The five builds used the same paths. Four retained identical Core bytes.
Event Replay shrank from 10,090 to 10,077 bytes. A different compiler
can legitimately change emitted instructions. Compare repeated builds
within each version and verify equivalent behavior across versions.

CPU sampling of the guide highlighted allocation, syntax clones, semantic
checking, IR traversal, loan liveness and frame planning. A single check
does not exercise every runtime or host. The lexer dispatches punctuation
by byte prefix and the parser borrows consumed tokens. Constant checking
borrows expression types. Inherent method resolution owns specialized
candidates and borrows exact matches. The [loan solver](../../../crates/memobits-ownership/README.md#loan-dataflow)
reuses scratch storage. Frame validation shares construction aliases with
layout planning, and emission counts operand uses only when a candidate
needs them. [Operand types](../../../crates/memobits-wasm/src/emit/operands.rs)
are borrowed from the function.

The release `semantic_cost time examples/guide` probe measured median
type checking at 94.98 → 85.35 ms and lowering at 138.57 → 133.00 ms.
The separate `ownership_cost examples/guide` application probe measured
loan analysis at 773.5 → 713.5 µs. These are separate runs. The
[parity driver](ownership_parity.py) matched exit status, stdout and
stderr for 181 accepted and 366 rejected ownership inputs. Analysis also matched
on 199 accepted and 348 rejected inputs.

The [edit matrix](../../../benchmarks/optimizer/edit_matrix.py) used
100 functions, 16 iterations and two process pairs. Mean of live check
medians in µs was 421.8 → 378.8 for shifted code, 332.6 → 330.0 for
signature edits, 313.8 → 306.2 for final body edits and 178.1 → 179.2
for identical input. Exact hits show no clear gain.

The [List emitter](../../../crates/memobits-wasm/src/emit/instructions/lists.rs)
keeps a byte count across growth and derives the insertion point from
the new last slot. Removal moves the value out before shifting the tail
and publishing the shorter length. Reproduce with a fixed two-page heap,
a List of u32 values 0 through 31, and 160,000 iterations inserting
`i % 33` at that index and removing it immediately. Verify every original
element and the sum 2,559,864. Run both artifacts on the baseline runner
with `--no-fuel-limit`. Size fell from 2,511 to 2,481 bytes.
[Tests](../../../crates/memobits-cli/tests/e1b_lists.rs) cover overlapping
moves, growth and heap owners. No general memory reduction or equivalent
fuel cost follows from these measurements. Chromium page and Worker both
returned the expected sum. The median warm page call was 1.2 ms on both
versions over 24 fresh instances per side, excluding instantiation.

The [equivalence script](../tools/equivalence.sh) checked 68 projects.
All checks, builds, source runs, standalone runs and tests succeeded.
Across 136 application and test artifacts, 47 hashes changed. Total
application size went from 2,169,497 to 2,168,719 bytes. Test size
went from 3,648,646 to 3,646,948 bytes. Repeated test builds matched
within both revisions. Captured differences were confined to artifact
hashes and reported byte counts. Event Replay returned 42 from source,
Core on both engines and Component on Wasmtime. Eight Core builds per
revision each produced one Wasm digest and one metadata digest.

The [optional application pair](../../../benchmarks/development/guest-pairs/run.py)
used eight pairs. RGB Studio art built in 17.52 → 16.71 ms and Gelgit V2
in 44.93 → 44.31 ms. All nine artifacts matched across compilers.
Chromium 161 replayed 38,436 ticks with 768 checks and 17 pages on
both sides. Single-step delivery took 3.47 → 3.41 ms per 100 ticks.
RGB guest page counts matched for all seven patterns. Worker times
moved in both directions with identical code.

## Package transfers

[Wasmi](../../../crates/memobits-runtime/src/lib.rs) and
[Wasmtime](../../../crates/memobits-runtime/src/wasmtime_engine.rs) used
separate release sequences at 15 rollback sites per engine, after guest
entry and after result copying. The private [transfer helper](../../../crates/memobits-runtime/src/transfer.rs)
now tracks strings and aggregate inputs in insertion order. It requests
block or nested contents release through a callback. Each adapter retains
its handles, engine error type, memory checks, copy and view translation.
Each call borrows the adapter's immutable parameter types through cleanup.
The string release list reserves one pair per string input and allocates
nothing for zero strings. There is no global state or cross-call reuse.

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
