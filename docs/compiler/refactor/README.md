# Compiler and runtime measurements

## Release comparison

Linux x86-64, release CLI at `0c39d272` → `c2d3e68c`. Each row includes
process startup and GNU time. Three warmups per version preceded four
BAAB and four ABBA rounds (16 samples per version). Small differences
can reflect noise. RSS is median peak resident memory in KiB.

| Operation | Median ms before → after | RSS before → after |
| --- | ---: | ---: |
| Guide check | 303.55 → 246.26 | 73,010 → 72,506 |
| Guide Core build | 15.70 → 15.35 | 17,932 → 17,928 |
| Reading Parser | 19.00 → 19.08 | 17,328 → 17,324 |
| Stock Ledger | 11.70 → 10.77 | 16,384 → 16,512 |
| Event Replay | 12.05 → 10.92 | 16,256 → 16,448 |
| Collection Report | 24.23 → 25.07 | 17,588 → 17,696 |
| List shifts on Wasmi | 12.06 → 12.28 | 8,192 → 8,256 |
| List shifts on Wasmtime | 8.70 → 8.45 | 13,952 → 14,080 |
| Class reuse on Wasmi | 118.31 → 113.50 | 8,256 → 8,320 |
| Class reuse on Wasmtime | 58.40 → 58.08 | 14,208 → 14,208 |

Run `mb check --project examples/guide/project.toml` (includes test
bodies) and `mb build --core --project PATH/project.toml --output OUT.wasm`.
Both guest workloads used the baseline runner with `--no-fuel-limit`
and a fixed two-page heap. For List shifts, start with u32 values 0–31,
insert and remove at `i % 33` for 160,000 iterations, verify each original
element and sum the removed values (2,559,864). The [class reuse workload](../../../crates/memobits-cli/tests/fixtures/bk1_allocator/cross_class_reuse.mb)
cycles through owned strings of three sizes (780,000 items).

**R0–R3.** CPU sampling highlighted allocation, syntax cloning, extension
lookup and validation. Guide check went from 3,387,308 to
2,477,683 allocation requests, 390,179,825 to 290,261,934 requested bytes
and 279,851,165 to 155,192,548 copied bytes. The release probe
`semantic_cost time examples/guide` measured median type checking at
81.57 → 39.45 ms and lowering at 130.85 → 81.44 ms.
The counters intercept glibc allocation requests (including realloc)
and memcpy in separate untimed runs. They exclude inlined copies and
do not measure live memory. Module lookup now indexes existing symbol
IDs. In isolation, 20 guide resolutions with symbol lookups saved 52,040
requests, with little change in elapsed time. A dense revision-local
extension index borrows declarations and shares specialization syntax.
No global interner or general AST arena is needed. The release
`semantic_cost ir examples/guide` probe at R1 → R2 recorded 2,451,304 →
1,649,841 requests and 258,978,883 → 137,024,585 copied bytes with identical
IR. Methods and functions now share resolved imports per module.

**R4–R5.** Validation seeds load provenance while checking dense IR
definitions. The fixed point still runs separately. The [incremental checker](../../development/syntax-reuse.md)
shares project metadata and skips copying replaced functions.
The [edit matrix](../../../benchmarks/optimizer/edit_matrix.py) used
100 functions and 16 iterations in two process pairs. Mean live check
medians in µs were 395.8 → 389.0 for shifts, 183.9 → 177.7 for exact
hits, 322.8 → 312.2 for signature changes and 300.2 → 310.9 for final
body edits. The last case regressed in this sample.

**R6–R7.** [Scalar updates](../../development/guest-performance.md)
can consume both inputs before writing the binding. Small allocations
select the size class by the last requested byte. Release skips redundant
size calculations. Tests compare all sizes from zero through 65,536 with
the estimator and check release classes. The reuse policy, block layout
and fragmentation bounds are unchanged.

**R8 feasibility only.** A temporary scoped-thread prototype partitioned
functions and merged diagnostics in function order, moves before loans.
Median ownership time in ms on four CPUs (20 rotations after four warmups)
for one, two and three workers was 22.76 / 12.20 / 9.58 on the guide,
0.93 / 0.76 / 0.54 on Stock Ledger and 1.26 / 0.83 / 0.71 on Event Replay.
These valid inputs matched serial diagnostics. Production stays serial
pending invalid-input parity, peak memory, concurrent build measurements
and thread creation failure handling.

**R9.** The runner shares wasmparser 0.263 with the package ABI.
`cargo build --offline --locked -j3 -p memobits-runner --no-default-features`
with fresh target directories, cached sources, dev debug info and
incremental compilation disabled, dropped three dependencies. One cold
pair took 76.68 → 57.34 s with peak RSS 686,708 → 716,156 KiB. Warm
builds took 0.26 → 0.25 s. Executable size fell from 35,147,504 to
34,847,976 bytes. The full Wasmtime build still uses the older parser
transitively. One pair cannot establish a stable speedup.

**R10 verification.** The [equivalence script](../tools/equivalence.sh)
covered 68 projects. Checks, builds, tests, source and standalone runs
passed. Without project resolution the single-file analysis and ownership
probes each rejected the same 63 entry files on both sides. After normalizing reported byte counts,
only the hash list differed. Of 136 artifacts, 91 changed. Application
bytes went from 2,168,719 to 2,166,255 and test bytes from 3,646,948 to
3,644,316. Repeated test builds matched within each revision. The
[parity driver](ownership_parity.py) matched output and status on 181
accepted and 366 rejected ownership inputs and 199 accepted and 348
rejected analysis inputs.

Chromium 161 page and Worker returned both expected guest results.
List shifts took 1.25 → 1.20 ms per warm page call (24 fresh instances
per side, excluding instantiation). The [application pair](../../../benchmarks/development/guest-pairs/run.py)
used eight pairs. RGB Studio art built in 17.95 → 18.18 ms and Gelgit V2
in 46.07 → 46.90 ms. All nine artifacts shrank by 56–60 bytes. Guest
page counts matched across seven RGB patterns and Gelgit used 17 pages.
Gelgit replayed 38,436 ticks with 768 checks. Single-step delivery took
4.46 → 3.39 ms per 100 ticks, but the control also moved from 4.95 to
3.47 ms. This run cannot establish a game speedup.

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
