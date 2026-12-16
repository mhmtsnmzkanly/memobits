# Compiler research and measurements

These results describe specific revisions and inputs. Repeat a comparison
on the target machine before choosing an optimization. Use the
[verification contract](verification.md) for controls and the
[roadmap](../roadmap.md#compiler-decision-gates) for prerequisites.

## Compiler and editor

The [shared compiler](../../crates/memobits-compiler/README.md) at
`26708c5` removed a redundant type check on successful editor requests.
Recovery can still require a second pass. The comparison against `d40abbb`
matched 124 Wasm hashes across 62 projects and the binary package sidecar.

The [stdio comparison](tools/editor_latency.py) sent the same edits
to two debug binaries in ABBA order on Linux. Each session discarded
three warmups, then measured 100 full replacements of a 100-helper file
through diagnostic publication. Across 200 samples per binary the median
fell from 8.97 to 7.98 ms. Nearest-rank p95 rose from 101.81 to 107.49 ms.
The shared host showed substantial scheduling variation. A repeat on an
idle host is needed before claiming a tail latency improvement. No persistent
cache was introduced.

## Syntax snapshots

The [snapshot experiment](../../crates/memobits-syntax/src/parser/snapshots.rs)
at `435e045` retains source bytes, token spans, errors and the AST.
Only same-width numeric edits in clean functions qualify for local parsing.
Other edits fall back to a full parse. The cache prototype holds up to eight
files of at most 64 KiB each, excluding AST overhead. Neither experiment
enables production caching.

Release Linux results for one generated file of 300 functions, five
warmups and 100 samples per fresh process. The last column is process
peak RSS, including the test harness. Cache timing includes cloning the
module for resolution. These samples exclude semantic analysis and LSP.

| Path | p50 ns | p95 ns | KiB |
| --- | ---: | ---: | ---: |
| Full parse | 236268 | 388336 | 3856 |
| Full parse with events and retained text | 319225 | 362987 | 4164 |
| Local numeric edit | 60815 | 67869 | 3840 |
| Unchanged file cache hit | 57680 | 85272 | 3924 |

Check diagnostics, spans, source
identity, filtering, cancellation and eviction against a fresh parse before
widening eligibility. A synthetic edit cannot predict workspace p95.

## Ownership and IR

Revision `76af9a6` validates IR once per combined ownership check and skips
discarded replay metadata after convergence. Standalone checks still
validate their inputs. Both move and loan diagnostics remain available.

The baseline is `17376ae`. The [probe](../../crates/memobits-analysis/examples/ownership_cost.rs)
alternates standalone loan checking and combined ownership on a lowered
application. Three warmups precede twelve samples. Each column adds one
change to the previous version. Values are median combined times in ms.
The intermediate builds isolate state reuse and skipping discarded metadata
writes before removing duplicate structural checks.

| Application | Baseline | Reuse state | Read-only replay | Validate once |
| --- | ---: | ---: | ---: | ---: |
| basics | 0.300 | 0.279 | 0.251 | 0.208 |
| guide | 4.181 | 3.946 | 3.740 | 3.201 |
| mini-games | 383.711 | 433.622 | 391.719 | 346.845 |

For end-to-end builds the release CLI used no default features. Alternate
baseline and candidate order on each trial, time the entire build and
capture peak RSS with GNU time. All paired Wasm artifacts were byte-identical.
The table shows median and maximum of twelve runs after three warmups.
The host was shared. Outliers and small differences should be remeasured
on an idle host. Peak memory did not consistently improve.

| Application | Baseline ms | Candidate ms | Baseline KiB | Candidate KiB |
| --- | ---: | ---: | ---: | ---: |
| basics | 3.74 / 4.55 | 3.78 / 4.90 | 10368 / 10496 | 10624 / 10752 |
| guide | 20.99 / 197.80 | 19.15 / 151.66 | 13186 / 13440 | 13440 / 13572 |
| mini-games | 753.93 / 1155.52 | 622.48 / 912.12 | 28152 / 28364 | 27568 / 28440 |

The [IR verification boundaries](typed-ir.md#verification-boundaries)
cover invalid input before emission. The [effect experiment](../../crates/memobits-compiler/tests/effects.rs)
at `96d9b51` propagates moves, loans, drops, reads, writes, allocations,
host effects, traps and possible divergence to a fixed point. Unknown
calls conservatively receive all nine flags. Recursive cycles retain
possible divergence. This test model grants no permission to reorder code.

## Memory stability

At `ac3a167` the [allocator inspection](../../crates/memobits-wasm/src/tests.rs)
counted zero live blocks after each of 777 calls on each heap policy.
Three warmup and 256 measured rounds exercised early return, refused growth
and a large reservation. Fixed memory stayed at 18 total pages. Growable
memory went from 17 to 19. Retained free blocks are reusable. Page counts
include stack and static data. This result covers only those paths.
See the [capped regressions](../../crates/memobits-cli/tests/fw07_memory_stability.rs)
and [sizing limits](core.md#mem-01-acceptance-review).

## Collections

The [scaling fixture](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
at `d40abbb` ran 2,048 operations per invocation, with three warmups and
ten measured calls per engine on a shared Linux host. The 30 cases held
two pages. Median times below include setup of the collection and cleanup,
excluding engine setup.

| Workload at 512 entries | Wasmi µs | Wasmtime µs |
| --- | ---: | ---: |
| FIFO | 578.0 | 155.2 |
| Integer map hit | 22419.1 | 1643.2 |
| Integer map miss | 40510.6 | 2894.4 |
| Remove and reinsert | 40606.8 | 3621.6 |

A prefilled ring beat shifting at every sampled size. It omitted partial
occupancy, generic ownership and fallible growth. Require those cases
before replacing Queue. The [LRU table comparison](tools/compare_maps.py)
on the light debug CLI at `c0d99cd` measured 18.51 ms for EqMap and
3.64 ms for chaining at 256 keys. At five keys the medians were 5.06
and 5.72 ms respectively. Chaining added 5,586 stripped Wasm bytes at
both sizes. These [five-sample runs](tools/README.md#map-comparison)
include CLI startup. Repeat with a release binary before adoption.
Use [collision and refusal criteria](core.md#hashing-demand-decision)
when an application justifies an index.

At `846965b`, five first calls on separate instances consumed identical
fuel within each engine and memory policy. Fuel units differ by engine.
Compared with the B13 map fixture, Core and Component sizes grew by 54
bytes each for fixed memory and 52 each for growable memory. The light
debug CLI grew 5.7% relative to `4db2049`. Recheck these costs with current builds using the
[measurement harness](verification.md#repeated-map-measurements).

## Core API decisions

The [release fixtures](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
at `3075746` exercised four candidates on both engines.

- Markdown joins with `push_str` consumed less fuel than concatenation at
  128 and 512 lines, adding 108 Wasm bytes. Timing order varied with load.
  A builder would need a distinct capability such as recoverable reserve.
- Diff lookahead works with saved indices. A resumable iterator would need
  loan invalidation and early-exit cleanup guarantees.
- Matrix magnitude and neural clamping preserve negative zero and propagate
  NaN. Define signed zero, invalid bounds and NaN behavior before sharing them.
- Binary framing uses checked cursors. Keep byte order, truncation and
  checksum policy with the format until another consumer needs the same contract.

## Constant functions

**F20 recommendation.** Keep `const fn` as a proposal pending a language
decision. A small, explicitly marked subset would let users share checked
arithmetic between named constants and ordinary calls. The concrete benefit
is a single definition of a formula used both for a static size and a
runtime calculation. There is no measured speedup claim.

### Current behavior

These three independent application probes used the CLI at `1343067` with
`app::main` as the entry. The [constant tests](../../crates/memobits-cli/tests/g5_const.rs)
cover checked arithmetic, cycles, import visibility and the call restriction.

| Input in the entry module | Observed result |
| --- | --- |
| `const ANSWER: i32 = 21 * 2; fn main() -> i32 { ANSWER }` | `mb run` returned `i32(42)` |
| `fn twice(n: i32) -> i32 { n * 2 } const ANSWER: i32 = twice(21); fn main() -> i32 { ANSWER }` | `mb check` reported LE005 at the call |
| `const fn twice(n: i32) -> i32 { n * 2 } fn main() -> i32 { twice(21) }` | `mb check` reported SE002 at `fn` |

### Alternatives and cost

- The [Go specification](https://go.dev/ref/spec#Constant_expressions)
  limits constant expressions to constant operands. Keeping a closed set
  of operations gives predictable checks but leaves repeated formulas.
- [Rust constant functions](https://doc.rust-lang.org/reference/const_eval.html#const-functions)
  permit compile-time calls in constant contexts and ordinary execution
  elsewhere. This fits Memobits because the caller already supplies the
  context. Evaluate with target widths and the language's checked arithmetic.
- [Zig's evaluation quota](https://ziglang.org/documentation/master/#setEvalBranchQuota)
  limits backward branches during compile-time execution. Memobits would
  also need to account for repeated straight-line calls. A depth limit alone
  allows exponential work when each call invokes two smaller computations.

### Proposed first experiment

Compare today's `const BYTES: u32 = 21 * 2;` with the following **proposed**
form. The function could also accept an ordinary runtime argument.

```mb
const fn bytes_for(count: u32) -> u32 { count * 2 }
const BYTES: u32 = bytes_for(21);
```

1. Start with typed integer and boolean parameters, one result expression,
   positional calls, and an acyclic graph of marked functions. Reject
   allocation, references, host operations, mutation, loops, recursion,
   generics, indirect calls and error propagation. Validate unused bodies too.
2. The [resolver](../../crates/memobits-resolve/src/lib.rs) folds constants
   before named argument expansion and extension checks. Array lengths can
   already depend on those values. Resolve callee identities and check the
   restricted signatures before folding. Reuse the [constant evaluator](../../crates/memobits-resolve/src/consts.rs)
   with a parameter environment. Do not run guest Wasm during a build.
3. Preserve the existing depth and size limits. Charge an additional
   deterministic step budget per root initializer, including nested calls.
   Report the call chain and failing expression on overflow, division by
   zero, a cycle or budget exhaustion. Choose a threshold from measurements.
4. Compare the same inputs in constant and runtime contexts, from source and
   standalone Wasm. Cover width boundaries, cross-module privacy, a function
   calling itself through a constant, and a branching call graph. Measure
   compiler time, peak memory and editor latency on an idle host. Verify
   that a constant-only call adds no reachable runtime helper.

The owner decision is whether sharing these formulas warrants a new function
qualifier and a compile-time execution budget. This experiment does not
require opening DG-2.
