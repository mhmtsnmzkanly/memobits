# Compiler experiments and decisions

Use the [verification contract](verification.md) to establish a fresh
baseline on the target machine. The [roadmap](../roadmap.md#compiler-decision-gates)
defines which decisions require approval.

## Compiler and editor

Replay the same edit sequence with the [stdio comparison](tools/editor_latency.py).
Separate queue time, parsing, semantic checks and publication. Measure
median and p95 latency on an idle runner. A lower median with worse tail
latency is insufficient evidence for a production cache.

## Syntax snapshots

The [snapshot experiment](../../crates/memobits-syntax/src/parser/snapshots.rs)
retains source bytes, token spans, errors and the AST. Its local path
accepts same-width numeric edits in clean functions. Check full-parse
fallback, malformed input, stale results and retained memory before
expanding reuse. Include the cost of cloning the module for resolution.

## Ownership and IR

Compare standalone loan checks with combined ownership validation using
the [ownership probe](../../crates/memobits-analysis/examples/ownership_cost.rs).
Preserve both move and loan diagnostics. The [effect experiment](../../crates/memobits-compiler/tests/effects.rs)
is test-only. Treat unknown calls conservatively and recursive cycles as
potentially divergent. Reordering requires a separate correctness argument.

## Memory stability

Inspect [live blocks](../../crates/memobits-wasm/src/tests.rs) across
repeated calls, including early exits and failed allocations. Compare fixed
and growable policies under [memory caps](../../crates/memobits-cli/tests/fw07_memory_stability.rs).
Distinguish retained free blocks from live owners and account for stack and
static data when comparing page counts.

## Collections

The [scaling fixture](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
covers FIFO, lookup, misses and churn. A ring must handle partial occupancy,
generic owners and allocation refusal. A hash index can improve large
workloads while costing code size and slowing small tables. Run the
[map comparison](tools/README.md#map-comparison) with a release binary
and representative key distributions. Include [collision and refusal checks](core.md#hashing-demand-decision)
before adopting a new layout.

## Core API decisions

Use [application fixtures](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
to decide whether a reusable API adds behavior.

- A text builder needs a distinct capability such as recoverable reserve.
- Diff lookahead works with saved indices. A resumable iterator needs loan
  invalidation and early-exit cleanup guarantees.
- Define signed zero, invalid bounds and NaN behavior before sharing math helpers.
- Keep framing, byte order and checksums with the format until multiple
  consumers need the same contract.

## Constant functions

Keep `const fn` as a proposal pending a language
decision. A small, explicitly marked subset would let users share checked
arithmetic between named constants and ordinary calls. The concrete benefit
is a single definition of a formula used both for a static size and a
runtime calculation. There is no measured speedup claim.

### Current behavior

Constant arithmetic is supported. Calling an ordinary function from a
constant initializer fails with LE005. A `const fn` declaration is not
accepted syntax. See the [constant tests](../../crates/memobits-cli/tests/g5_const.rs)
for checked arithmetic, cycles, visibility and calls.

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
