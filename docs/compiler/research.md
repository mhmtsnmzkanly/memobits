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

The [language rules](../language/rules.md#constant-functions) define the
accepted subset. The resolver shares function bodies across evaluations
and checks dependencies even when a function is unused. The editor and
compiler use the same limits.

### Bounded evaluation experiment

A disposable resolver prototype evaluated one-parameter integer and boolean
functions from parsed fixture bodies. It used ordinary function declarations
as an explicit test set, a parameter frame per call, a cycle check and a
budget charged once per expression visit, including argument evaluation.

**Depth alone cannot bound work.** Use `f0(x) = x * 2` and define each
successive function as `fn(x) = fprev(x) + fprev(x)` with a distinct name
at each level. Start with 21 as a `u32`. Without memoization the visit count
is `V(0) = 5`, `V(n) = 2 * V(n - 1) + 3`. No recursion is involved.

| Level | Visits to completion | Result | Median fold time |
| --- | ---: | ---: | ---: |
| 0 | 5 | 42 | 0.09 ms |
| 5 | 253 | 1,344 | 0.15 ms |
| 8 | 2,045 | 10,752 | 0.74 ms |
| 9 | 4,093 | 21,504 | 1.50 ms |
| 10 | 8,189 | 43,008 | 2.79 ms |
| 11 | 16,381 | 86,016 | 5.51 ms |

Each median covers nine fresh debug test processes with one root each.
The timer surrounded folding after parsing. These are local measurements
on a 4 GiB machine, not editor latency or release benchmarks.

A 4,096-visit limit stopped levels 10, 16 and 24. Production charges
expression visits inside function bodies, including nested calls and their
arguments. The prototype also charged the outer call and argument.
A separate limit of 1,048,576 visits bounds combined work across declarations
in one folding pass. Measure editor latency under many independent roots
before raising either limit.
