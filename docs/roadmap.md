# Memobits roadmap

## Work list

Work in order from G through L. Start with G1. A planned feature needs an
accepted contract in the [language rules](language/rules.md) before it
ships. Check the [inventory](language/feature-inventory.md) and
[known limits](language/known-limits.md) for current support.

| Phase | Deliverable | Exit check |
| --- | --- | --- |
| G | Language gaps and ergonomics | Each decision has examples, ownership rules, diagnostics and executable coverage when adopted. |
| H | Compiler, parser and IR architecture | The same inputs produce equivalent diagnostics and behavior across compiler clients. |
| I | Measured optimization | Each enabled pass meets the [decision gates](#compiler-decision-gates) and has a baseline comparison. |
| J | Core and standard library | Real applications exercise the APIs under both memory policies. |
| K | [Host capabilities](#host-capabilities) | Every provider passes the grant, denial and compatibility tests for its target. |
| L | Stability and 1.0 readiness | Compatibility, release and upgrade checks pass on supported platforms. |

### G · Language gaps and ergonomics

- [ ] G1 · Decide the [loop counter proposal](#loop-counter-proposal).
- [ ] G2 · Review limitations in aggregate moves, temporary loans, closures
  and generic inference against runnable applications. Separate bugs from
  intentional restrictions. Start with the [regression queue](#regression-queue).
- [ ] G3 · Evaluate [constant functions](compiler/research.md#constant-functions)
  with a bounded evaluator. Keep contextual constants on hold.
- [ ] G4 · Review the [research list](#research-list) and decide the language
  surface before optimizing it. Verify adopted changes in the guide,
  formatter, editor and Masterclass. Keep the example catalog runnable.
- [ ] G5 · Evaluate [syntax and interface proposals](#syntax-and-interface-proposals)
  before H. Require a concrete caller and a comparison with existing syntax.

#### Regression queue

Reproduce each report on current main without the application workaround.
Some snippets were reconstructed. Split distinct failures into separate
tests and check each against the rules. For accepted code, verify the
result and cleanup in source and standalone Wasm on Wasmi and Wasmtime.
For unsupported code, require an actionable source diagnostic before IR
validation. Never silence a validator failure by weakening ownership checks.

| Order | Cases to isolate | Acceptance |
| --- | --- | --- |
| G2a · Ownership and lowering | Indirect calls through indexed lists of hooks with a shared heap owner (LE900 or TE018), and a mutable closure capturing a shared struct parameter (TE018). | Compare direct and indirect calls, local and parameter captures, and replacement of a string field. Verify mutation reaches the caller exactly once. |
| G2b · Optional owners | Assignment after `?` on a heap-owning enum, `if let` on an optional string, and `??` producing a string for a temporary borrow or record field (TE018). | Compare each with a named local. Cover both branches, lazy fallback and early return. |
| G2c · Source packages | Dependency alias colliding with a module (ME003), qualified call through an alias (TE009), and dependencies containing tests (PE006). | Compare qualified and selective imports. Check and test the consumer without collecting dependency tests, then run the library suite independently. |
| G2d · Lookup | Cross-module enum associated function mistaken for a variant (TE028) and chained checked arithmetic after postfix `?` (TE007). | Compare enum and struct lookup under `pub extend`. Compare chained calls with intermediate bindings, including overflow. |
| G2e · Access and diagnostics | Empty owned list arguments, `?` on a borrowed optional, a `view_str` result from a match arm, and borrowing a constant (TE017). Public method in a private extension (TE007). | Decide each lifetime or inference question separately. Preserve negative escape tests. Distinguish a private extension from a missing import. |

#### Syntax and interface proposals

- **Grouped constants.** Compare repeated declarations with
  `pub const { A: u32 = 1, B: u32 = 2 };` and its private form.
  Decide visibility, duplicate names, forward references and formatting.
  Keep existing comma-separated `let` and `var` bindings as the baseline.
- **Membership.** Range membership already works. Compare
  `xs.contains(x)` with `x in xs` and `!(x in xs)` with `x not in xs`.
  Evaluate array and list values, set elements, map keys and text
  substrings. Specify precedence, equality, empty needles and left-to-right
  single evaluation. Prototype a borrowing `core::ops::Contains` contract
  on a user-defined inventory before adding compiler dispatch.
- **Collection syntax.** Evaluate read and write indexing, slicing and
  custom iteration separately. Specify bounds failures, loan duration,
  mutation during iteration, early cleanup and interaction with
  `step`, `reversed` and G1. Compare generic interfaces with dedicated
  compiler support. Keep shared algorithms in J4.
- **Separate decisions.** Compare custom conversions and callable values
  with explicit methods and existing constructors. Require independent
  ownership reviews for implicit copying, destructors, dereferencing and
  custom `?` propagation, including traps and host resource cleanup.
  No proposal here authorizes changes to assignment or short-circuiting.

#### Loop counter proposal

The proposed keyword `loop_counter` exposes a read-only iteration count
inside a loop body. Use it when the source value and the iteration count
differ, or when a loop has no collection index. Today a manual counter
needs an update on every path, including paths with `continue`.
The following details are proposed for G1 review.

```memobits
// Proposed syntax. This is not an executable guide test yet.
loop value in 3..=9 step 3 reversed {
    // (value, loop_counter) is (9, 0), (6, 1), (3, 2).
    let ordinal := loop_counter;
    if value == 6 { continue; }
    assert(ordinal == loop_counter);
}
```

- Start at zero on the first body entry. Advance once per subsequent
  entry. Multiple reads, including reads in a call, see the same value.
  A `continue` counts the current iteration. A failed condition, exhausted
  input or failed binding never enters the body. A `break` has no extra step.
- Apply the rule to unconditional, conditional, pattern, range and
  collection loops and comprehensions. Count body entries independently
  of the source index, step, direction and number of values emitted.
- Resolve to the innermost enclosing loop body. A nested loop starts
  fresh each time, and the outer counter is visible again after it.
  A labelled jump advances only the loop whose body is entered next.
- Each read produces a copyable unsigned scalar. Reading it creates no
  loan on the loop, iterable or element. It may be passed, stored, compared
  or returned even during an active loan. Existing loans on other values
  still apply. Reject assignment, increment and taking a reference to the
  counter itself. For a closure, bind a snapshot to an ordinary local first.
- Reject use outside a loop body or across a function boundary. Preserve
  existing uses of the spelling as an identifier until the compatibility
  policy is decided. Compare a contextual keyword with reserving the name.
- Proposed type is `u32`, matching indexed iteration. Decide whether long
  running loops require `u64`. Use checked overflow on entry to the first
  unrepresentable iteration. Emit no counter or overflow check for a loop
  without reads. Test the boundary with a seeded lowering fixture.

For a borrowing example, pass `loop_counter` as a second argument alongside
`state.share()`. Only the first argument should create a loan. A caller
can store the number after the iteration without extending the state loan.

Test nested loops, labelled `continue`, early exit, empty input, repeated
reads, active mutable loans, invalid writes and closure boundaries.
Compare source and standalone runs on both engines. Keep
`loop index, item in items` available for explicit source positions.

### H · Compiler, parser and IR architecture

- [ ] H1 · Replay editor edits on an idle runner. Measure queueing, parsing
  and semantic work separately, including cancellation and stale results.
- [ ] H2 · Evaluate lossless syntax, error recovery and local reparse
  against full parsing. Check source ranges, formatting and memory cost.
- [ ] H3 · Review the [compiler API](../crates/memobits-compiler/README.md)
  and [typed IR](compiler/typed-ir.md). Define validation boundaries, source
  provenance, effects and ownership invariants before adding transforms.
- [ ] H4 · Compare the CLI and editor on valid and invalid inputs. Establish
  reproducible speed, memory and artifact baselines for I.
- [ ] H5 · Replay minimized G2 fixtures in the CLI and editor. Include
  dependency edits, stale imports and ownership diagnostics. Keep these
  fixtures self-contained so CI needs no private application checkout.

### I · Compiler optimization

Run the [optimization sequence](#compiler-decision-gates) only after the
language and IR contracts are stable and DG-2 is approved. Keep each pass
independently switchable and measure compilation cost as well as execution.

### J · Core and standard library

- [ ] J1 · Keep compiler-owned operations in Rust `memobits-core`. Use the
  [Core criteria](compiler/core.md#follow-up-criteria) to prioritize gaps.
- [ ] J2 · Evaluate portable algorithms, encoding, JSON and date arithmetic
  against concrete callers. Keep external I/O in the host layer.
- [ ] J3 · Measure indexing, collision costs, memory ceilings and allocation
  refusal before changing collection storage. Check fixed and growable
  workloads on both engines.
- [ ] J4 · Prototype shared search, filter, map, fold and sorting on a
  built-in collection and a user type. Compare with explicit loops for
  short-circuiting, allocations and fixed-pool refusal. Evaluate ordinary
  interfaces for length, capacity, formatting, parsing, codecs and checked
  arithmetic. Compare hashing, defaults and fallible cloning with existing
  key, construction and copy contracts before adding new ones.

### Host capabilities

**Phase K · Host services and embedding** builds on the [console boundary](compiler/architecture.md#host-calls).
Core describes callable operations in Rust. The runner fixes grants at
startup, `memobits-host` provides native services and the runtime links
engine callbacks. Do not embed guest source to implement a host API.
`cli` selects a target. `console` is a capability. The proposed
`use host::{console, clock};` should work wherever both contracts exist.

| Work | Scope and acceptance |
| --- | --- |
| K1 | Version the provider contract. Keep the postcard header, JSON locator and ABI sections separate. Distinguish requested access from actual grants. |
| K2 | Design `host::` resolution and compatibility with `extern fn`. Diagnose unavailable required services for the selected target. |
| K3 | Define stdout, stderr, raw bytes, flushing, terminal detection and exit codes. Preserve a way to display development results. |
| K4 | Expose arguments and explicitly allowed environment variables. Specify encoding and missing values. |
| K5 | Scope filesystem reads and writes independently. Test traversal, symlinks, malformed paths and quotas. |
| K6 | Separate wall time, monotonic time and randomness. Provide deterministic test providers. |
| K7 | Define custom host registration and an embedding SDK. Validate signatures, lifetimes and resource cleanup. |
| K8 | Specify HTTP destination grants, redirects, size limits, cancellation and asynchronous completion before exposing a portable client. |
| K9 | Map supported imports to versioned WIT and evaluate WASI compatibility. Check older artifacts and rejected shapes. |
| K10 | Prototype a web host with a browser event loop. Check browser restrictions and shared API semantics before promising artifact portability. |
| K11 | Investigate graphics, audio and input with a concrete consumer. |
| K12 | Run conformance tests for each provider, covering denied access, unavailable optional services, EOF, invalid encoding, exhausted resources and repeated calls. |

Apply K12 checks as each service lands. A missing required grant prevents
startup. An optional denial returns the declared error through the guest
API. A direct unauthorized import must never perform I/O.

For K1, test the [artifact contract](language/artifact-header.md) with
missing and modified locators, dependency identity mismatches and denied
transitive requests. Keep permission requests in the header and grants
fixed at startup. Evaluate a read-only capability query for optional
services. For K8, use an in-memory HTTP router and scripted requests to
test parsing, middleware and error responses independently of transport.
An inbound server would need a separate capability decision.

### L · Stability and 1.0 readiness

- [ ] L1 · Define compatibility guarantees for source, manifests, diagnostics,
  package metadata, CLI behavior and supported Wasm boundaries.
- [ ] L2 · Exercise upgrade fixtures, malformed input, repeated calls,
  resource caps and cross-engine parity on each supported platform.
- [ ] L3 · Rebuild from a clean checkout. Run installation, examples,
  Masterclass and release smoke tests. Publish supported targets and limits.
- [ ] L4 · Select one workload per uncovered risk. Start with a shared
  HTTP source package and multiple consumers, a fixed-memory solver and
  a seeded VM with allocation invariants. Compare deterministic transcripts
  across engines and verify fixed workloads never grow memory. Add a
  closure VM, packet router, units library or miniature type checker only
  for gaps left by existing examples. Keep large runs separate from fast
  regression tests and run them sequentially on constrained runners.

## Compiler decision gates

**DG-2 remains closed.** Phase I and a potential physical library loader
require explicit owner approval backed by measurements or a documented
duplication problem. Apply the [verification contract](compiler/verification.md)
to each change. Compare against an unoptimized build.

| Order | Prerequisite and acceptance |
| --- | --- |
| I1 · Pass pipeline | Identify a measured problem. Model effects conservatively, validate IR and ownership around passes and compare diagnostics, traps and output with optimization disabled. |
| I2 · Constants and dead code | After I1, preserve overflow, evaluation order, divergence, cleanup and host effects. Test reachable and unreachable traps. |
| I3 · Inlining | After I2, start with hot direct scalar calls. Bound code growth and recursion. Check argument evaluation, stack, fuel and source locations. |
| I4 · Bounds and aggregates | After I3, prove ranges, alias safety and provenance before removing checks. Compare failures at both boundaries. |
| I5 · Copies, allocation and tail calls | After I4, assess each change separately with failed allocations, capped heaps, cleanup and ABI parity. |

A physical library loader is a separate decision after I3. Keep Rust Core
as the default. Any replacement must preserve intrinsic identities,
shadowing, allocation behavior, diagnostics and artifact compatibility.

## Research list

These topics require a decision before scheduling. The
[compiler experiments](compiler/research.md) describe how to test each hypothesis.

| Topic | Question |
| --- | --- |
| Function-local `static` (from IDEA-04) | What are the costs: initialization order, storage duration, reentrancy, test isolation, Wasm globals versus memory? Adopt if the disadvantages are small. |
| `readonly` struct fields (from IDEA-05) | What does it add over private fields with accessor functions? |
| `on_panic` host hook (IDEA-11) | Is there a real use case? A trapped instance must never resume. |
| Allocation policies per module or scope (M02) | Precedence and inheritance; a nested scope must not loosen `allocator = "fixed"`. |
| Transitive effect model (M03) | The [effects experiment](compiler/research.md#ownership-and-ir) is test-only. What evidence would justify production use for M02 or optimization? |

## On hold

Remote package distribution, unrestricted networking, tasks and parallel
execution need separate consumer and safety requirements. The K work list
covers scoped services only.

## Decisions and verification that apply across slices

- Keep unresolved representations gated. Fixed-length arrays, recursive values,
  functions, and borrowed/shared references need explicit external contracts;
  WIT resources are not automatically equivalent to Memobits ownership or loans.
- Preserve existing behavior when extending an ABI. Compare source, core Wasm,
  and Component execution where all three apply, including failure and cleanup
  paths. Engine parity applies to the supported artifact scope, not every possible
  WebAssembly proposal.
- When changing a supported language feature, update and run the executable guide
  in `examples/guide/` as required by [AGENTS.md](../AGENTS.md). Record actual
  test results rather than treating an older count as current evidence.
- Keep the existing bounded console integration distinct from additional WIT host
  capabilities. Broader WASI support is not implied by that integration.
