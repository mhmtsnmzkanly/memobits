# A bounded optimization planner

Opt-in [compiler implementation](../../crates/memobits-compiler/src/passes/planner.rs).
The [CLI](../../crates/memobits-cli/README.md) accepts `mb build --optimize --explain-optimizations`. Changing defaults requires the [compiler decision gates](../roadmap.md#compiler-decision-gates).

## What the machine sees

The compiler already resolves names, types and ownership. Match instructions,
operands and control-flow edges in the resulting typed IR. A name such as
`below` provides no evidence that a call is a comparison. A user can rename
the function, shadow it, give it side effects or import it from a host.

Keep the planner in the compiler. The CLI supplies a policy and selected
exports. The Wasm backend receives the last verified program. No extra
runtime state, guest memory, ABI changes or browser-specific decisions
are necessary.

## Compact input planning

For at most 4,096 IR units without a profile or incremental evidence cache,
one instruction scan records necessary conditions for seven rules. For
example, a body without a binary operation cannot supply a fold, a repeated
scalar operation or the two-parameter operation required by the inliner.
An absent condition produces the ordinary zero-site estimate. A present
condition still requires the exact detector and profitability check.
Pruning and return forwarding always run their detectors because earlier
rewrites can expose dead work or create copies. Single-block dominance
checks retain the strict definition-before-use test without constructing
a control-flow tree.

This relies on rule order. Only inlining can introduce a new binary
operation and all rules that depend on it have already inspected the
program. Revisit the conditions when changing transformations. Larger
inputs, profiles and incremental evidence retain full inspection under
the existing size gate. Compare decisions and rewritten IR with
`compact_plans_match_full_inspection` in the planner tests.

## State transitions

```mermaid
stateDiagram-v2
    [*] --> CheckInput
    CheckInput --> Error: invalid input
    CheckInput --> Inspect: checked IR
    Inspect --> Emit: no more rules or budget exhausted
    Inspect --> Advance: no eligible sites
    Inspect --> Estimate: eligible sites
    Estimate --> Advance: savings at or below cost
    Estimate --> Apply: savings exceed cost
    Apply --> Verify: isolated candidate
    Verify --> Error: broken invariant
    Verify --> Advance: accept revision and invalidate stale facts
    Advance --> Inspect: next rule
    Emit --> [*]
    Error --> [*]
```

An absent proof skips the optimization. A broken invariant stops compilation
with the existing diagnostic. Never cache a failed candidate. Preserve export
indices and signatures, source locations for surviving traps, order of effects,
moves, exclusive loans, cleanup, and observable allocation failures. A valid
IR graph alone cannot establish equivalence.

The planner visits each rule at most once. The size gate skips automatic IR rewrites above 250,000 units (types,
functions, values, locals, blocks and instructions). Verification still
runs. This is a structural limit, not a time or allocation bound. A test
budget also counts whole-program transformations independent of the clock.
Zero permits normal emission. On the first profitable match the planner clones the
input, runs the actual pass and rechecks IR, dominance and ownership. A
later detector sees that new revision. The tests replay the selected rules
through the [pass driver](../../crates/memobits-compiler/src/passes.rs)
for export checks and actual Core emission. Replay is test instrumentation.
The production path emits the final checked revision once. It checks every
function identity, signature and the entire type table after each rewrite.
Empty selections borrow the original program and leave the ownership
check to the emitter. Automatic pruning follows direct calls through the whole
program. The caller must have primitive locals and SSA values. Its callees
may also use inline arrays, records with primitive fields (including tuples)
and references to those types. Host imports, indirect calls, heap owners,
static strings or bytes and unsupported types disqualify the function and
all transitive callers. Even an unreachable call can affect import selection
or fixed-heap diagnostics. The planner propagates these exclusions along
reverse call edges on each inspection and again before rewriting. A cached
caller alone cannot establish the safety of an edited dependency.
Reachable calls and traps stay in place, even with unused results.

Both automatic pruning and explicit `--dead-code` run backward liveness
after removing unreachable blocks in eligible scalar functions. Terminators
(including every edge argument), calls, mutable writes, potentially trapping
operations and unknown instructions keep their inputs live. Each live use
retains its definition and transitively its inputs, regardless of block
order. A dead chain may contain primitive literals, read-only copies and
captures, comparisons, saturation, logical operations, bitwise complement
and unary plus. Ordinary immutable local initializers can disappear only for a single
assignment consuming such a primitive SSA result. Parameter writes, local
moves, loans, block parameters and local declarations stay in place.

The cache separates the automatic flag
and compiler build identity from manual selections, and stores semantic
evidence before rewrites and Wasm bodies after rewrites.

### Verification between passes

Manual and automatic passes borrow the original fully checked input.
[Structural reuse](../../crates/memobits-ir/README.md#incremental-validation)
requires exact function and dependency equality. The same match permits
skipping move, loan and dominance checks. Every function changed relative
to that input is checked again after each pass, including a function
modified by an earlier pass. Failed candidates cannot supply proofs.
Final Wasm emission independently checks structure and ownership.
Disk plan hits never supply validation evidence. The dependency graph is
computed in memory on a global change. It can spare independent functions
after heap or indirect call changes. The planner still rejects rewrites
that alter declarations. See the [original comparison](../../benchmarks/optimizer/verification.md)
and [dependency measurements](../../benchmarks/optimizer/dependencies.md).

### Rules

| Rule | Required evidence | Decline example |
| --- | --- | --- |
| Fold | Same integer kind, literal inputs and a defined checked result | Division by zero or overflow |
| Prune | Scalar control flow with a proven condition or unused total scalar computation | A transitive host import |
| ReuseScalar | [Same total operation](optimizer-scalar.md) on two unchanged parameters | Checked division |
| HoistInvariant | Same input proof in a bounded cycle search | Mutable parameter |
| Collections | Adjacent length or capacity queries on the same List | Intervening update |
| Buffers | [Repeated byte length or scan](optimizer-data.md) on the same owners | Different needle |
| InlineOperation | Direct loop call to one comparison or saturating operation on two owned i32 or u32 parameters of the same type, up to 32 sites per program | Host import, indirect call or extra side effect |
| Fixed index | Locally proven in-range constant on a fixed array, with independent verifier check | Dynamic index or mutable List length |
| Return copy | Last scalar local copy used exactly once by the adjacent return | An owner, another use or intervening cleanup |

For `if 6 * 7 == 42 { 42 } else { 0 }`, folding establishes a constant
condition. Pruning then removes the unused branch. With a one-pass budget
the branch stays. For `let i := 2; a[i]` on a two-element array the original
bounds trap must survive. Neither a loop nor an array type alone authorizes
removing checks.

## Cost model

Only the automatic policy scores a pass. Count eligible sites on the
current revision before cloning it. Sum the following static weights and
apply a whole pass only when **saved operations + saved bytes > extra
operations + compilation work**. A tie keeps the current revision. Failed
proofs never receive credit. A declined rule neither consumes a rewrite
slot nor changes the input to the next rule.

| Site | Saved operations | Estimated Wasm bytes saved | Extra operations |
| --- | ---: | ---: | ---: |
| Fold | 2 | 0 | 0 |
| Prune, once per function with a reachable proven branch and per reachable dead definition | 1 | 2 | 0 |
| Prune, per dead definition in an unreachable block | 0 | 2 | 0 |
| Prune, additional credit per unreachable direct call | 0 | 12 | 0 |
| ReuseScalar | 2 | 3 | 0 |
| HoistInvariant | 32 | 0 | 2 |
| Collections or String byte length | 1 | 2 | 0 |
| Prefix or suffix scan | 17 | 2 | 0 |
| InlineOperation, comparison | 16 | 1 | 0 |
| InlineOperation, saturation | 16 | −12 | 0 |
| FixedIndex, previously unchecked | 3 | 5 | 0 |
| ReturnCopy | 1 | 3 | 0 |

Compilation work is one point per started group of 128 IR units. Recount
after pruning. Cap this charge at 12 for loop hoisting, inlining and a
buffer pass containing a scan. Apply the same cap when pruning removes
a direct call. The twelve-byte estimate allows for argument setup, the
call and a potentially unreferenced callee. A profile weights only
reachable branches and dead definitions. Unreachable operations earn
no execution savings.
This keeps unrelated code from outweighing
the assumed repeated work of a short loop or scan. The separate 250,000
unit admission gate still applies.

The estimates assume 16 loop visits, a speculative hoist on a zero-trip
path, four byte comparisons per scan and short Wasm immediates. Inlined
saturation can expand into widening and clamping instructions. The model
gives it a growth allowance of twelve bytes. These are engineering choices.
The score predicts neither elapsed time nor exact encoded size.
[Optional execution counts](profile-guided-optimization.md) weight the
operation estimates. Without a supplied profile the model remains static.
Per-function caching reuses evidence without changing the cost rule.

For one final return copy the benefit is four points. In a 384-unit
program the charge is three. At 385 units the tie skips the rewrite.
Already proven indices cannot earn credit on a second pass. An expensive
site can justify cheaper sites in the same pass because the planner
chooses at rule granularity. Explicit flags bypass the cost comparison.

Run
`mb build --optimize --explain-optimizations` to see the site count,
operation and byte estimates, extra work and compilation weight. A negative
byte saving estimates growth. See [release comparisons](../../benchmarks/optimizer/release.md)
for the observed tradeoffs and how to reproduce them.

## Emission and measurement

The [Wasm backend](optimizer-dispatch.md) selects dense forward switches,
fallthrough and direct scalar loads independently of the IR pass count.
The explanation reports rule decisions and the backend policy. On an
exact artifact hit the planner is skipped. No per-site trace is stored.
See [paired measurements](../../benchmarks/optimizer/README.md) for
reproduction, costs and limitations.

## Requirements for further expansion

1. Start with explicit opt-in. Keep existing flags and diagnostics reproducible.
   Record rule, matched function and source span, evidence, decision and
   invalidated facts in an optional trace. Exclude timing from decisions.
2. Share one summary per function revision for cheap rejection. Track direct
   callees, cycles, literal operands, local copies and potential effects.
   Recheck the exact instruction immediately before rewriting. Invalidate
   affected callers when callee evidence changes. Bound both visited
   instructions and transformations. A cap on passes alone cannot bound
   the cost of inspecting a large module.
3. Include policy, rule version, budget and output mode in the exact cache
   key before lookup. Key emitted bodies from verified post-pass IR. Never
   replay a source offset, proof or SSA identifier across unrelated revisions.
4. Compare unchanged and selected builds on edit-heavy and stable projects.
   Include planning time, peak memory, artifact bytes, engine fuel, execution
   time and heap pages. Check values, errors, surviving trap spans, host
   traces and cleanup on source, Wasmi, Wasmtime, Component and Chromium
   where supported. Fuel can differ. Test both exact hits and real edits.
5. Keep allocation hoisting, collection replacement, loop fusion and
   suspension reordering outside the initial rules. Pre-reserving a List
   can move an allocation failure before an observable operation. Combining
   polls can change cancellation points. Each needs its own proof and
   measurements before it becomes a candidate.

Run the planner regression tests from the repository root.

```sh
cargo test --locked -p memobits-compiler --lib passes::planner -- --nocapture
```

## Prototype results

The test driver emitted the following Core byte counts before packaging.
These tiny inputs establish selection and code size only. They do not
predict application throughput or compiler latency.

| Input | Selected rules | Baseline bytes | Planned bytes |
| --- | --- | ---: | ---: |
| Literal arithmetic and branch | Fold, prune | 209 | 97 |
| Literal boolean branch | Prune | 135 | 97 |
| Two fixed array reads | Fixed index | 270 | 242 |
| Scalar local return | Return copy | 125 | 121 |
| Loop calling a comparison | Inline comparison, return copy | 411 | 368 |

A separate CLI comparison used the same five source strings with flags
disabled and with the corresponding [explicit flags](../../crates/memobits-cli/README.md).
All five returned 42 from source, Core on Wasmi and Wasmtime, and Component
on Wasmtime. The CLI comparison used the selections printed by the probe.
These measurements predate integration into the CLI.

## Reading a decision trace

`mb build --core --optimize --explain-optimizations` prints decisions
to stderr. Each inspected rule has a program-wide score and the current
IR workload in units. A rejection names the reason and invalidates no
facts. After a rewrite the verifier compares the revision against the
immutable original program. The report counts rechecked structural,
ownership and dominance proofs and reused functions. It gives the first
eight rechecked function locations in function order as
`fID@SOURCE:START..END` with byte offsets. These locations include
dependencies and changes from earlier passes. They are not individual
instruction witnesses. An exact artifact hit skips the planner entirely.

Only explanation mode walks the verification result for this extra detail.
No timing or paths enter a decision. The 250,000-unit gate stops counting
as soon as a block crosses the limit. The reported admission value is
therefore a lower bound in that case. See the [isolated comparisons](../../benchmarks/development/dispatch/README.md)
for dispatch and profile experiments.
