# Open work packages

Read the [execution plan](README.md) and [verification contract](verification.md)
before beginning. All dependencies below are hard gates except where marked
as optional. The listed file paths are starting points, not exclusive scopes.
A WP may be split into children; no child may change unrelated language
behavior. Every implementation package adds or preserves targeted regression
coverage and updates [progress](progress.md).

WP-00, Phase F (FW-00 to FW-07), DG-1 and Phases 1 to 4 (WP-01a to WP-04e)
are complete and verified locally; their package descriptions were removed on
2026-12-15 and remain in git history, and their evidence is in the
[progress ledger](progress.md); the audit files were removed on 2026-12-15 and remain in git history. The former
WP-07a (deferred ergonomics) and WP-07b (collections and ownership) are
replaced by the [roadmap work list](../../roadmap.md#work-list) and the
[collection next steps](core-and-collections.md#next-steps). Phases 5 and 6
are deferred behind gate DG-2 (see the [execution plan](README.md)).


## Phase 5 — Verified optimization engine

Deferred behind decision gate DG-2. No stress-test program reported a
performance problem. Start only if the WP-01c baseline shows a measured
problem, and record that evidence in the ledger.

### WP-05a — Pass pipeline and effect model

Dependencies: 04a–04e, 01c. Inventory optimizations already present in
constant folding, lowering, codegen and engines. Define pass inputs/outputs,
deterministic ordering and invalidation, optimization-off/reference mode
(internal/test switch first), verification after changes, trap and source
mapping policy. Conservative effects include read/write, move/drop, loans,
guest allocation, host I/O, trap, divergence and resource use.
Acceptance: identity pipeline parity; invalid transformed IR rejected; no
public optimization flag unless agreed separately.

### WP-05b — Constants and dead code

Dependency: 05a. Incrementally implement or consolidate constant folding,
propagation, CFG simplification and dead-code elimination. Preserve checked
overflow, floating NaN/signed-zero/cast semantics, lazy evaluation, observable
effects and diagnostics. Do not remove potentially trapping, allocating,
owning or host-effecting operations merely because result is unused.
Acceptance: reference vs optimized differential tests and boundary/trap
fixtures, measured artifact improvement or defer.

### WP-05c — Function inlining

Dependency: 05b. Start with small direct pure scalar functions; define code
size budget, recursion limit, source/span mapping and call evaluation order.
Extend only when ownership/loan/cleanup and side effects are represented.
No arbitrary indirect, closure or external call inlining initially.
Acceptance: call count/code-size/fuel/time comparisons, parameter evaluated
once, recursion and negative cases; preserve observable resource semantics
or explicitly document approved differences. Private compiler hints first;
do not invent public @inline syntax.

### WP-05d — Bounds and aggregate representation

Dependencies: 05b–05c. Research proven bounds-check removal, scalar
replacement of small aggregates and escape analysis. Implement only when
range/layout/provenance proof makes elimination safe and trap semantics
unchanged. No unsafe assumption about aliasing, signed overflow or dynamic
index. Acceptance: edge/out-of-bounds tests, borrow/share conflicts, traps
and checked IR, before/after performance evidence; otherwise defer.

### WP-05e — Copy, allocation and tail-call optimization

Dependencies: 05d, 04e. Research redundant copy/heap elimination, capacity
reuse and tail calls. Each is a separate child decision, not a blanket
permission. Preserve allocation failure, move/borrow/drop, stack limits,
fuel accounting policy, cleanup and ABI boundaries. Do not silently change
user-visible resource behavior under the banner of performance. Acceptance:
targeted memory/capped-run tests, differential results, explicit approved
resource contract and benchmarks; unsupported transformations remain off.

## Phase 6 — Real standard library

Deferred behind decision gate DG-2. Start only if WP-01d records a measured
need (duplication or dependency evidence) for a physical library. Moving code
to source form without that evidence is not a goal.

### WP-06a — Physical library loader and trusted intrinsic contract

Dependencies: 02c, 03b, 05c. Design embedded/versioned compiler-distributed
library source, reserved namespaces, deterministic discovery and diagnostic
source attribution. Migrate existing virtual core::ops declarations to
physical source without changing semantics, public names or imports.
Decide private intrinsic declaration/identity mechanism without exposing
unchecked raw memory to user code. Prevent user-defined declarations from
forging trust. Acceptance: existing operator interface resolution, package
visibility, reserved-name rejection, deterministic builds and no additional
guest instructions attributable to moving declarations.

### WP-06b — Core library

Dependencies: 06a, 04b. Migrate safe higher-level helpers in slices:
numeric, fixed array, read-only string, option/result and memory/iteration
helpers where expressible using shipped syntax. Preserve UTF-8 byte offsets,
read-only loans and checked arithmetic. Keep low-level descriptors, ownership,
allocation-free views and primitive operations in compiler if necessary.
Do not migrate a function solely to reduce Rust line count. Do not add
new public APIs in this refactor package. Acceptance: no allocator helpers
or memory.grow in allocation-free core artifacts; fixed memory limits,
no host dependency; old/new behavior and benchmark parity; validate
transitive allocation effects including generics and external boundaries.

### WP-06c — Alloc library

Dependencies: 06b, 04e. Move alloc templates/declarations only when compatible
with current imports, then migrate safe algorithms for List/Box/string
operations by measured slice. Design safe private reserve/release and
typed element ownership contracts before self-hosted storage. Keep
allocator and representation primitives compiler-owned until independently
approved. Preserve iterative Box cleanup, allocation failure and capped
memory. Acceptance: same public API, moves/loans, recursive release, capacity
reuse and both engines; alloc=false rejects heap operations; no core-to-alloc
dependency. Self-hosted List/Box representation is optional research if
required language capabilities do not yet exist.

### WP-06d — Library completeness and validation

Dependencies: 06a–06c. Publish dependency/effect table for every public
library operation, implementation origin (source/intrinsic), documented
limits, tests and benchmarks. Evaluate transitive no-alloc checks with
package/Component adapters: existing core-only guest guarantees must be
distinguished from ABI copies and host allocations; do not promise arbitrary
external no-alloc until verified. Remove virtual definitions and duplicate
paths only once parity established. Acceptance: no reserved namespace
spoofing, default/alloc=false identical output for known core-only fixture
where current contract requires; reproducible library loading, updated
guide/docs, all gates green.

## Phase 7 — Tooling

### WP-07c — Tooling follow-ups

Dependency: DG-1. Diagnostic hints, formatter stability and session tests are
done in FW-01 and FW-06. Remaining: LSP URI and workspace consistency first,
then approved rename, formatting and semantic tokens; package distribution
(remote registry, ranges, signatures) needs a separate security and identity
design. Acceptance: multi-root, unsaved documents, Unicode offsets,
cancellation, platform paths, package isolation; no CLI contract change
without approval.

## Phase 8 — Outside world

### WP-08a — Application-driven host capabilities

Dependencies: DG-1 (and 04e if the capability needs the shared ABI planning). The first capability, `write_str`, is chosen from the stress-test applications and delivered as FW-06. Resume existing Stage 5 S5-2c. Select a concrete
consumer demonstrating need (file access, time or networking are candidates,
not commitments). Define least-privilege host imports, manifest policy,
error/EOF/encoding/limits and supported modes; never grant blanket filesystem
or network access. Keep host and guest allocation effects separate.
Acceptance: permitted operation succeeds, absent/wrong capability rejected,
sandbox and malformed input tests, Wasmi/core Wasmtime/Component parity
where supported, runnable example and documentation.

### WP-08b — External interoperability

Dependencies: 08a, 04c–04e. Expand WIT/ABI shapes only when a real consumer
requires them and ownership/canonical contracts exist. Version compatibility,
resources, arbitrary reference shapes and raw untyped Wasm remain decision
gates; do not imply stable ABI or full WASI support. Acceptance: host API
round trips, old artifacts, exact shape/limit rejection, memory cleanup and
same-instance repeated tests. Remote distribution remains separately gated.

## WP-09 — Final architectural review

Dependencies: all mandatory WPs, with optional/deferred items documented.
Repeat inventory and baseline measurements at exact final SHA. Compare
duplication and dependency direction, largest responsibility clusters, ID
and ownership contracts, optimizer proof boundaries, library layering,
artifact size, compile/runtime/fuel and memory. Audit any new abstraction
with one consumer and remove stale compatibility paths. Reconcile
architecture, README, roadmap, feature inventory, decisions and progress.
Run Full CI on main, release CI where release artifacts are affected, and
all equivalence/benchmark gates. Deliver final-report.md with evidence,
remaining risks and explicit next roadmap step. No completion claim if a
mandatory gate is red or unmeasured.
