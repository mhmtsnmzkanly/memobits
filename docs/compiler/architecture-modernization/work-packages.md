# Detailed work packages

Read [execution plan](README.md) and [verification contract](verification.md)
before beginning. All dependencies below are hard gates except where marked
as optional. The listed file paths are starting points, not exclusive scopes.
A WP may be split into children; no child may change unrelated language
behavior. Every implementation package adds or preserves targeted regression
coverage and updates [progress](progress.md).

## WP-00 — Stabilize main (mandatory, first)

Dependencies: none. Scope: CI regressions only.

- Recheck main and the latest Full CI. Planning evidence: PR #18 was green on
  all three platforms; post-merge run
  [47682147708](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47682147708)
  failed macOS workspace tests in
  `crates/memobits-analysis/tests/package_dependencies.rs`. The two tests use
  a temporary directory named from process ID and wall-clock nanoseconds,
  with create_dir_all and Drop cleanup. One reports a missing source file,
  another an unexpected binary export count. A parallel temporary-directory
  collision is a strong hypothesis, not a proven root cause. Inspect and
  reproduce; use exclusive creation and a process-local atomic sequence with
  collision retry if confirmed, and audit analogous helpers. Do not mask an
  actual package-resolution bug.
- Run the affected integration target repeatedly on macOS with normal
  parallelism and with one test thread as a diagnostic, not a permanent
  workaround. Preserve tests for both source and binary package identity.
- Verify all PR #18 regressions remain covered (Wasmi Windows opt-level
  workaround, sidecars, LSP URI, help and no-default features). Establish the
  exact green starting SHA before phase 1.
- Acceptance: failing tests identified and fixed, repeated targeted runs pass,
  ready PR and merged main Full CI pass across Linux/Windows/macOS. Record the
  cause, fix and run IDs. No new architecture work if main remains red.

## Phase 1 — Architecture audit (documentation and measurement only)

### WP-01a — Inventory and dependency map

Dependency: WP-00. Enumerate every Rust crate, module, public entry point,
compiler pass, IR instruction family, built-in type/template and built-in
function/method/operator. Start from cargo metadata, crate Cargo.toml files,
`docs/compiler/architecture.md`, and actual source. Record lines/bytes/functions,
largest functions by responsibility (not simplistic line count), direct
crate/module edges, external dependencies and cycles. Explain ownership of
each stage and its output. Include CLI/LSP orchestration and both engines.
Deliver audit/inventory.md and a dependency graph; distinguish production,
test and generated code. Acceptance: every crate mapped and claims linked
to pinned file/line ranges; no production change.

### WP-01b — Feature flow and duplication audit

Dependency: WP-01a. Trace representative paths: assert, replace/swap/drop,
borrow/share/copy, primitive +, nominal Add and comparison, generic interface
method, string len/find/view/concat, fixed array, List push/pop, Box recursive
release, borrowed enum result and package import. Identify name strings,
type checks, typed facts, IR, ownership, layout, Wasm emission, constant
evaluation and diagnostics. Audit repeated selection in analysis/types.rs,
resolver virtual modules and names.rs, adapter realloc/copy/cleanup routines,
runtime bridges, layout and validation. For each candidate list common vs
different invariants, risk, evidence and proposed owner. Deliver
audit/feature-flow.md and audit/duplication.md. Acceptance: identify concrete
removable duplication, not merely large files; map regression tests.

### WP-01c — Invariants, baseline and performance harness

Dependencies: WP-01a, WP-00. Build reproducible fixtures and measurement
procedure per verification.md. Record behavior snapshots, compiler and guest
metrics, allocation-free artifact checks, code-size metrics and platform
versions. Measure source/core/Component/package paths separately. Cover the
guide, CSV, regex, binary packages, numeric and capped-memory owner cases.
Record noisy/unmeasured metrics explicitly. Deliver audit/baseline.md and
small reusable harness (a separate tooling child WP if code is necessary).
Acceptance: repeatable commands and stored baseline evidence; no speculative
performance percentages.

### WP-01d — Target architecture and migration decision record

Dependencies: 01a–01c. Produce audit/target-architecture.md: authoritative
data owners, input/output contracts, dependency rules, ID lifetimes, migration
adapters, deletion milestones and ranked scope. Compare incremental vs
rewrite (default incremental), descriptor-driven vs generated-specialized ABI,
and physical library loading alternatives. Identify necessary new crates only
when dependency direction requires them. Add boundary tests or static
dependency checks where appropriate. Acceptance: reviewer can trace every
planned change to a measured problem; no competing registries or empty
framework. Update remaining package details if evidence requires it.

## Phase 2 — Compiler foundation

### WP-02a — Canonical symbols and declaration collection

Dependency: 01d. Start resolver/lib.rs, names.rs, project graph and analysis
identity tables. Define immutable per-compilation symbol IDs, symbol kind,
canonical package/module/name, declaration span, visibility and owner scope.
Separate declarations from imports and local scopes. Intern only where
useful; preserve deterministic output and package aliases. Migrate one
declaration family then callers, retire duplicate tables only after parity.
Acceptance: identical shadowing, duplicate-name, private-access, import,
package-identity and test-root behavior; distinct same-name symbols across
packages; no global state or parser dependency on semantic IDs.

### WP-02b — Canonical semantic types

Dependency: 02a. Audit existing Ty, TypeId, IR Type and layout representations;
do not conflate their roles. Establish a canonical semantic type identity and
conversion boundary to IR, including primitive/nominal/structural/generic/
const/associated/reference/function forms. Consolidate equality and
substitution without erasing receiver modes or ownership. Preserve recursion
gates, specialization limits, source spans and package identity.
Acceptance: generic/associated-type, nominal vs structural equality,
recursive Box, invalid recursive-value, cast and reference regressions pass;
no parallel competing semantic truth.

### WP-02c — Intrinsic registry and typed selection

Dependencies: 02a–02b. Inventory all built-ins and compiler-known templates.
Create canonical IDs, lookup rules, type/arity/receiver/place contracts,
allocation/ownership/trap effects and explicit lowering handler mapping.
Migrate assert, then drop/replace/swap/unbox, then numeric and collection/text
families in children. Keep shadowable unqualified calls and imported alloc
names behavior. Typed facts carry resolved intrinsic IDs so later lowering
does not guess from names. Do not add public @intrinsic syntax; trusted
library declaration mechanism is WP-06a. Preserve ordinary user function
resolution and existing diagnostics. Acceptance: registry consistency tests,
every migrated ID has type/lowering coverage, invalid arity/access/alloc
contexts reject; remove superseded string checks; normal user shadowing and
one-time operand evaluation tested.

### WP-02d — Operator registry and common selection

Dependencies: 02b–02c. Centralize token-to-operator/interface/method mapping,
receiver/access modes, applicability, visibility and ambiguity checking.
Retain direct checked primitive arithmetic, short-circuit behavior, integer
width/overflow rules and separate assignment place semantics. Migrate
arithmetic, unary, equality, ordering and compound assignment separately.
Acceptance: existing primitive and overloaded cases, interface identity,
generic evidence, private/ambiguous candidates, evaluation order, overflow
and borrowing tests; no generic dispatch on primitive hot path; remove
duplicated resolver branches rather than wrapping them.

## Phase 3 — Frontend refactoring

### WP-03a — Source and module graph

Dependencies: 02a, 01d. Separate manifest/package graph construction,
source loading and parsing, reachability, virtual modules and overrides from
binding. Use deterministic source identity with spans and explicit in-memory
LSP overrides; avoid rereading or reparsing one module unnecessarily. Preserve
selected exports, hashes, sidecars, reserved modules and test exclusion.
Acceptance: local/source/binary/transitive graph, cycles, missing files,
overrides, locks and deterministic diagnostics. Resolver no longer owns
unrelated package I/O policy.

### WP-03b — Name resolver

Dependencies: 03a, 02a–02c. Separate declaration indexing, imports/prelude,
lexical scopes, qualified lookup, visibility and reference binding. Keep
const evaluation and extension conformance in explicit appropriately owned
passes. Bind names to IDs or a typed unresolved/overload candidate form;
method selection remains semantic. Preserve current module-only/grouped
imports, namespaces and direct-extension visibility. Acceptance: scope,
shadowing, package identity, private signatures, ambiguous/import errors,
LSP navigation parity; no resolver branches specific to string arithmetic
or intrinsic implementation. Do not add re-export syntax.

### WP-03c — Type, generic and interface engines

Dependencies: 02b–02d, 03b. Break large analysis responsibilities into
expression checking, statements/patterns, inference/substitution, interface
conformance/candidate ranking and specialization, using common typed facts.
Avoid per-type copies of inference and call logic. Reuse existing helper
modules where sound. Keep generic where/associated evidence, ownership-aware
method modes and deterministic diagnostics. Acceptance: all type/generic/
operator/pattern/closure regressions, including negative cases; one selected
call record consumed by lowering; no unsupported combinations become legal.

### WP-03d — Lowering and semantic service boundary

Dependency: 03c. Make lowering consume checked facts and emit typed IR;
separate place/projection, expression, control flow, call, pattern, cleanup
builders. Share analysis service between CLI and LSP without duplicating
resolution. Do not alter order of temporaries, evaluation, loan acquisition
or scope cleanup. Acceptance: equivalent IR semantics, all valid exits and
owner moves, source diagnostics, CLI/LSP results and test/normal target
reachability; no second semantic lookup by raw built-in name.

## Phase 4 — Backend, ABI and runtime

### WP-04a — IR and ownership contracts

Dependency: 03d. Audit IR instruction validation, read/consume/write/place
effects, CFG and cleanup. Consolidate common operand traversal and type
constraints where proven equivalent. Keep malformed-IR rejection independent
of source checks; ownership flow must not trust arbitrary external IR.
Define canonical effect summaries for optimization with conservative unknowns.
Acceptance: invalid IR, move-after-use, overlapping loans, join, loop,
recursive cleanup and borrowed provenance cases; all constructors and
validators consistent; no BE/TE relaxation.

### WP-04b — Layout and Wasm emission

Dependency: 04a. Separate checked layout computation from emission and
classify internal, stack/static/heap and boundary layouts. Factor instruction
emission by coherent operation families, common checked arithmetic and memory
helpers; preserve reachable helper selection and trap source metadata.
Measure emitted size and instruction counts, alignment, stack exhaustion,
memory caps and recursive release. Acceptance: no layout/ABI drift, no
unnecessary allocator for core-only code; validated Wasm and parity across
engines. Splitting a match without eliminating duplication is not a complete
success criterion.

### WP-04c — Shared ABI shape and conversion planning

Dependencies: 04a–04b. Inventory entry ABI, package ABI, WIT adapters and
legacy decoders. Define typed shape descriptors, checked layout/path traversal
and explicit direction/policy for copy, validation, ownership transfer,
borrow rehoming and release. Separate metadata parsing from shape validation
and code emission. Use small vertical migration (primitive, string, list,
record, array, enum, option/result), old versions remain readable.
Acceptance: every supported/unsupported shape and existing 16-level List,
32-level scalar Option and 16 flattened Component parameter boundaries;
malformed lengths, alignment, discriminants, invalid UTF-8, memory exhaustion,
same-instance repeated calls and old-artifact parity. No ABI version bump
unless independently necessary and approved.

### WP-04d — Component adapter consolidation

Dependency: 04c. Migrate string/list/record/variant adapters to shared
planning and reusable emitters where compatible. Compare realloc_body
variants before unifying; explicitly preserve distinct zero-size, alignment,
transfer and post-return policies. Keep specialized generated Wasm where
efficient. Acceptance: exact WIT types/names, canonical ABI, input cleanup,
active enum payload only, borrowed results copied to owned WIT storage,
failure preservation of existing artifacts; repeated/capped-memory tests;
document eliminated copies of generator logic and benchmark regression.

### WP-04e — Runtime engine bridges and package lifecycle

Dependencies: 04c, 04d. Separate common validated package graph/bridge plans,
memory-safe traversal, copy/rehome/cleanup and errors from Wasmi/Wasmtime
host adapters. Engine-specific operations remain explicit, not unsafe
unification. Preserve host capabilities, fuel, stack/trap classification,
external sidecar hash validation and rollback behavior. Acceptance: source,
bundled and external package execution on both engines; borrowed argument
temporaries and returned view provenance; cleanup on supported error paths;
Windows host callback regression remains covered; reduced duplicated logic,
no cross-memory pointer reuse.

## Phase 5 — Verified optimization engine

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

## Phase 7 — Decision-gated language expansion

### WP-07a — Accepted unshipped and ergonomics

Dependencies: 06d, 05a. Reconcile feature inventory with current code.
First consider accepted LANG-06 defaults expression with lazy fallback on
normal valueless completion or bare return only. Separately propose named/
default parameters, optional helpers, grouped declarations, loop guards/
after/labels and reexports; none are approved merely by this document.
Define syntax, evaluation order, ownership, error messages and negative
cases before implementing. One feature per child, written approval for
new semantics. Acceptance: decisions/guide updated, exact compatibility
and evaluation/cleanup tests, Full CI.

### WP-07b — Collections and ownership

Dependency: 07a (or explicit sequencing decision). Candidate Map, Set, Queue,
borrowed get, mutable lookup, slices, remove/reserve/shrink, binary byte
views and consuming iteration. Specify element lifetime, invalidation,
overlap and deterministic behavior; prefer library implementation where
possible. Nested partial moves need independent ownership proof and review.
General reference returns/borrowed fields/named lifetimes are currently
rejected beyond narrow explicit-source borrowed string exceptions; reopening
requires owner approval, not automatic implementation. Acceptance: ownership
negative tests, memory reuse, zero-copy where promised, no unsound escape.

### WP-07c — Tooling follow-ups

Dependency: 03d; defer implementation until 06d unless fixing correctness.
Prioritize LSP URI/workspace and semantic consistency, then approved
rename, formatting and semantic tokens; package distribution proposals
(remote registry/ranges/signatures) require separate security/identity design.
Acceptance: multi-root, unsaved docs, Unicode offsets, cancellation,
platform paths, project package isolation; no changes to CLI contract without
approval.

## Phase 8 — Outside world

### WP-08a — Application-driven host capabilities

Dependencies: 06d, 04e. Resume existing Stage 5 S5-2c. Select a concrete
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
