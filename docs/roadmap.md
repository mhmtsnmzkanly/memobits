# Memobits roadmap

## Work list

Work in order from G through L. Start with J4. A planned feature needs an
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

- [x] G1 · Read-only `loop_counter` in [loop bodies](language/rules.md#6-control-flow-and-patterns).
- [x] G2 · Review application regressions in ownership, callbacks, package
  resolution and method lookup. Keep [intentional limits](language/known-limits.md)
  distinct from compiler errors.
- [x] G3 · Support [constant functions](language/rules.md#constant-functions)
  with [bounded evaluation](compiler/research.md#bounded-evaluation-experiment).
  Keep contextual constants on hold.
- [x] G4 · Keep explicit state, private fields, host trap reporting and
  target-wide allocation policy. Keep effect summaries experimental.
  See [decisions and coverage](compiler/research.md#state-visibility-and-effects).
- [x] G5 · Adopt [grouped constants](language/rules.md#2-bindings-and-values)
  and [membership](compiler/research.md#membership). Retain ordinary methods
  and interfaces for [custom collections](compiler/research.md#collection-syntax)
  and [ownership-sensitive operations](compiler/research.md#conversions-and-ownership).

### H · Compiler, parser and IR architecture

- [x] H1 · [Editor replay](compiler/research.md#compiler-and-editor) separates queue,
  parse, semantic and publication work and checks stale updates and cancellation.
- [x] H2 · [Syntax comparison](compiler/research.md#syntax-snapshots) covers local
  edits, recovery, ranges, formatting and retained memory. Keep full parsing.
- [x] H3 · The [compiler API](../crates/memobits-compiler/README.md) and
  [IR boundaries](compiler/typed-ir.md#effects-and-changes-to-ir) cover source
  provenance, effects, structural validation and ownership at emission.
- [x] H4 · [Compiler and guest baselines](compiler/research.md#compiler-and-execution-baseline)
  cover compile time, memory, artifacts and execution on both engines. See the [scalar comparison](compiler/research.md#scalar-artifact-baseline).
- [x] H5 · [CLI and editor replays](../crates/memobits-cli/tests/lsp.rs)
  compare valid and invalid revisions, ownership labels, dependency edits,
  stale imports and restored definitions using self-contained fixtures.

### I · Compiler optimization

Run the [optimization sequence](#compiler-decision-gates) using the H
verification suite and baselines. Keep each pass
independently switchable and measure compilation cost as well as execution.

### J · Core and standard library

- [x] J1 · [Core integer evaluation](compiler/core.md#follow-up-criteria)
  now serves source constants and optional IR folding at all eight widths.
- [x] J2 · [Portable application contracts](compiler/core.md#portable-application-contracts)
  cover calendar arithmetic, Base64, JSON output, map and fold on both engines.
- [x] J3 · [Index and collision measurements](compiler/research.md#index-measurements)
  cover both engines and memory policies. Retain linear Core maps and their
  owner-returning refusal contract.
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

**DG-2 is approved for I1–I5 after H verification.** The
[scalar artifact comparison](compiler/research.md#scalar-artifact-baseline)
establishes the initial size gap. Apply the [verification contract](compiler/verification.md)
to each change and compare against an unoptimized build. Enabling a pass
by default requires evidence for that pass. The physical library loader
still requires a separate owner decision.

| Order | Prerequisite and acceptance |
| --- | --- |
| I1 · Complete | The [opt-in pipeline](../crates/memobits-compiler/src/passes.rs) checks IR, ownership, dominance and export stability. [Parity tests](../crates/memobits-compiler/tests/pipeline.rs) compare diagnostics, traps and output with passes disabled. |
| I2 · Opt-in | [Scalar folding and pruning](compiler/typed-ir.md#scalar-passes) have separate flags. [Measurements](compiler/research.md#scalar-pass-comparison) cover size, fuel and compiler cost. |
| I3 · Opt-in | [Direct loop comparisons](compiler/research.md#direct-loop-comparisons) replace a single call at a time. The callee remains available for exports and indirect calls. |
| I4 · Opt-in | [Fixed array proofs](compiler/typed-ir.md#fixed-array-proofs) preserve loan provenance and dynamic failures. [Measurements](compiler/research.md#fixed-array-indices) cover repeated reads and writes. |
| I5 · Reviewed | [Scalar return forwarding](compiler/research.md#copies-allocation-and-tail-calls) is opt-in. Allocation and tail-call rewrites remain disabled to preserve resource failures. |

A physical library loader is a separate decision after I3. Keep Rust Core
as the default. Any replacement must preserve intrinsic identities,
shadowing, allocation behavior, diagnostics and artifact compatibility.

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
