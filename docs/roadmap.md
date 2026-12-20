# Memobits roadmap

## Work list

Work in order from G through L. Verify L2 in CI and continue with L4. A planned feature needs an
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
- [x] J4 · Compare [shared algorithms and application protocols](compiler/core.md#shared-algorithms) with direct loops, including refusal and callback ordering.

### Host capabilities

**Phase K · Host services and embedding** builds on the [console boundary](compiler/architecture.md#host-calls).
Core describes callable operations in Rust. The runner fixes grants at
startup, `memobits-host` provides native services and the runtime links
engine callbacks. Do not embed guest source to implement a host API.
`cli` selects a target. `console` is a capability. The CLI supports `use host::{console};`.
Request `wall` and `monotonic` independently for timestamps and elapsed time.

| Work | Scope and acceptance |
| --- | --- |
| K1 ✓ | [Native provider v1](language/artifact-header.md#native-provider-v1) checks startup grants, dependency identities, locator integrity and transitive access. |
| K2 ✓ | [Console namespace](language/builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole), target diagnostics and legacy declarations share the same provider. |
| K3 ✓ | [Native streams](language/builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole), raw bytes, flushing, terminal detection and [guest exit status](../crates/memobits-cli/README.md#guest-exit-status). |
| K4 ✓ | [Process inputs](language/builtins-and-stdlib.md#process-inputs) snapshot UTF-8 arguments and explicitly named environment variables. |
| K5 ✓ | [Named files](language/builtins-and-stdlib.md#named-files) separate input snapshots and create-only outputs with independent quotas. |
| K6 ✓ | [Clocks and randomness](language/builtins-and-stdlib.md#clocks-and-randomness) have separate grants and reproducible scripted providers. |
| K7 ✓ | [Embedding SDK](../crates/memobits-runner/README.md) registers typed callbacks, checks the entire dependency graph and releases launch resources. |
| K8 ✓ | [Scoped HTTP](language/builtins-and-stdlib.md#scoped-http) supports bounded asynchronous GET through an embedding adapter. [Scripted requests](../crates/memobits-cli/tests/http_host.rs) exercise completion, cancellation and an in-memory router. |
| K9 ✓ | [Versioned WIT host imports](language/component-model-contract.md#host-imports-v1), legacy console compatibility, rejected signatures and a WASI comparison. |
| K10 ✓ | [Browser frame prototype](../crates/memobits-runner/web/README.md) compares native grants, repeated calls and cancellation in Chromium, Firefox and WebKit. |
| K11 ✓ | [Five notes](../crates/memobits-runner/web/README.md#five-notes) exercises canvas, audio and keyboard and pointer input through three application callbacks. |
| K12 ✓ | [Provider conformance](../crates/memobits-runner/README.md#host-conformance) covers raw denials, optional services, EOF, encoding, exhaustion and repeated calls. |

Apply K12 checks as each service lands. A missing required grant prevents
startup. An optional denial returns the declared error through the guest
API. A direct unauthorized import must never perform I/O.

The HTTP service accepts only preassigned destinations. An inbound server
needs a separate capability decision.

### L · Stability and 1.0 readiness

- [x] L1 · [Compatibility guarantees](compatibility.md) cover source, manifests,
  diagnostics, package metadata, CLI behavior and supported Wasm boundaries.
- [ ] L2 · Verify [upgrade fixtures](compatibility.md#upgrade-fixtures), malformed input, repeated calls,
  resource caps and cross-engine parity on each supported platform.
- [x] L3 · [Clean release builds and installation](compatibility.md#supported-targets-and-installation), examples,
  Masterclass and release smoke tests. Check both default and light binaries.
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
