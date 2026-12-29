# Memobits roadmap

See the [Beta readiness checklist](development/beta.md) for proposed stability boundaries and remaining release decisions.

See the [D0–D7 local review](development/README.md) for the offline inventory, editor and compiler experiments and release boundaries.

The [compiler and host refactor](compiler/refactor/README.md) completed
phases 0 through 8. The reports record independent review, measurements
and remaining limits.
The [Phase 2 measurements](compiler/refactor/phase-2.md) cover the loan
checker and isolated test runner. [Phase 3](compiler/refactor/phase-3.md)
covers native event transport. [Phase 4](compiler/refactor/phase-4.md) covers
semantic analysis, lowering and editor performance. [Phase 5](compiler/refactor/phase-5.md)
covers package transfer cleanup and Core and Component outcome shapes.
[Phase 5.1](compiler/refactor/phase-5-1.md) adds checked allocation and
rollback on failed Core package preparation. [Phase 6](compiler/refactor/phase-6.md)
covers browser event snapshots, command buffers and Worker transfers.
[Phase 7](compiler/refactor/phase-7.md) covers editor revisions, structural
validation and function erasure. [Phase 8](compiler/refactor/phase-8.md)
covers List append and Wasm code generation. Shipped language rules are unchanged.

## Work list

The [application maturity review](development/maturity/README.md) records
Core, compiler, host and application evidence and remaining limits.

The [M0–M7 numeric review](development/numerics.md) covers independent
reference checks, decimal conversion, portable math and application costs.
The [Wasm size measurements](development/size.md) cover code selection, runtime helpers
and detached locations.
The [developer alpha rehearsal](development/alpha.md) tracks installation,
behavior, recovery and authoring against the [plan](development/alpha-plan.md).

The [five-phase application review](development/application-readiness.md)
connects the guest measurements, language fixes, developer tools and
independent Web app exercise to [potential ABI and Web commitments](development/abi-web-candidates.md).

The [source inspection workflow](development/inspection.md) covers debugging,
profiling, unit-test coverage and package explanations. [Dispatch Desk](../benchmarks/development/dispatch-desk/README.md)
exercises the manifest-free Web workflow from pure tests to an offline UI.

See [Core Wasm assignment and search measurements](development/guest-performance.md) for paired RGB Studio and Gelgit V2 results.

The [signature edit measurements](development/signature-edits.md) cover
shifted syntax, reuse of structural and ownership checks, and edit and
undo latency with both tool orders. The [earlier incremental and upgrade checks](development/verified-upgrades.md)
cover batched body edits, relocated independent computations across signature
changes, owned record defaults, frozen behavior examples and versioned guides.

The [V4–V12 engineering review](development/v4-v12.md) covers verified
incremental edits, the opt-in scalar pass, portable collections and JSON,
bounded browser tasks, editor and package tooling, and release rehearsals.
The review distinguishes measured behavior from open platform and stability
decisions. Use the [compatibility contract](compatibility.md) when upgrading.

The [V2 ownership report](development/owners.md) covers internal aggregate
transfer, named loans, partial initialization and Wasm cleanup. Host and
package compatibility remain separate release decisions.

Phases G through R are complete within their documented scope. The
[decision gates](#compiler-decision-gates) and [deferred work](#on-hold)
remain in effect. A planned feature needs an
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
| M | Shared ABI | A single emitter produces Core Wasm for both packaging paths. |
| N | Core and Component results | Supported values round-trip with explicit ownership and cleanup. |
| O | Host profiles and capabilities | The same program observes the same grants across supported formats. |
| P | Component packaging | WIT and executable exports agree, including package imports. |
| Q | CLI and runtime selection | Source runs default to Wasmi. Artifact runs choose the engine by format. |
| R | [Dependency memory](language/package-dependencies.md#dependency-memory) | Verify mixed graphs, metadata and isolated calls in Core and Component builds. |

## Core, embedded resources and hosts

The current round covers host-independent data processing, compile-time
resources, explicit native capabilities and browser/Worker execution.
See the [Core review](language/core-capability-review.md) and
[embedded host contract](compiler/embedded-hosts.md) for scope and evidence.
Verify shared Core artifacts across hosts with identical inputs and hashes.
Record unsupported capabilities and resource limits with the host tests.
The [native event host](agents/native-platform-host.md) and the browser
share a bounded subset of the scalar event protocol. See the
[application matrix](../crates/memobits-runner/platform/README.md#what-runs-where)
for implementations and platform limits. The [Web platform](../crates/memobits-runner/web/platform/README.md) adds an application builder and scoped browser services using the existing custom import contract.
The [source libraries](../libraries/README.md) provide local HTTP and game
workflows on these host boundaries. Production deployment remains outside
the demonstrated scope.

## Core and Component delivery

The checkboxes record the scope of each delivery step. See the [current CLI](../crates/memobits-cli/README.md)
for commands that work today.

### M · Shared ABI

- [x] M1 · [One Core Wasm emitter](compiler/architecture.md#shared-export-abi)
  takes application or library roots and an explicit export ABI. Share
  primitive mappings, error field types and enum case descriptions.
- [x] M2 · Extend that model to one export plan for strings, lists, records,
  enums, arrays, options and outcomes. Include ownership, layout limits,
  required memory hooks and cleanup. Keep Core and Component layouts distinct.
- [x] M3 · Remove obsolete ABI readers, unversioned Component host imports and any
  remaining legacy manifest paths. Keep current-version checks, malformed
  data tests and explicit rejection of unsupported versions. Replace
  compatibility fixtures with current contract tests in the same change.

### N · Result transport

- [x] N1 · Add owned UTF-8 results to Core entries with range, encoding,
  allocation and cleanup checks on Wasmi and Wasmtime.
- [x] N2 · Exercise supported lists, records, enums, tuples, fixed arrays,
  nested options and outcomes against the same type plan. Compare values,
  traps and bounded memory behavior. Keep unsupported borrowed results,
  closures and recursive shapes gated pending an explicit contract.

### O · Host profiles and capabilities

- [x] O1 · Expose all CLI services exclusively under `host::cli`.
  Keep `[host.cli]` as the manifest profile and `core` freestanding.
  Resolve services independently of output format and engine. Importing
  a module or selecting the profile grants no access.
  - Group stream operations under `io`, including `write`, `writeln`,
    `print` and `println`. Preserve every signature in the [console table](../crates/memobits-core/src/host.rs),
    including `flush(stream: u32)` (1 for stdout, 2 for stderr), terminal
    queries, permission checks, raw bytes and sized buffer operations.
  - Group named file operations under `fs`. Map existing reads to `read`
    and creation to `create`. Add `delete`, `move` and `rename` with
    explicit grants. Test denied operations and both endpoints of transfers.
    Existing create-only grants must never authorize destructive operations.
  - Group wall and monotonic clocks under `time`, keeping `unix_ms` and
    `elapsed_ns`. Retain the APIs of `env`, `http`, `random`, `args` and
    `custom`. Test grouped imports such as `use host::cli::{io, fs, args};`.
- [x] O2 · Complete Component adapters for console text, argument and
  environment values, file contents, HTTP bodies and registered callbacks.
  Check required, optional and denied calls before exposing resources.
- [x] O3 · Migrate examples, guide, Masterclass, templates and fixtures to
  `host::cli` submodule imports. Remove host `extern fn` declarations once every existing
  operation has an equivalent. Keep a diagnostic for obsolete syntax.

### P · Packaging

- [x] P1 · Bind package dependencies through the common plan. Validate
  identities, imports and permissions before instantiation. Component
  package links use [direct calls and owned transfers](language/component-model-contract.md#linking-local-packages).
- [x] P2 · Emit a sibling `.wit` for Components from the same interface
  used for encoding. Decode and compare the world in tests. Publish Wasm,
  WIT and JSON together and preserve prior outputs on failure. Core builds
  emit Wasm and JSON. Avoid stale generated WIT when switching formats.

### Q · Commands and engines

- [x] Q1 · Make `mb build` produce a Component and WIT. Use `mb build --core`
  for a standalone module. Remove `--component`. Keep test modules on Core.
- [x] Q2 · Keep source `mb run` and `mb test` on Wasmi by default. For
  `mb run FILE.wasm`, inspect the binary encoding. Use Wasmi for Core
  and Wasmtime for Components. Preserve explicit Wasmtime selection for
  Core. Remove `exec` from both command surfaces and migrate all callers.
  A light runner must diagnose an unavailable Component engine before
  execution. Never retry a failed invocation on another engine.
- [x] Q3 · Recheck clean installs, examples, language guide, Masterclass,
  CI scripts and release smoke tests on both feature configurations.

### R · Dependency memory

- [x] R1 · Resolve each dependency to internal or isolated memory, independently of bundling. Check aliases, locks, JSON and both output formats.
- [x] R2 · Generate Component adapters for owned strings, lists, arrays, records and enums. Verify nested packages, fixed and growable heaps, cleanup and unsupported signatures.

## Completed phases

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
- [x] H6 · [Source dependency loading](development/source-loading.md)
  shares export validation within a graph and reuses it through lock
  checking, compilation and editor diagnostics.

### I · Compiler optimization

The [optimization sequence](#compiler-decision-gates) uses the H verification
suite and baselines. The five manual switches remain available. The
[automatic planner](compiler/optimization-planner.md) selects a wider
set of verified rules under a separate opt-in policy. Its
[static cost model](compiler/optimization-planner.md#cost-model) weighs
estimated guest work and artifact size against compiler effort.
[Profile-guided builds and incremental planning](compiler/profile-guided-optimization.md)
reuse per-function evidence and optionally weight operations by measured
entry counts. Compare compilation cost as well as execution before changing defaults.

### J · Core and standard library

- [x] J1 · [Core integer evaluation](compiler/core.md#follow-up-criteria)
  now serves source constants and optional IR folding at all eight widths.
- [x] J2 · [Portable application contracts](compiler/core.md#portable-application-contracts)
  cover calendar arithmetic, Base64, JSON output, map and fold on both engines.
- [x] J3 · [Index and collision measurements](compiler/research.md#index-measurements)
  cover both engines and memory policies. Retain linear Core maps and their
  owner-returning refusal contract.
- [x] J4 · Compare [shared algorithms and application protocols](compiler/core.md#shared-algorithms) with direct loops, including refusal and callback ordering.
- [x] J5 · [V3 Core integration](development/core.md) covers streaming formats, fallible growth, dense hash storage, Unicode, errors, math and UTC.

### Host capabilities

**Phase K · Host services and embedding** builds on the [console boundary](compiler/architecture.md#host-calls).
Core describes callable operations in Rust. The runner fixes grants at
startup, `memobits-host` provides native services and the runtime links
engine callbacks. Do not embed guest source to implement a host API.
`cli` selects a target. `console` is a capability. The CLI supports `use host::cli::io;`.
Request `wall` and `monotonic` independently for timestamps and elapsed time.

| Work | Scope and acceptance |
| --- | --- |
| K1 ✓ | [Native provider v1](language/artifact-header.md#native-provider-v1) checks startup grants, dependency identities, locator integrity and transitive access. |
| K2 ✓ | [Console namespace](language/builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole), and target diagnostics use the selected provider. O3 removed source host declarations. |
| K3 ✓ | [Native streams](language/builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole), raw bytes, flushing, terminal detection and [guest exit status](../crates/memobits-cli/README.md#guest-exit-status). |
| K4 ✓ | [Process inputs](language/builtins-and-stdlib.md#process-inputs) snapshot UTF-8 arguments and explicitly named environment variables. |
| K5 ✓ | [Named files](language/builtins-and-stdlib.md#named-files) separate input snapshots and create-only outputs with independent quotas. |
| K6 ✓ | [Clocks and randomness](language/builtins-and-stdlib.md#clocks-and-randomness) have separate grants and reproducible scripted providers. |
| K7 ✓ | [Embedding SDK](../crates/memobits-runner/README.md) registers typed callbacks, checks the entire dependency graph and releases launch resources. |
| K8 ✓ | [Scoped HTTP](language/builtins-and-stdlib.md#scoped-http) supports bounded asynchronous GET through an embedding adapter. [Scripted requests](../crates/memobits-cli/tests/http_host.rs) exercise completion, cancellation and an in-memory router. |
| K9 ✓ | [Versioned WIT host imports](language/component-model-contract.md#host-imports-v1), strict version checks, rejected signatures and a WASI comparison. |
| K10 ✓ | [Browser frame prototype](../crates/memobits-runner/web/README.md) compares native grants, repeated calls and cancellation in Chromium, Firefox and WebKit. |
| K11 ✓ | [Five notes](../crates/memobits-runner/web/README.md#five-notes) exercises canvas, audio and keyboard and pointer input through three application callbacks. |
| K12 ✓ | [Provider conformance](../crates/memobits-runner/README.md#host-conformance) covers raw denials, optional services, EOF, encoding, exhaustion and repeated calls. |

Apply K12 checks as each service lands. A missing required grant prevents
startup. An optional denial returns the declared error through the guest
API. A direct unauthorized import must never perform I/O.

The CLI HTTP service accepts only preassigned destinations. The separate
[native event host](agents/native-platform-host.md) supports policy-granted
loopback listeners. Unrestricted inbound access needs a separate decision.

### L · Stability and 1.0 readiness

- [x] L1 · [Compatibility guarantees](compatibility.md) cover source, manifests,
  diagnostics, package metadata, CLI behavior and supported Wasm boundaries.
- [x] L2 · [Upgrade fixtures](compatibility.md#upgrade-fixtures), malformed input,
  repeated calls, resource caps and cross-engine parity pass on the
  [native platform matrix](../.github/workflows/full-ci.yml).
- [x] L3 · [Clean release builds and installation](compatibility.md#supported-targets-and-installation), examples,
  Masterclass and release smoke tests. Check both default and light binaries.
- [x] L4 · [Application workloads](compiler/verification.md#application-workloads)
  check one HTTP source package with two clients, a fixed-memory solver and a
  seeded VM. Run extended cases separately with one test thread.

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

Optimization defaults are on hold.
Remote package distribution, unrestricted networking, general concurrency
and parallel execution need separate consumer and safety requirements.
[Private owned tasks](language/feature-inventory.md#asynchronous-tasks)
already support cooperative polling. The K work list covers scoped services.

## Decisions and verification that apply across slices

- Preserve bounded fixed-array transport for supported element shapes and
  lengths. Additional array layouts, recursive values, functions and
  borrowed/shared references need explicit external contracts;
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
