# Memobits roadmap

## Work list

Focus on the existing crates. Measure compile and execution costs separately,
preserve deterministic diagnostics and output, and test the same programs on
both engines. See the [performance checks](compiler/refactor/README.md) and
[verification contract](compiler/verification.md).

| Question | Source of truth |
| --- | --- |
| What works today? | [Language rules](language/rules.md), [feature inventory](language/feature-inventory.md) and [known limits](language/known-limits.md) |
| What is left before distribution? | [Readiness](development/readiness.md), [human trials](development/alpha.md#running-a-human-trial) and [beta decisions](development/beta.md) |
| What must a change preserve? | [Compatibility](compatibility.md), [compiler architecture](compiler/architecture.md) and [verification](compiler/verification.md) |
| How do I measure a change? | [Tools](compiler/tools/README.md), [incremental builds](development/syntax-reuse.md) and [application checks](development/maturity/README.md) |

## Compiler scaling experiments

Track the following experiments after the [module graph comparison](../benchmarks/development/application-checks/README.md#module-graph-comparison).
Keep stable source IDs, diagnostics, dependency visibility, ownership, and
artifact bytes as acceptance gates. For each experiment, retain the old
implementation as a test oracle until equivalence is established. Reject a
repeatable regression on the tiny control or real applications unless its
trade-off is explicitly approved.

1. **P0 · Resolution.** [Fixed-body probes](../benchmarks/development/application-checks/README.md#fixed-body-dependency-and-loan-probes)
   isolate shared edges, direct imports and deep aliases. Each reachable
   source was already read once. Share Core fallback names within one
   resolution and classify provider conflicts once per module. The cyclic
   diamond tests cover visibility and incremental diagnostics. Directory
   traversal and reference checking remain separate costs. Revisit name
   interning only with evidence that string comparisons dominate.
2. **P1 · IR and loan costs.** [Boundary replay](../crates/memobits-ownership/README.md)
   stores one live row and reversible changes within each block. Dense rows
   remain the test oracle. Long capture suffixes use a consuming-use index,
   retaining the original eligibility checks. Remaining questions include
   block-level fixed-point memory, scans of many active loans and the
   break-even point for small capture lists. Compare
   [sparse liveness](https://rustc-dev-guide.rust-lang.org/borrow-check/region-inference/constraint-propagation.html)
   and [worklists](https://clang.llvm.org/docs/DataFlowAnalysisIntro.html)
   if measurements show material residual costs.
3. **P2 · Many small functions.** See the [measurements and limits for P2–P5](../benchmarks/development/application-checks/README.md#function-count-and-signature-diversity).
   Hold instruction count constant while varying
   function count and signature diversity. Record per-function setup, pass
   invalidations and encoding time. Compare adjacent pass grouping with
   selective analysis reuse using [LLVM pass management](https://llvm.org/docs/NewPassManager.html).
   Use repeated process pairs in both starting orders following
   [LLVM benchmarking guidance](https://llvm.org/docs/Benchmarking.html).
   Keep timing observations separate from deterministic operation counts.
4. **P3 · Incremental break-even.** Compare no cache, exact hits, body edits,
   public signature changes, moved source IDs, changed assets and failed
   edits in [the edit matrix](../benchmarks/optimizer/edit_matrix.py).
   Measure hashing, validation, serialization, reads and writes separately.
   Compare [red-green evaluation](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html)
   with [change pruning](https://cr.bazel.build/designs/skyframe.html).
   Reuse only with complete tracked inputs and a matching compiler/target.
   Invalidate on unknown inputs and compare diagnostics and bytes to a fresh
   process. Estimate the hit rate needed to recover miss overhead per shape.
5. **P4 · Peak memory.** Use [Massif](https://valgrind.org/docs/manual/ms-manual.html)
   separately from timing runs to identify overlapping AST, checked facts,
   IR and encoding buffers. Compare earlier release and bounded scratch
   reuse. Test one large function followed by many tiny ones. Keep original
   source mapping and Component declarations until their last consumers.
6. **P5 · Guest execution.** Split startup, initialization, first call, steady
   state and host transfer costs. Use [Wasmtime profiling](https://docs.wasmtime.dev/examples-profiling.html)
   and separate cold and warm Chromium runs given [V8 tiering](https://v8.dev/blog/liftoff).
   Compare Wasmi and Wasmtime on the same Core artifact. Check RGB pixels,
   Gelgit state, traps, fixed memory and resource cleanup. Require guest
   evidence before changing generated instructions.

## Local development checks

- Compare [source layouts](compiler/tools/README.md) and the
  [100-edit replay](development/syntax-reuse.md) before changing cache policy.
- Rehearse [local source and binary packages](../benchmarks/development/packages/README.md)
  before changing export support. Optional lists and callbacks remain limited.
- Run the [application checks](../benchmarks/development/application-checks/README.md)
  and the [PNG and Worker checks](../examples/data/png-tool/README.md).
  A short service soak does not establish overnight stability.
- Keep optimization opt-in. Use the [measurement controls](compiler/refactor/README.md)
  to separate cold launch, static instruction counts and sampled execution.
  The human trials and compatibility decisions above are still open.

## Core and Component delivery

The [shared emitter](compiler/architecture.md#shared-export-abi) supplies
Core Wasm for both paths. Keep the [Component contract](language/component-model-contract.md),
[artifact metadata](language/artifact-header.md) and [package memory rules](language/package-dependencies.md#dependency-memory)
in sync with the implementations. Check failures and cleanup in addition to
successful results. Stable ABI and Web scope remain [open decisions](development/abi-web-candidates.md).

### J · Core and standard library

Use the [Core inventory](compiler/core.md), [API reference](language/builtins-and-stdlib.md)
and [application tests](development/core.md) to assess coverage under fixed
and growable memory. Keep Core independent of the host.

### Host capabilities

Check explicit grants, refusal and cancellation against the
[native and browser matrix](../crates/memobits-runner/platform/README.md#what-runs-where)
and the [embedded host contract](compiler/embedded-hosts.md).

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
already support cooperative polling. See [host capabilities](#host-capabilities) for scoped services.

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
