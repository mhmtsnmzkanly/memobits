# Package boundaries and validation cost

See [Phase 5](phase-5.md) for package transfer, [Phase 5.1](phase-5-1.md)
for rollback and [Phase 7](phase-7.md) for validation and erasure.

Scope is the committed Rust workspace at `fb71d178`. Run these from the root.

```sh
python3 -B docs/compiler/tools/review.py a56f6f77 fb71d178
python3 -B docs/compiler/refactor/overlap.py fb71d178
```

## Dependency review

| Metric | a56f6f77 | fb71d178 |
| --- | ---: | ---: |
| Rust files under crate src directories | 227 | 233 |
| Lines including comments, blanks and inline tests | 124,259 | 128,318 |
| Rust source bytes | 4,745,302 | 4,898,923 |
| Direct local dependencies | 52 | 52 |

The [inventory](../tools/review.py) counts path dependencies in ordinary
dependency tables. It excludes third-party dependencies, integration tests,
the browser SDK and generated guest programs. Unchanged edge counts do
not imply unchanged build cost. The runner added HTTP, socket and storage
dependencies in its [manifest](../../../crates/memobits-runner/Cargo.toml).
Measure their contribution with matched features before proposing feature
splits. In particular, disabling Wasmtime does not remove native services.

Of 16 packages, the CLI has 13 outgoing local dependencies and zero incoming.
That is reasonable for the executable assembling compiler and runtime features.
The review target is *which decisions live there*. The [project command](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/project_commands.rs#L236)
chooses analysis depth and assembles the pass list. [Test builds](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/compiler.rs#L651)
and [external source builds](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/external_sources.rs#L140)
also orchestrate lowering and emission. Preserve distinct type-only, check,
test, library and application modes. Extract pass selection into a pure
function near [passes](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-compiler/src/passes.rs#L16)
when another caller needs it. Keep file discovery, artifact publication,
printing and host grants with the client. The existing empty-pass path
avoids the pass candidate clone. Moving it behind an unconditional clone
would regress the default path.

Keep the four leaf packages Core, host, entry ABI and package ABI independent
of the CLI and engines. Diagnostics is also a leaf and has nine direct
consumers. Changing diagnostic ordering, severity or source spans is a
cross-client change even when the compiler still accepts valid programs.
Use a dependency check to reject new Core-to-runner or IR-to-CLI edges,
without imposing an arbitrary total edge limit.

## Where shared rules can drift

[The overlap probe](overlap.py) strips leading and trailing whitespace,
counts 12-line windows longer than 260 characters occurring exactly twice
in different Rust source files, then finds the longest contiguous match
per shortlisted pair. It skips tests.rs and tests subdirectories. Inline
tests and comments can still match. Windows overlap, so the first number
is a ranking signal, never a count of removable lines.

| Pair and starting lines of longest match | Windows | Longest lines | Decision |
| --- | ---: | ---: | --- |
| [Wasmi](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L1436) and [Wasmtime](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmtime_engine.rs#L1068) | 179 | 75 | Share the order of releasing temporaries, borrowed inputs and results on call failure. Test trap and successful borrowed returns before extracting. |
| [Wasmi bridge](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmi_bridge.rs#L249) and [Wasmtime](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmtime_engine.rs#L1758) | 24 | 33 | Keep engine accessors local. Identical-looking calls require different store types. |
| [Record](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/component/record_adapter.rs#L464) and [variant](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/component/variant_adapter.rs#L347) | 8 | 20 | Review emission signatures together. A common signature alone does not justify a new abstraction. |
| [Inherent](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L5949) and [interface calls](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types/interfaces.rs#L239) | 6 | 19 | Share construction of selected receiver signatures after resolution, preserving lookup and error context. |
| [Component record](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/component/record_adapter.rs#L3203) and [Core layout](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/layout.rs#L74) | 4 | 16 | Compare empty, unit, homogeneous and heterogeneous payloads with one table of expected acceptances. Share a predicate only for identical type rules. |

## Validation cost and coverage

The [documentation suite](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/examples_documented.rs#L192)
runs check, source execution, build, artifact execution and tests for each
of 66 projects. The [formatter suite](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/s5_fmt.rs#L242)
formats a scrambled copy twice and compares original and formatted execution
and tests. That is 726 planned CLI invocations on successful paths across
these two loops, with 132 common original-source run/test invocations.
This count follows from the loop bodies. It does not imply 132 identical
process environments or a proportional time saving.

First record time per project and command. These loops run in separate
Cargo integration binaries. A process-local cache cannot eliminate the
overlap. Prototype a combined project-by-project harness with a common
original-source run and standalone entry points for both checks. Key any
shared outputs by source tree, dependencies, resources, profile, flags and
binary revision. Reuse only successful immutable original-source outputs
when cwd, input, environment and grants match. Keep independent artifact
execution, formatting checks, stderr and exit status comparisons, fresh
process determinism checks and negative tests. Reject a change that masks
nondeterminism, breaks standalone test selection or makes test order matter.
Do not parallelize heavy workloads as a substitute for reducing work.

The [differential corpus](../differential-generation.md) already covers
32 seeds and bounded invalid and mutated cases. Extend the independent
expected-value generator with method/closure nesting, fallible owner moves,
fixed-memory exhaustion and capability lifecycle transitions. Minimize
a failing seed into a stable regression. Cover messages arriving after
cancel, resource ID reuse and partial cleanup with explicit barriers.
Check both a real application and a small synthetic case. Engine agreement
alone misses identical front-end mistakes. An ignored workload requires
its own run. The [Full CI matrix](../../../.github/workflows/full-ci.yml)
checks multiple OS and feature combinations but does not execute the
Chromium platform suites. Preserve separate browser acceptance evidence.

## Independent review findings

The second review checked the measurement code, the committed baseline
and the initial reports independently. It changed three priorities.

* [Running tests](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/testing.rs#L22)
  creates a module to [enumerate exports](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L275)
  then calls [the engine driver](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L354)
  once per selected export. The 412-test guide therefore reaches 413
  top-level module constructions on the successful unfiltered path.
  This is a source count. Some engine work may be lazy. Prepare a module
  per command before attempting cross-process result reuse. Enumeration
  and execution currently use different configurations. Preserve fuel
  metering, custom sections needed for diagnostics, test ordering, filter
  semantics and per-test isolation.
* [Loan checking](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/mod.rs#L98)
  clones state per instruction and computes active loans before and after.
  In [backward liveness](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/liveness.rs#L306),
  adjacent instructions within a reachable block share a boundary.
  Test that invariant before sharing storage. Preserve the distinct
  terminator state and branch argument mapping. Start here before
  rescheduling the whole fixed-point computation.
* A successful default project build validates structure in
  [lowering](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/lower.rs#L859),
  [the backend](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L384) and
  [ownership](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/lib.rs#L41).
  Measure the cost of these calls independently. A borrowed validation
  result must be tied to an immutable program revision and become unusable
  on mutation. Preserve separate errors for malformed public inputs and
  revalidate after each pass. The [emitter](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L449)
  also calls [function value erasure](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/function_values.rs#L90),
  which clones the program even with an empty pass list. A borrowed fast
  path needs proof that no reachable or exported signatures, aggregate
  fields, locals, values or indirect calls require rewriting.

The review also separated type checking from ownership, rejected a
process-local cache spanning independent test binaries, checked the
allocation-counting scope and corrected browser timer boundaries.
No proposal here authorizes skipping validation or sharing guest instances.
