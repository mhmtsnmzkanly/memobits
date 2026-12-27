# Semantic analysis and editor audit

See [Phase 4](phase-4.md) for semantic analysis and [Phase 7](phase-7.md) for editor revisions. Line references below describe the original audit.

Baseline source revision `fb71d178aae27cb99a86d72d9e15fe4d2a572e2a`. Findings below distinguish observed code structure from proposed changes. No language or compiler behavior changes are included.

## Current boundaries

* The compiler request carries a package compilation, target and source overlays. Resolution owns source text, syntax and diagnostics. Checking lowers and then runs ownership checks. The editor has a separate error recovery path that can recheck types and lower again. See [compiler entry points](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-compiler/src/lib.rs#L13-L46) and [editor diagnostics](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-compiler/src/lib.rs#L49-L93).
* [Resolution](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-resolve/src/lib.rs#L42-L70) retains canonical package identities, module imports, preludes, symbols and diagnostics. [Source overrides](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-resolve/src/lib.rs#L494-L524) allow unsaved buffers. The resolver also enforces reserved provider paths. Cache keys must include target, package identity, dependencies and visibility rules.
* The [type checker](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L11598-L11612) constructs a shared nominal type table and checks bodies with per-module environments. [Specializations](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L12320-L12346) are demand-driven and bounded. [Typed facts](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types/facts.rs#L108-L149) retain expression types, local IDs, selected paths and addresses into the same syntax tree. Those addresses are valid only for that tree's lifetime.
* [Lowering](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/lower.rs#L278-L306) consumes the facts to produce typed control-flow IR. Error recovery can skip poisoned functions and their dependents, with at most four lowering attempts [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/lower.rs#L309-L363). This recovery program is never executable.
* [IR](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ir/src/program.rs#L34-L60) stores indexed locals, values, blocks and nominal types. [Structural validation](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ir/src/validate/mod.rs#L21-L30) explicitly is not a complete dominance or ownership proof. [Ownership](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/lib.rs#L12-L24) validates once within `check_ownership`, then checks moves and loans independently. Move availability uses a work queue and per-block slot vectors [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/lib.rs#L101-L142).
* The [loan pass](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/mod.rs#L79-L135) computes reachability, liveness, provenance and per-instruction active loans. A distinct [pass verifier](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-compiler/src/passes.rs#L66-L85) checks dominance for optimization candidates. Empty pass selections bypass candidate cloning [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-compiler/src/passes.rs#L15-L30).
* The editor handles document changes and publication synchronously [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/lsp.rs#L274-L299). Each publication checks all roots, reparses each document and publishes diagnostics [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/lsp.rs#L649-L683). Each root reloads the project, prepares external sources, loads the graph and checks a fresh compiler request [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/lsp.rs#L745-L787). Request cancellation support exists separately [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/lsp.rs#L68-L98).

## Opportunities by subsystem

1. **Measure and index local lowering lookups.** `local_at` and `local` linearly search all function locals [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/lower.rs#L1411-L1425). Repeated binding lookup can therefore grow quadratically with local count. A per-function address-to-ID map can be built with the existing expression maps [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/lower.rs#L1096-L1106). Preserve identity and fail on duplicate addresses. Compare IR and diagnostics before accepting.
2. **Share immutable semantic environments.** The per-module checker clones global templates, signatures and IDs [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L11909-L11926). Specialization checkers repeat these copies and environment installation [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L12379-L12409). Borrow immutable maps or use shared ownership with explicit mutation boundaries. Scope visibility and specialization identity must remain unchanged. The registry already deduplicates specializations [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types.rs#L142-L151).
3. **Index type instances.** Nominal enum and generic instance lookup scan a vector [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types/typetable.rs#L318-L330) and [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types/typetable.rs#L1750-L1765). Tuple lookup also scans [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-analysis/src/types/typetable.rs#L395-L409). Keep the vector as the stable ID authority and add an index keyed by semantic identity. Test alias equivalence, recursive instantiation and deterministic IDs. Do not key by display spelling alone.
4. **Reduce loan dataflow copying.** Provenance clones all inputs, loan infos and delivery flags on each whole-graph iteration [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/provenance.rs#L456-L506). Liveness uses whole-graph iterations and stores before/after vectors per instruction [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/liveness.rs#L220-L252), [here](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-ownership/src/loans/liveness.rs#L306-L311). Consider a change-driven work queue and compact bitsets after measuring reference-heavy programs. Preserve monotonic joins, loop convergence, partial-place overlap and diagnostic order. Provenance's global info changes can affect more blocks than a simple successor queue suggests.
5. **Reuse editor work conservatively.** Start with unchanged source snapshots and project graph caching, then reuse parsed trees with explicit ownership and invalidation. A source edit can alter exported types, extensions, constants, imports and transitive dependencies. Invalidate on manifests, disk changes and package changes as well as overlays. A revisioned dependency graph is needed before selective typechecking. Avoid caching facts by raw AST address across reparses. Coalesce publication only if client-visible version and diagnostics semantics remain correct.

## Counterevidence and risks

The existing move pass already uses a change-driven queue. Many indexed IDs and hash maps are already in use, including expression lookup during lowering. The type table has an explicit stable ID order, cached aliases and specialization limits. The compiler's successful path avoids the editor's extra recovery checks. A single large function and a many-module project stress different costs. Scalar-only programs do not establish loan-analysis cost. No proposed data structure is justified solely by source size.

The loan pass intentionally tracks parents and roots across references and joins. Changing its convergence schedule or representation can change diagnostics even when accepted programs behave identically. Validation is not a substitute for dominance, ownership or backend verification. A checker may depend on the order in which specializations and IDs are allocated. Shared mutable type interning needs careful borrow and recursion handling.

## Acceptance gates

Use the [verification contract](../verification.md) and [typed IR contract](../typed-ir.md). Compare baseline and candidate on identical sources, toolchain and features. Check diagnostic codes, spans, ordering and related information on invalid sources, including mixed type and ownership errors, unsaved overlays and stale editor versions. Compare emitted Core and Component artifacts, runtime behavior, traps, cleanup, exports and metadata. Exercise move, borrow, share, loops, branches, closures, generics, package imports and fixed/allocated memory. Run package tests for analysis, resolve, ownership, IR, compiler and CLI and the repository's required compiler CI gates before shipping.

Measure both many-function and one-function ownership workloads at several sizes. Record cold open and serial edit p50/p95 with the same binary profile, machine and source snapshots. Include invalid-input recovery and multi-module projects before claiming editor improvements. Report allocation and memory alongside latency. Reject changes that regress correctness or materially worsen ordinary small programs.

## Baseline measurements

The default release `mb` was built at the baseline revision with `cargo build --locked --release -p memobits-cli -p memobits-runner --bins --example web_descriptor`. Measurements ran serially under the shared audit lock on Linux. Times include the client frame and diagnostic publication. Each open has ten samples and each edit has thirty samples. The ten-open p95 is the largest sample and should be treated as a coarse observation.

| Shape | Count | Open p50 / p95 (ms) | Edit p50 / p95 (ms) |
| --- | ---: | ---: | ---: |
| Scalar functions | 10 | 0.902 / 1.156 | 0.473 / 0.694 |
| Scalar functions | 100 | 2.358 / 2.802 | 1.471 / 1.642 |
| Scalar functions | 300 | 6.789 / 8.145 | 4.476 / 5.376 |
| Moved strings and branches | 10 | 2.648 / 2.978 | 1.558 / 1.906 |
| Moved strings and branches | 100 | 150.817 / 157.311 | 102.446 / 108.830 |

The release ownership probe uses the same source revision. Values are
p50 / p95 in milliseconds over twelve trials. With twelve samples the
nearest-rank p95 is the maximum. Repeat the 202 ms high observation
before treating it as a stable tail latency.

| Shape | Count | Validation and loans | Validation, moves and loans |
| --- | ---: | ---: | ---: |
| Scalar functions | 10 | 0.018 / 0.023 | 0.018 / 0.029 |
| Scalar functions | 30 | 0.051 / 0.057 | 0.053 / 0.075 |
| Scalar functions | 100 | 0.180 / 0.199 | 0.192 / 0.272 |
| Moved strings and branches | 10 | 0.934 / 1.167 | 0.927 / 1.001 |
| Moved strings and branches | 30 | 7.274 / 9.689 | 7.229 / 9.863 |
| Moved strings and branches | 100 | 89.870 / 96.519 | 90.411 / 202.323 |

The release loan path accounts for substantial work even without the
move check. Times include structural validation in both public entry
points. Inputs combine strings, branches and numerous local slots, so
the measurements do not isolate any particular data structure. These
are synthetic shapes, not production latency estimates.

## Reproduction

```sh
cargo build --locked --release -p memobits-analysis --example ownership_cost
python3 -B docs/compiler/refactor/semantic-ownership.py target/release/examples/ownership_cost --sizes 10 30 100
```

The [ownership harness](semantic-ownership.py) uses the existing [ownership cost example](../../../crates/memobits-analysis/examples/ownership_cost.rs). Run it with the matching built example binary and `--sizes 10 30 100`. The example loads and lowers once per project, then alternates `check_loans` and `check_ownership`. It discards three warm-up trials and records twelve samples in microseconds. The complete check includes IR validation, moves and loans, so subtracting the first timing is not a reliable isolated move measurement. Generated inputs contain no cross-module imports or generics.

Both harnesses target Linux and impose a 2 GiB address-space limit on child processes and a 120 second timeout per process. Ownership-shaped inputs are capped at 100 statements. An initial unguarded debug run at 300 statements was stopped after more than 85 seconds with the server near 750 MiB RSS. Larger cases require a separately reviewed resource budget.

The [latency harness](semantic-latency.py) generates temporary projects and rejects stderr and checks that every published diagnostic set is empty. Open latency starts at the didOpen frame after initialization, and includes framing and publication. Each open uses a new server process with warm OS caches. Edit latency measures serial full-text changes in one server. It does not measure process startup or concurrent burst behavior. The ownership shape uses moved strings and branches; the functions shape uses independent scalar functions.

Run `python3 docs/compiler/refactor/semantic-latency.py /absolute/path/to/mb --sizes 10 100 300 --opens 10 --edits 30` with a pinned binary and record its build profile. The existing [editor profile](../tools/editor_profile.py) exercises bursts, stale versions, errors and cancellation using an `editor-timings` build. Its feature configuration differs from a default build.
