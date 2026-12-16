# Compiler Architecture Modernization — agent execution plan

Start with the [ordered work list](../../roadmap.md#work-list) and the
[progress ledger](progress.md). This plan describes how to execute and
verify a package. The [archive through 2026-12-14](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md)
records the original plan and baseline. Check the current revision before
using any historical result. Work on one bounded package per change.

## 1. Objective and authority

Reduce the cost and risk of extending Memobits by consolidating semantic
knowledge, separating compiler responsibilities, making ownership and ABI
contracts explicit, and enabling measured optimizations and a real layered
library. Preserve the existing language and working artifacts throughout the
migration. The result must be simpler to maintain, not merely a larger number
of small files.

Read before modifying code:

- [Repository guidance](../../../AGENTS.md).
- [Current compiler architecture](../architecture.md).
- [language rules](../../language/rules.md) and [feature inventory](../../language/feature-inventory.md).
- [Roadmap](../../roadmap.md) and [collection work](core-and-collections.md#next-steps).
- [Typed IR](../typed-ir.md), [ownership validation](../../../crates/memobits-ownership/README.md),
  [Wasm backend](../architecture.md#backend-reference).
- [Component contract](../../language/component-model-contract.md),
  [package contract](../../language/package-dependencies.md), [artifact output](../architecture.md#artifact-output).
- [Work packages](work-packages.md), [verification contract](verification.md),
  and [progress ledger](progress.md).

The [language rules](../../language/rules.md) remain binding. This plan proposes internal
architecture, not new language semantics. Existing shipped features, accepted
unshipped features, rejected directions, open candidates and future research
must remain distinct. Do not revive rejected lifetime syntax, introduce
implicit copies, silently extend borrowing rules, expose raw pointers, or
invent an attribute syntax as part of a refactor. Further Stage 5 host capability work needs
a specific consumer and the [WP-08a prerequisites](work-packages.md#wp-08a--application-driven-host-capabilities).

## 2. Operating instructions for the agent

1. Fetch the actual main head, PRs and CI; read progress.md and the relevant
   package's prerequisites. Verify the baseline against the live repository,
   not just this planning snapshot. Do not assume a later checkout matches it.
2. Choose the first unblocked item in the relevant roadmap track. Check
   the prerequisites in [open work packages](work-packages.md) and the
   decision gates below. Write a bounded design and acceptance plan
   identifying files, invariants, affected features, and positive/negative
   tests. Research work packages produce evidence and design, not speculative
   production changes. Preserve existing user work and do not force-push.
3. Use a dedicated branch such as `modernize/wp-02a-symbol-ids` from an
   up-to-date main. Split large packages into numbered child packages before
   coding. Each child must be independently reviewable and buildable; a
   temporary compatibility adapter must have an explicit removal package.
4. Capture the relevant before-state. Add missing regression tests before
   changing behavior-sensitive code, implement the smallest coherent change,
   run targeted tests, formatting and the verification gates. Keep a
   failing-first test when practicable. Preserve existing tests and fixtures.
5. Update the ledger with exact commit, test commands/results, parity and
   benchmark evidence, deviations and remaining risk. If language behavior
   changes in an explicitly approved feature package, update the executable
   guide and all affected contracts in the same change.
6. Open a PR for the bounded package. Draft PRs may use Fast CI for iteration;
   a ready PR must pass the unchanged Full CI matrix before merge. Check the
   exact tested head, current base, PR reviews and conflicts. Do not merge
   a failed, cancelled, pending or superseded result. Merge only if explicitly
   authorized by repository owner or the current task; otherwise leave a
   review-ready PR. Recheck main after integration before starting dependents.
7. Continue with the next package only when prerequisites and gates are
   satisfied. If operating interactively, report the current package, commit,
   evidence, blocker and next package. If the environment cannot run a test,
   record that fact; do not claim it passed.

A confirmed correctness/security regression outranks feature work. Do not
disable tests, loosen diagnostics, reduce coverage or alter CI configuration
to manufacture a green status. A genuinely optional engine-only assertion may
be conditionally compiled only if the underlying engine-independent behavior
is still tested in the light configuration. Do not weaken the Wasmi Windows
workaround from PR #18 without a verified replacement.

## 3. Architectural direction

The current high-level pipeline already exists. Preserve its useful crate
boundaries and evolve their internal contracts; do not create all the folders
or registries below in advance. The exact module/crate placement is decided
by WP-01 and dependency measurements.

```mermaid
flowchart TD
    S[Source manager / project graph] --> P[Lexer / parser: AST]
    P --> D[Declaration collection / symbol identities]
    D --> R[Name resolver: bound references]
    R --> T[Semantic analysis: types / interfaces / call selection]
    T --> L[Typed facts / lowering]
    L --> I[Validated typed IR]
    I --> O[Ownership and effect verification]
    O --> X[Optional verified optimization passes]
    X --> V[Revalidate IR and ownership as required]
    V --> W[Wasm layout and emission]
    W --> A[Entry / package / Component adapters]
    A --> H[Wasmi or Wasmtime runtime]
```

The shared semantic contracts provide stable-within-compilation SymbolId,
TypeId and IntrinsicId identities; package-qualified identities remain
distinct across dependency edges. Do not promise persisted ID stability unless
needed by an existing format. The resolver handles scope, imports, visibility
and binding, not arithmetic semantics. Type checking handles types, receiver
access, generics and interface selection. Selected calls and intrinsics are
recorded once as typed facts; lowering consumes facts rather than repeating
name-based semantic decisions. IR and ownership checks remain independent
defense-in-depth gates. The optimizer may not bypass them. Backend layout and
ABI adaptation use explicit representations and checked offsets; runtime
engines implement only the engine-specific host primitives where feasible.
CLI and LSP orchestrate existing APIs rather than reimplement language rules.

Shared registry means a single authoritative semantic identity and metadata
source, not a global mutable singleton, a universal string-keyed object, or a
new registry for every pass. Prefer typed enums, IDs, immutable indexed tables,
small interfaces and per-compilation contexts. Keep parser AST independent of
semantic/backend types. Avoid dependency cycles, blanket dynamic dispatch,
massive context structs, and generic frameworks that have only one consumer.
A well-scoped match over typed operations is fine; not every branch is debt.
Centralize genuinely duplicated rules, not distinct behavior accidentally.

### Intrinsics and operators

A compiler intrinsic is an operation whose semantics cannot currently be
expressed faithfully with safe Memobits code (or whose low-level representation
must be compiler-controlled). Define a canonical identity and explicit
signature/type rule, receiver/argument access, place requirements, ownership
effects, allocation/host effects, trap behavior, constant evaluation rules
where applicable and lowering strategy. Dynamic rules may use typed handlers;
metadata tables need not pretend every operation is a fixed signature.
Unknown IDs and unsupported forms fail closed. Existing built-in name
shadowing and lookup precedence must remain unchanged. Preserve diagnostics
and source spans. Do not give the general user access to unchecked memory.

Separate primitive arithmetic (checked Wasm emission) from interface-driven
nominal operator overloads. Centralize mapping from token/operator to
interface/method/receiver mode, candidate selection, ambiguity and visibility
logic without replacing built-in arithmetic with slower generic calls or
altering operator evaluation order.

### Layout and boundary semantics

Distinguish internal memory layout, private entry metadata, package metadata
and WIT canonical layout: they are not interchangeable. Share only genuinely
identical calculations or shape traversal rules. Keep explicit policies for
copy/transfer/borrow/rehome/release, padding, checked lengths and alignments,
enum active payloads, nested options and invalid input. Preserve existing
supported limits and backward-compatible metadata decoders. A common
descriptor/plan may emit specialized code at compile time; do not introduce
a per-value interpreter or dynamic dispatch overhead unless measured and
approved. Revalidate ownership, provenance and cleanup on every boundary.

### Core / alloc / platform

Separate three questions when reviewing library code.

1. **How is a name available?** `List<T>` and `Box<T>` are Core types.
   Their legacy imports still work. The [collection inventory](core-and-collections.md#list-backed-core-collections)
   distinguishes embedded names from explicit source dependencies.
2. **What storage does this operation need?** Literal reads and fixed
   arrays can avoid allocation. Their elements or initializers may allocate.
   Owned String growth, List storage, Box payloads and owned closure
   environments can use the guest allocator in either memory mode.
   With `allocator = "fixed"`, use the fixed reusable pool and emit no
   `memory.grow`. Check refusal and trap behavior against the
   [memory rules](../../language/rules.md#11-memory-and-platform-layers).
3. **What does the host provide?** Neither memory mode grants access to a
   host service. Keep initialization, storage and host imports independent.

Physical library layering remains behind DG-2. Use deterministic, versioned
discovery for compiler-provided sources. Keep ordinary language checks in
force and reserve private intrinsics for explicitly audited operations.
Prevent user packages from impersonating reserved modules. Keep allocation,
ownership enforcement, layout, arithmetic and unsafe byte access in Rust
until proof and measurement justify moving them.

## 4. Sequence and gates

Use the [roadmap](../../roadmap.md#work-list) for task order. Keep
regression tests when moving the implementation they cover.

- **DG-1** authorized the measured architecture work in Phases 1–4.
  [Earlier records](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md) include the local
  verification of those packages. Some FW-07 findings remain open.
- **DG-2** requires an explicit owner decision backed by baseline
  measurements (WP-01c) or a duplication finding (WP-01b/01d). Phases
  5 and 6 stay deferred until then. Check the
  [package dependencies](work-packages.md) before sequencing work.
- **Later work** follows the applicable language decisions and consumer
  requirements. If evidence or prerequisites are missing, record the
  unresolved decision and revisit it when those conditions change.

## 5. Completion

The [WP-09 report](final-report.md) compares the work list branch with
its main baseline and records verification and remaining risks.

The program is complete only when all mandatory packages are verified, every
deferred candidate has an explicit status and reason, no temporary adapter
remains without an owner/removal plan, main is green, and the final report
compares measured code duplication, build time, artifact size, guest execution
and memory against the recorded baseline. A new directory tree or passing
one-platform tests alone does not constitute architectural completion.
