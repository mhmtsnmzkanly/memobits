# Compiler Architecture Modernization — agent execution plan

Status: proposed implementation program, authorized for planning on 2026-12-06.
Planning baseline: main at `98e930665075914c446cf4a1e4117ab5c0e54710` (PR #18).
No implementation work package is complete merely because this plan exists.
This is the entry point for an autonomous coding agent. Execute one work
package (WP) at a time, in dependency order, not the whole program in one diff.

## 1. Objective and authority

Reduce the cost and risk of extending Memobits by consolidating semantic
knowledge, separating compiler responsibilities, making ownership and ABI
contracts explicit, and enabling measured optimizations and a real layered
library. Preserve the existing language and working artifacts throughout the
migration. The result must be simpler to maintain, not merely a larger number
of small files.

Read before modifying code:

- [Repository guidance](../../AGENTS.md).
- [Current compiler architecture](../architecture.md).
- [Accepted language decisions](../design/decisions.md) and [feature inventory](../design/feature-inventory.md).
- [Roadmap](../roadmap.md) and [remaining work](../remaining-work.md).
- [Typed IR](../design/typed-ir.md), [ownership validation](../design/ownership-validation.md),
  [interface architecture](../design/interface-architecture.md), [Wasm backend](../design/wasm-backend.md).
- [Component contract](../design/component-model-contract.md),
  [package contract](../design/package-dependencies.md), [artifact output](../design/artifact-output.md).
- [Previous CLI modernization](../cli-modernization.md), [development log](../history/development-log.md).
- [Work packages](work-packages.md), [verification contract](verification.md),
  and [progress ledger](progress.md).

The decisions document remains binding. This plan proposes internal
architecture, not new language semantics. Existing shipped features, accepted
unshipped features, rejected directions, open candidates and future research
must remain distinct. Do not revive rejected lifetime syntax, introduce
implicit copies, silently extend borrowing rules, expose raw pointers, or
invent an attribute syntax as part of a refactor. Stage 5 is not declared
complete; its optional new host capability work is deferred behind the
modernization gates by this proposed sequencing.

## 2. Operating instructions for the agent

1. Fetch the actual main head, PRs and CI; read progress.md and the relevant
   package's prerequisites. Verify the baseline against the live repository,
   not just this planning snapshot. Do not assume a later checkout matches it.
2. Choose the first unblocked WP. Write a bounded design and acceptance plan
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

The existing layer decision is authoritative: core is available without a
guest heap, alloc is optional, platform is explicitly granted host access.
The proposed physical library uses library/core and library/alloc (and only
later a platform/std facade if approved). No new source spelling is assumed.
There is one source `string` type: static literals and read-only byte/scalar
operations in core, owned copies/growth in alloc. Fixed `array<T,N>` is core,
but its elements or initializers may require alloc. `List<T>` and `Box<T>`
remain alloc types and current imports remain compatible. Struct, tuple, enum,
Option and Result inherit effects from their contents and operations. Do not
add an implicit allocator just because alloc is enabled.

Core must not depend on alloc or host services. Alloc may depend on core
and a small, trusted allocation contract, not platform. Standard library
source is embedded/versioned/discovered deterministically, not fetched from a
network or found through arbitrary user paths. Core/library code must use the
same semantic checks as ordinary code except for explicitly audited private
intrinsics. Prevent user packages from impersonating reserved modules or
intrinsic definitions. Keep compiler-owned representations, allocator,
ownership enforcement, layout, primitive arithmetic and unsafe byte access in
Rust until a separate proof and benchmark support moving any of them.

## 4. Sequence and gates

| Phase | Packages | Completion gate |
| --- | --- | --- |
| 0 Stabilization | WP-00 | Green main Full CI and reproducible baseline |
| 1 Architecture audit | WP-01a–01d | Reviewed maps, invariants, dependency direction and measurements |
| 2 Compiler foundation | WP-02a–02d | Shared identities, intrinsic and operator contracts, parity |
| 3 Frontend | WP-03a–03d | Bound names and typed facts consumed consistently |
| 4 Backend and runtime | WP-04a–04e | Validated IR/layout, common ABI and runtime behavior |
| 5 Optimization | WP-05a–05e | Optional verified passes and benchmark gates |
| 6 Standard library | WP-06a–06d | Real core/alloc layers and measured migration |
| 7 Language expansion | WP-07a–07c | Decision-gated feature slices |
| 8 Outside world | WP-08a–08b | Application-driven host capability and interoperability |
| 9 Final review | WP-09 | Green matrix, parity, benchmarks and updated documentation |

Do not treat every proposed optimization or API as mandatory to implement.
Where prerequisites or evidence are insufficient, deliver an explicit design
decision and defer implementation. Do not reorder safety prerequisites just
to show visible progress.

## 5. Completion

The program is complete only when all mandatory packages are verified, every
deferred candidate has an explicit status and reason, no temporary adapter
remains without an owner/removal plan, main is green, and the final report
compares measured code duplication, build time, artifact size, guest execution
and memory against the recorded baseline. A new directory tree or passing
one-platform tests alone does not constitute architectural completion.
