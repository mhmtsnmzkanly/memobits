# Compiler and performance ideas — research notebook

The [current architecture](../compiler/architecture.md) describes the actual
implementation. The [modernization proposal (PR #19)](https://github.com/mhmtsnmzkanly/memobits/pull/19)
has separate execution work packages. This file records the rationale and
research alternatives, not a second implementation plan.

## IDEA-NOTE-A01 — Shared semantic identities and registries

Observations from source review: built-ins and nominal operator selection
have rules in resolver, type analysis, lowering, IR validation, ownership and
Wasm emission. Large functions and repeated selection paths are maintenance
risks, but each layer's independent checks are not automatically redundant.

Research canonical per-compilation symbols and semantic type IDs, an intrinsic
registry, operator mapping, interface selection, module graph, layout
calculation and effect summaries. Use typed identities, not a universal global
string-keyed registry. Record selected calls once and let lowering consume
typed facts. Preserve name shadowing, package identity, primitive arithmetic,
generic evidence, diagnostic spans and independent ownership/IR validation.

Example of the desired information for one intrinsic: identity, argument
and receiver access, signature/type rule, allocation and loan effects,
trap behavior, lowering and backend implementation. Distinguish compiler
semantics (assert, borrow/share, swap), representation primitives (allocation,
memory access) and library algorithms (search, is_empty, min/max).

## IDEA-NOTE-A02 — Frontend and ABI/runtime organization

Separate loading/parsing/graph construction from binding; keep arithmetic
semantics out of the name resolver. Separate expressions/patterns,
generic/interface selection, and lowering without merely moving large matches
into new files. Keep current high-level crate boundaries where useful.

Investigate common ABI shape traversal, checked offsets, copy/transfer/
borrow-rehome/release plans and specialized emission shared by Component
adapters where contracts coincide. Preserve distinct internal, entry,
package and WIT layouts. Wasmi and Wasmtime can share validated package
planning and policy while keeping engine-specific operations explicit.
Repeated code counts alone do not prove two routines can be merged.

## IDEA-NOTE-A03 — Physical libraries and private intrinsics

Research deterministic compiler-distributed core/alloc source files and a
trusted declaration mechanism. An illustrative private signature might be
written as follows (attribute is hypothetical, not approved):

```memobits
extend string {
    @intrinsic("string.length")
    pub fn len(borrow self) -> u32;

    pub fn is_empty(borrow self) -> bool {
        self.len() == 0
    }
}
```

A compiler-only ID or generated bindings are alternatives. Do not let user
modules impersonate trusted operations. Compare embedded library source,
versioned distributed files and virtual modules; preserve reserved namespace,
imports and deterministic builds. Keep unsafe representation/allocation
primitives in audited compiler code until language capabilities and proof
permit migration. No claim that self-hosting all of core/alloc is feasible.

## IDEA-NOTE-A04 — Optimization candidates

| Candidate | Main question |
| --- | --- |
| Constant folding / propagation | Preserve checked arithmetic, float rules and effect order. Audit existing folding first. |
| Dead code elimination | Preserve traps, ownership cleanup and observable effects. |
| Function inlining | Avoid extra calls without duplicating evaluation, growing code excessively or invalidating loans. |
| Bounds check elimination | Remove only proven redundant checks, preserving failure behavior. |
| Escape analysis / scalar replacement | Prove local lifetimes, layout and aliasing before changing storage. |
| Copy / allocation elimination | Preserve ownership, allocation-failure and cleanup contracts. |
| Tail call optimization | Account for stack, fuel, traps, cleanup and engine support. |
| Pass manager | Define deterministic order, validity and verification; avoid a needless general framework. |

An explicit @inline hint was suggested, not adopted. Start with internal
compiler policy and measurements; public annotations need an independent
decision. The proposal is not that every optimization must ship.

## IDEA-NOTE-A05 — Measurement and acceptance

Compare reference and candidate builds on both Wasmi and Wasmtime, in matched
modes. Measure compiler build and check time, emitted Wasm/Component size,
instruction and function counts, guest runtime/fuel, memory pages, allocation
reuse and cleanup. Use existing equivalence and capped-memory fixtures;
preserve diagnostics and old ABI decoders.

Discussion targets: unchanged guest code for pure declaration relocation;
no added dispatch/allocations for primitive arithmetic; investigate a
repeatable regression above roughly 5% in representative collection/text
workloads (or other measured metrics). These are proposed review thresholds,
not benchmark results or an automatic tolerance. A source function compiled
to the same Wasm has no inherent runtime penalty from being written in
Memobits; a different calling convention or emitted algorithm may cost more.
No local benchmark was performed during the discussion.
