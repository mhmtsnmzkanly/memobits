# Allocation policies and effects — research proposal

Status: conversation candidate. The project-wide allocator switch already
exists; this document records a possible additional, finer-grained guarantee.
No public annotation, effect syntax, manifest key or new acceptance rule is
approved here. Deferred on 2026-12-07: the project-wide `alloc = false` switch
was sufficient in the stress-test programs.

## Existing contract

The accepted [platform layers and memory model](../language/decisions.md) and
ENG-03 in the [feature inventory](../language/feature-inventory.md) distinguish
core, alloc and platform. `[build] alloc = false` disables guest memory growth.
Core Lists can reuse storage in an optional fixed pool. Enabling alloc does not itself
require an allocator in an artifact that never allocates. The current
allocation-layer regression tests inspect helper functions, memory.grow and
fixed memory limits. ABI-generated copies and host allocations are distinct;
do not infer a universal no-allocation guarantee across every boundary.

A fixed-size array can contain heap-owning elements, and a string literal
can use static storage. Allocation is a property of operations and values,
not just the type name. Read-only string search, length and checked borrowed
views can be allocation-free in supported forms. Concat, owned slice,
`push_str`, runtime interpolation, List growth and Box construction may
allocate. The string operations can use the bounded pool with
`[build] alloc = false`; Box remains gated.

## IDEA-NOTE-M01 — Function-level prohibition

Motivation: real-time audio, embedded or otherwise bounded execution may
require one code path not to allocate even though the application uses the
heap elsewhere.

```memobits
// Hypothetical annotation, not supported Memobits syntax:
@no_alloc
fn process_audio(samples: share array<f32, 1024>) {
    loop i in 0..1024 {
        samples[i] *= 0.5;
    }
}
```

An intended strong form would reject any potentially allocating operation
reachable from the function, not merely allocation written directly in its
body. The guarantee would be checked before optimization; it should not
depend on a particular inlining or constant-folding result. Distinguish
allocation from freeing, ownership transfer, memory copy, stack growth,
host calls, traps and divergence. It is not a guarantee of hard real-time
latency, bounded runtime, or absence of all memory use.

## IDEA-NOTE-M02 — Module and scope policies

Possible policies: whole project (existing), module, function, lexical
block. Do not invent syntax before deciding precedence and inheritance.
Questions include whether a nested scope can loosen a parent's prohibition,
whether exported/imported functions carry effects, whether unknown dynamic
calls are allowed, and how generic specialization is treated. A project
with alloc=false must not be weakened by a nested policy.

## IDEA-NOTE-M03 — Transitive effect model

Research a compiler-internal conservative effect summary rather than a
name-based whitelist. Possible categories:

| Effect | What it describes |
| --- | --- |
| Guest allocation | Reserve/grow dynamically allocated guest storage |
| Guest release | Free/drop/reclaim storage, not equivalent to allocation |
| Memory access | Read/write/copy of existing storage |
| Ownership | Consume, borrow, share, transfer and cleanup |
| Host | External capability call or host-side allocation (separate domain) |
| Trap/resource use | Checked failure, stack/fuel/resource limits, divergence |

Compute summaries over the resolved call graph, including recursion (fixed
point), generic instantiations, closure environments, interface-selected
calls and indirect function values. Unknown calls must be conservative;
binary package metadata and Components need independently verified
contracts before trusted guarantees can cross those boundaries. No public
effect annotation should be trusted merely because a user writes it.

Possible diagnostic design: identify the allocating operation and call chain,
with the policy site and effect origin. Keep diagnostic codes and accepted
language behavior stable until a decision explicitly adopts the feature.

## Validation questions and evidence

- Allowed examples: scalar arithmetic, fixed primitive arrays, static text
  reads and allocation-free helper call chains.
- Rejection examples: concat, owned substring, List growth, Box construction,
  heap-capturing closure, transitive helper allocation and unproven indirect
  or imported call.
- Test recursion, generics, dead branches, mutable function values, drop,
  loan conflicts, borrowed results, ABI adapter copies and host calls.
- Inspect Wasm helper reachability and memory limits for whole-program
  core-only cases. In mixed programs, presence of a heap elsewhere is not
  evidence of allocation on the protected function's path; use a focused
  instrumented execution/analysis test.
- Benchmark actual guest memory and latency separately; do not claim
  deterministic timing solely from an allocation policy.

This idea depends on trustworthy intrinsic, call, ownership and effect
contracts. The existing modernization proposal investigates internal
effects; that is not approval of a user-visible no_alloc system.
