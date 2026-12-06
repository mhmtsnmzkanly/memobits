# Alternatives, non-adoption and current exclusions

This file distinguishes a formally existing exclusion from an idea that was
merely not selected in discussion. It does not create new binding rejections.
See [accepted decisions](../language/decisions.md) and the
[feature inventory](../language/feature-inventory.md).

## IDEA-NOTE-R01 — Separate type union syntax

Status: **Not selected in discussion**, not a new formal rejection.
The assistant suggested a hypothetical `type Value = i32 | f64 | string`.
The user asked whether Rust enums already serve the purpose. A tagged enum
covers the motivating alternatives using explicit named variants:

```memobits
type Value [
    Integer(i32),
    Decimal(f64),
    Text(string)
]
```

Named variants can distinguish two meanings with the same payload type.
A type-only union would require rules for overlapping types, narrowing,
exhaustiveness, conversions, tag/layout and ownership. An untagged C/Rust
union is a different representation mechanism, not a substitute for a safe
tagged enum. No demonstrated need justifies adding either form now.
Keep the idea recorded without treating it as a task.

## Existing exclusions to respect

| Direction | Current boundary / reason |
| --- | --- |
| General classes/inheritance | Existing nominal aggregates/interfaces and the special Error hierarchy are not general inheritance. |
| Implicit numeric conversions | Explicit casts are the accepted rule. |
| Implicit aggregate cloning or partial moves | Explicit ownership transfer and supported replace/swap forms; broader partial moves require proof and decision. |
| Named lifetime parameters, general reference returns and borrowed fields | Existing restricted direction; explicit-source borrowed string results are narrow shipped exceptions, not general lifetime syntax. |
| Grouped bindings and multiple assignment (L04, L05) | Not adopted 2026-12-07. `swap` and `replace` exist; silent copies are unsafe for owners; small gain. |
| `defer` blocks (L10) | Not adopted 2026-12-07. Owned locals are already cleaned up exactly once; a second mechanism would duplicate it. |
| Refinement types (L11) and property/accessor system (L12) | Not adopted 2026-12-07. A private field plus a validating associated function (LANG-11) gives the same invariant with explicit behavior and no new rules for arithmetic, loans or hidden calls. |
| `loop until` (L07) | Not adopted 2026-12-07. Same as `loop if !cond`. |
| `while` keyword | Not adopted. Conditional loops are written `loop if cond { ... }` (LANG-09, accepted 2026-12-07); `loop until` and `loop when` were not adopted either. |
| Trap-catching try/catch or automatic unwinding | Existing try/else handles typed outcomes, not Wasm traps. Traps discard instances. |

## Assistant recommendations, not new bans

Avoid redundant ternary syntax where if expressions suffice, and avoid
increment/decrement syntax if compound assignment meets the need. The
inventory records updates and other operators as open candidates, not
approved syntax. Avoid multiple inheritance, unchecked public memory
intrinsics, and generalized language features without a demonstrated
consumer. These are review recommendations; do not mark an open historical
idea rejected without a specific decision.

## Architecture alternatives

A full rewrite, a global mutable registry, one large abstraction that hides
all passes, or a separate module for every tiny operation were not selected
as implementation directions. Prefer incremental migration guided by actual
dependency and duplication evidence. Keep genuinely distinct ABI/layout
policies separate. Do not disable tests, weaken safety checks or silently
change resource semantics to obtain a performance gain or green CI.
