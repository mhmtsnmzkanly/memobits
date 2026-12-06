# Language philosophy — proposed review principles

These notes summarize discussion directions and assistant recommendations.
They are not additional accepted decisions. Existing binding rules are in
[decisions.md](../language/decisions.md).

| Principle | Relationship to current design |
| --- | --- |
| Make ownership and mutation explicit; do not sacrifice safety for ergonomics or speed. | Consistent with accepted borrow/share/move rules. |
| Avoid redundant language constructs when an existing feature solves the same problem. | Proposed review criterion; the union versus enum discussion is an example. |
| Prefer a small understandable set of primitive operations over a compiler special case for every convenience. | Proposed architecture criterion. |
| Let safe library code implement higher-level algorithms where it can meet semantic and performance contracts. | Existing self-hosted List direction is a future consideration; broader library migration is proposed. |
| Keep core available without dynamic allocation, with alloc as an explicit optional layer and host capabilities separate. | Existing platform-layer decision; preserve it. |
| Make resource effects inspectable and allow developers to reason about memory use. | Project-level allocation control is shipped; finer policies are ideas. |
| Measure performance rather than assuming Rust-hosted or Memobits-hosted library code is faster. | Proposed measurement criterion. |
| Prioritize maintainability, clear responsibility boundaries and correct behavior before accumulating features. | Proposed sequencing principle, not a change to language grammar. |

## Compiler versus library

A useful question for each built-in: can safe Memobits source implement
the operation faithfully, using existing primitives and with acceptable
measured cost? If yes, investigate a library implementation; if not, keep
a documented compiler intrinsic. Do not remove low-level validation,
layout, allocation or ownership machinery simply to reduce Rust line count.
Moving a declaration to a physical source file does not inherently change
guest performance when generated Wasm is identical.

Proposed library shape (not a current directory tree):

```text
library/
  core/     ops, numeric, string, array, option, result, memory, iter
  alloc/    string, list, box, map, set, queue
  platform/ host-specific capabilities
```

A future std facade is a naming/design question, not a replacement for the
accepted platform layer. One source string type is preferable to inventing a
second spelling merely for storage; core offers admitted read-only operations,
alloc offers heap-producing operations. Fixed arrays are core but contained
values can have effects. Trusted low-level intrinsics need an explicit
contract and must not expose unchecked memory access to arbitrary packages.

## Decision review checklist

For a new feature, ask what concrete code it simplifies, what existing
alternative exists, whether semantics are orthogonal to other constructs,
how ownership/evaluation/cleanup work, whether it requires guest or host
allocation, whether the language remains predictable, and what ABI,
diagnostics, testing and performance costs it adds. A candidate may be
rejected, postponed, implemented as a library function, or reduced to
syntax sugar instead of becoming a new compiler primitive.
