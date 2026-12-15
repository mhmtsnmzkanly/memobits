# Memobits documentation

The documents are grouped by who reads them. If you only want to know what
works today and what comes next, read the [roadmap](roadmap.md).

```text
docs/
  roadmap.md        what is happening now, the ordered work list, research and on-hold items
  language/         for people who write Memobits programs
  compiler/         for people who work on the code in crates/
  agents/           a single learning resource for coding agents
```

## I want to ...

| I want to ... | Read |
| --- | --- |
| resume Memobits development | [roadmap work list](roadmap.md#work-list), [Core and collections next steps](compiler/architecture-modernization/core-and-collections.md#next-steps) |
| learn the language and tools as an agent | [developer masterclass](agents/MEMOBITS_DEVELOPER_MASTERCLASS.md) |
| learn the language by running code | the runnable [guide](../examples/guide/README.md) and the [examples catalog](../examples/README.md) |
| look up common syntax and current restrictions | [quick reference](language/quick-reference.md), [known limits](language/known-limits.md) |
| look up built-in functions, methods, `core::ops`, host I/O, and diagnostic prefixes | [builtins-and-stdlib.md](language/builtins-and-stdlib.md) |
| know the exact rules of a feature | [language/rules.md](language/rules.md) |
| check whether a feature exists, is partial or is only a candidate | [language/feature-inventory.md](language/feature-inventory.md) |
| use the `mb` command line | the [CLI reference](../crates/memobits-cli/README.md) |
| split a program into packages or lock dependencies | [language/package-dependencies.md](language/package-dependencies.md) |
| export or import WebAssembly Components | [language/component-model-contract.md](language/component-model-contract.md) |
| format source or set up an editor | [language/formatting.md](language/formatting.md), [language/lsp.md](language/lsp.md) |
| see what is done and what is next | [roadmap.md](roadmap.md) |
| find my way around the compiler source | [compiler/architecture.md](compiler/architecture.md) |
| find out how one feature was implemented | [compiler/features/](compiler/features/) |
| understand a compiler stage (IR, Wasm backend, heap, ownership) | [architecture.md](compiler/architecture.md), [typed IR](compiler/typed-ir.md), [owned heap](compiler/owned-heap-foundation.md) |
| see the planned compiler refactoring | [compiler/architecture-modernization/](compiler/architecture-modernization/README.md) |
| run the equivalence or formatter snapshot scripts | [compiler/tools/](compiler/tools/README.md) |
| see accepted, researched, on-hold and rejected ideas | [roadmap work and research lists](roadmap.md#work-list), [accepted and not adopted ideas](language/rules.md#15-accepted-not-implemented) |

## language/ — using Memobits

| Document | Contents |
| --- | --- |
| [quick-reference.md](language/quick-reference.md) | Compact syntax, ownership, collections, outcomes and CLI reference. |
| [builtins-and-stdlib.md](language/builtins-and-stdlib.md) | Built-in functions, `string`/`List`/`array`/`Box`/numeric APIs, `core::ops`, CLI host I/O, and diagnostic prefixes. |
| [known-limits.md](language/known-limits.md) | Current rules, unshipped features, engine boundaries and reported gaps. |
| [rules.md](language/rules.md) | The binding language rules by topic: what each feature does, what it must do, and its limits; accepted but unimplemented work; ideas not adopted. |
| [feature-inventory.md](language/feature-inventory.md) | Every language feature with an ID and a status (Shipped, Partial, Accepted, Planned, Open, Deferred, Rejected). |
| [package-dependencies.md](language/package-dependencies.md) | Local source and binary dependencies, package identity and `memobits.lock`. |
| [component-model-contract.md](language/component-model-contract.md) | Which Memobits shapes cross the WebAssembly Component boundary and how. |
| [formatting.md](language/formatting.md) | The canonical style enforced by `mb fmt`. |
| [lsp.md](language/lsp.md) | The `mb lsp` language server: launch, diagnostics, navigation, completion. |

## compiler/ — working on `crates/`

| Document | Contents |
| --- | --- |
| [architecture.md](compiler/architecture.md) | Source-to-Wasm walkthrough of the crates, where to add a feature, and the backend reference (traps, memory layout, allocator, artifact output). Start here. |
| [implementation-details.md](compiler/implementation-details.md) | Per-slice records (G*, H*, F*, E1, R1, ...) of what each shipped slice changed. Split out of the former decision log. |
| [typed-ir.md](compiler/typed-ir.md) | The typed intermediate representation between analysis and the backend. |
| [owned-heap-foundation.md](compiler/owned-heap-foundation.md) | The owned heap: allocator, ownership of strings and lists. |
| [features/](compiler/features/) | One implementation record per feature: `box`, `list-slice`, `utf8-text-slice`, `enum-`, `struct-`, `fixed-array-` and `outcome-implementation`. |
| [architecture-modernization/](compiler/architecture-modernization/README.md) | Staged refactoring program: open work packages, verification contract, progress ledger and the Core and collections plan. |
| [tools/](compiler/tools/README.md) | Helper scripts used while developing the compiler. |

Many documents in `compiler/` describe the compiler as it landed at dated
checkpoints. They say so at the top; for current behavior, trust the
[roadmap](roadmap.md), the code, the runnable examples and the tests.

## Conventions

- Status words (Shipped, Partial, Accepted, Planned, Open, Deferred, Rejected)
  are defined at the top of [language/feature-inventory.md](language/feature-inventory.md).
- Removed history (development logs, launch records, old reviews) is kept in
  git history, not in the tree. Documents that cite it name the commit.
- Code, diagnostics and documentation are written in English (see [AGENTS.md](../AGENTS.md)).
