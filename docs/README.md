# Memobits documentation

The documents are grouped by who reads them. If you only want to know what
works today and what comes next, read the [roadmap](roadmap.md).

```text
docs/
  roadmap.md        what is happening now, what is next, what is later
  status-archive.md completed stages, verification history, earlier P1-P3 tables
  language/         for people who write Memobits programs
  compiler/         for people who work on the code in crates/
  ideas/            proposals, rejected alternatives, historical drafts
```

## I want to ...

| I want to ... | Read |
| --- | --- |
| resume Memobits development | [Agent handoff and remaining work](compiler/architecture-modernization/HANDOFF.md) |
| learn the language by running code | the runnable [guide](../examples/guide/README.md) and the [examples catalog](../examples/README.md) |
| look up common syntax and current restrictions | [quick reference](language/quick-reference.md), [known limits](language/known-limits.md) |
| look up built-in functions, methods, `core::ops`, host I/O, and diagnostic prefixes | [builtins-and-stdlib.md](language/builtins-and-stdlib.md) |
| know the exact rules of a feature | [language/decisions.md](language/decisions.md) |
| check whether a feature exists, is partial or is only a candidate | [language/feature-inventory.md](language/feature-inventory.md) |
| use the `mb` command line | the [CLI reference](../crates/memobits-cli/README.md) |
| split a program into packages or lock dependencies | [language/package-dependencies.md](language/package-dependencies.md) |
| export or import WebAssembly Components | [language/component-model-contract.md](language/component-model-contract.md) |
| format source or set up an editor | [language/formatting.md](language/formatting.md), [language/lsp.md](language/lsp.md) |
| see what is done and what is next | [roadmap.md](roadmap.md) |
| find my way around the compiler source | [compiler/architecture.md](compiler/architecture.md) |
| find out how one feature was implemented | [compiler/features/](compiler/features/) |
| understand a compiler stage (IR, Wasm backend, heap, ownership) | the stage documents in [compiler/](compiler/) |
| see the planned compiler refactoring | [compiler/architecture-modernization/](compiler/architecture-modernization/README.md) |
| run the equivalence or formatter snapshot scripts | [compiler/tools/](compiler/tools/README.md) |
| read an idea that is not accepted | [ideas/README.md](ideas/README.md) |

## language/ — using Memobits

| Document | Contents |
| --- | --- |
| [quick-reference.md](language/quick-reference.md) | Compact syntax, ownership, collections, outcomes and CLI reference. |
| [builtins-and-stdlib.md](language/builtins-and-stdlib.md) | Built-in functions, `string`/`List`/`array`/`Box`/numeric APIs, `core::ops`, CLI host I/O, and diagnostic prefixes. |
| [known-limits.md](language/known-limits.md) | Current rules, unshipped features, engine boundaries and reported gaps. |
| [decisions.md](language/decisions.md) | Accepted language rules, dated by decision. The binding source for syntax and semantics. |
| [feature-inventory.md](language/feature-inventory.md) | Every language feature with an ID and a status (Shipped, Partial, Accepted, Planned, Open, Deferred, Rejected). |
| [package-dependencies.md](language/package-dependencies.md) | Local source and binary dependencies, package identity and `memobits.lock`. |
| [component-model-contract.md](language/component-model-contract.md) | Which Memobits shapes cross the WebAssembly Component boundary and how. |
| [formatting.md](language/formatting.md) | The canonical style enforced by `mb fmt`. |
| [lsp.md](language/lsp.md) | The `mb lsp` language server: launch, diagnostics, navigation, completion. |

## compiler/ — working on `crates/`

| Document | Contents |
| --- | --- |
| [architecture.md](compiler/architecture.md) | Source-to-Wasm walkthrough of the crates and where to add a feature. Start here. |
| [implementation-details.md](compiler/implementation-details.md) | Per-slice records (G*, H*, F*, E1, R1, ...) of what each shipped slice changed. Split out of the decisions. |
| [runtime-inventory.md](compiler/runtime-inventory.md) | Inventory rows for the compiler, runtime, ABI and verification. |
| [typed-ir.md](compiler/typed-ir.md) | The typed intermediate representation between analysis and the backend. |
| [wasm-backend.md](compiler/wasm-backend.md) | The Wasm backend, trap protocol and checkpoints. |
| [owned-heap-foundation.md](compiler/owned-heap-foundation.md) | The owned heap: allocator, ownership of strings and lists. |
| [borrow-share-implementation.md](compiler/borrow-share-implementation.md) | Borrow and share checking on the primitive path. |
| [ownership-validation.md](compiler/ownership-validation.md) | The first scalar-move validation cases (historical checkpoint). |
| [artifact-output.md](compiler/artifact-output.md) | How the build writes and replaces Wasm artifacts. |
| [enf-lexer-slice.md](compiler/enf-lexer-slice.md) | The bounded ENF byte lexer fixture. |
| [features/](compiler/features/) | One implementation record per feature: `box`, `list-slice`, `utf8-text-slice`, `enum-`, `struct-`, `fixed-array-` and `outcome-implementation`. |
| [architecture-modernization/](compiler/architecture-modernization/README.md) | Staged refactoring program: work packages, verification contract, progress ledger. |
| [tools/](compiler/tools/README.md) | Helper scripts used while developing the compiler. |

Many documents in `compiler/` describe the compiler as it landed at dated
checkpoints. They say so at the top; for current behavior, trust the
[roadmap](roadmap.md), the code, the runnable examples and the tests.

## ideas/ — not accepted, not scheduled

| Document | Contents |
| --- | --- |
| [README.md](ideas/README.md) | Index of the idea notebook; nothing in it is a decision. |
| [language-candidates.md](ideas/language-candidates.md), [language-philosophy.md](ideas/language-philosophy.md), [design-questions.md](ideas/design-questions.md), [rejected-alternatives.md](ideas/rejected-alternatives.md) | Candidate features, guiding principles, open questions, ideas that were rejected and why. |
| [allocation-effects.md](ideas/allocation-effects.md), [architecture-optimization.md](ideas/architecture-optimization.md) | Allocation and compiler-optimization ideas. |
| [deferred-systems.md](ideas/deferred-systems.md) | Historical language ideas and deferred systems, split from the feature inventory. |
| [proposed-language-guide.mb](ideas/proposed-language-guide.mb) | An early language sketch. Not executable and not a specification. |
| [host-profiles.md](ideas/host-profiles.md), [examples/project.toml](ideas/examples/project.toml) | A historical proposal for host profiles in `project.toml`; the current schema is in the CLI reference. |
| [interface-architecture.md](ideas/interface-architecture.md) | A historical architecture plan for interfaces and extensions, since implemented. |

## Conventions

- Status words (Shipped, Partial, Accepted, Planned, Open, Deferred, Rejected)
  are defined at the top of [language/feature-inventory.md](language/feature-inventory.md).
- Removed history (development logs, launch records, old reviews) is kept in
  git history, not in the tree. Documents that cite it name the commit.
- Code, diagnostics and documentation are written in English (see [AGENTS.md](../AGENTS.md)).
