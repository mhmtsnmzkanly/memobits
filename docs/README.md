# Memobits documentation

Start with the [Developer Masterclass](agents/MEMOBITS_DEVELOPER_MASTERCLASS.md)
to build and test a program, or go straight to the [runnable guide](../examples/guide/README.md)
and [application catalog](../examples/README.md).

## Write a program

| Task | Reference |
| --- | --- |
| Check syntax or diagnose a rejected program | [Quick reference](language/quick-reference.md) · [Known limits](language/known-limits.md) |
| Choose an API | [Built-ins](language/builtins-and-stdlib.md) · [Collections](../crates/memobits-core/collections.md) · [Byte I/O](../crates/memobits-core/byte-io.md) |
| Configure a project or editor | [CLI](../crates/memobits-cli/README.md) · [Packages](language/package-dependencies.md) · [Formatting](language/formatting.md) · [LSP](language/lsp.md) |
| Ship a Wasm artifact | [Header and permissions](language/artifact-header.md) · [Component contract](language/component-model-contract.md) |

## Change the compiler

Use the [rules](language/rules.md) for intended behavior and the
[feature inventory](language/feature-inventory.md) for implementation status
and test evidence. Record discrepancies in [known limits](language/known-limits.md).
Changing a rule requires an owner decision.

| Task | Reference |
| --- | --- |
| Choose work | [Roadmap](roadmap.md#work-list) · [Progress](compiler/architecture-modernization/progress.md) |
| Trace a program | [Architecture](compiler/architecture.md) · [Compiler API](../crates/memobits-compiler/README.md) · [Typed IR](compiler/typed-ir.md) · [Owned heap](compiler/owned-heap-foundation.md) |
| Investigate a design | [Feature notes](compiler/features/) · [Architecture options](compiler/architecture-modernization/compiler-options.md) · [Probes](compiler/architecture-modernization/compiler-probes.md) |
| Verify a change | [Repository instructions](../AGENTS.md) · [Modernization plan](compiler/architecture-modernization/README.md) · [Tools](compiler/tools/README.md) · [CI](../.github/CI.md) |
