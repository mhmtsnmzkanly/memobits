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
| Link a library | [Memory and placement](language/package-dependencies.md#dependency-memory) · [Component transfers](language/component-model-contract.md#linking-local-packages) · [Runnable codec](../examples/apps/binary-package/README.md) |
| Assess release readiness | [Beta checklist](development/beta.md) · [Extracted package checks](../.github/CI.md#release-bundles) |
| Upgrade a project | [Compatibility and migration](compatibility.md) · [Installation and rollback checks](../benchmarks/development/verify/README.md) |
| Build an offline inventory | [Stock by aisle](development/application.md) · [Host boundaries](development/hosts.md) · [Owned tasks](development/tasks.md) |
| Run on native or browser hosts | [Embedded hosts](compiler/embedded-hosts.md) · [Native runner](../crates/memobits-runner/README.md) · [Browser host](../crates/memobits-runner/web/README.md) · [Memobits Web platform](../crates/memobits-runner/web/platform/README.md) · [Interactive web applications](compiler/browser-applications.md) |
| Ship a Wasm artifact | [Header and permissions](language/artifact-header.md) · [Component contract](language/component-model-contract.md) |

## Change the compiler

Use the [rules](language/rules.md) for intended behavior and the
[feature inventory](language/feature-inventory.md) for implementation status
and test evidence. Record discrepancies in [known limits](language/known-limits.md).
Changing a rule requires an owner decision.

| Task | Reference |
| --- | --- |
| Choose work | [Roadmap](roadmap.md#work-list) · [Decision gates](roadmap.md#compiler-decision-gates) · [Performance results](compiler/refactor/README.md) · [Portability decisions](compiler/portable-round.md#related-research-and-decisions) |
| Trace a program | [Architecture](compiler/architecture.md) · [Compiler API](../crates/memobits-compiler/README.md) · [Typed IR](compiler/typed-ir.md) · [Owned heap](compiler/architecture.md#owner-cleanup) |
| Investigate a design | [Feature inventory](language/feature-inventory.md) · [Core](compiler/core.md) · [Source package](../crates/memobits-core/portable/README.md) · [Core capability review](language/core-capability-review.md) · [Experiments](compiler/research.md) |
| Verify a change | [Repository instructions](../AGENTS.md) · [Verification](compiler/verification.md) · [Tools](compiler/tools/README.md) · [CI](../.github/CI.md) |

## Portability and measurements

Start with the [application matrix](development/maturity/README.md),
[verification results](development/maturity/verification.md) and
[host capabilities](development/maturity/host-matrix.md). The
[application catalog](../examples/README.md#host-examples) covers services and games
that need additional setup beyond the standalone examples.

The [D0–D7 review](development/README.md) links the [editor measurements](development/editor.md),
[bounded imports and heap inspection](development/data.md) and
[isolated dispatch comparisons](../benchmarks/development/dispatch/README.md).
It separates local Chromium evidence from hosted CI and physical device testing.

Use the [Core inventory](compiler/core.md) to select host-independent operations.
The [embedded host checks](compiler/embedded-hosts.md#reproduce) compare the
same Core artifact across hosts. Component builds have a separate contract.
See the [storage and code generation results](compiler/refactor/phase-8.md)
for the earlier workload measurements and the limits of those comparisons.
