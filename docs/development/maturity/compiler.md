# Compiler and editor verification

See the [artifact and guest measurements](codegen.md) for cross-revision
comparison, optimizer controls and reproducible browser measurements.

## Pipeline

| Stage | Implementation | Contract |
| --- | --- | --- |
| Parse | `memobits-syntax::parse` and parser modules | Produce syntax and source spans, with syntax diagnostics for invalid input. |
| Resolve | `memobits_resolve::resolve_packages_with_source_overrides` | Resolve package/module names and imports against the source snapshot. |
| Analyze and lower | `memobits_compiler::lower`, `memobits_analysis::lower_resolved_for_check` | Check types and lower expressions, calls and control flow into typed IR. |
| Ownership | `memobits_ownership::check_ownership` | Check moves and loans on lowered functions. Borrowed return provenance and branch movement depend on the declared access and control flow. |
| IR verification | `Program::validated` and `memobits_wasm::validate_input` | Validate IR structure and types at the backend boundary. Optimization passes also run through `PassVerifier`. |
| Wasm and ABI | `memobits_compiler::emit`, `memobits_wasm::compile_core` | Validate backend layouts and export signatures, choose application, package or component output and encode Wasm. |
| Host | CLI runner and runtime host profiles | Execute the chosen artifact with the declared host permissions and ABI. Source execution also compiles before running. |

The compiler exposes an immutable `Request` with source overrides. The CLI uses
the checked program for check/build/run. The LSP uses the compiler incremental
session and editor diagnostics, including type-only recovery on incomplete input.
Editor diagnostics can therefore include errors beyond the first CLI failure.
A successful semantic check also permits Core layout diagnostics. Backend export
and host selection constraints still require the relevant build configuration.

## Regression evidence

`cargo test --locked -p memobits-cli --test lsp diagnostics_follow_cli_through_incremental_edit_and_undo`
compares diagnostic codes and start positions with CLI check on the same source.
It covers type errors, malformed syntax, static overflow and a live-loan move,
then checks range edits and undo restore the expected diagnostics.

Related suites include `generic_method_budget` for unused generic receiver
siblings, `loan_diagnostics_cli` for loan locations, `check_cli` for
check/build/source/Wasm behavior, and `portable_v3` for rejected aliasing.
The generic method budget remains 256 distinct instantiated methods. Borrowing,
copying and movement remain subject to the language rules and known limits in
`docs/language/known-limits.md`. The parity test compares diagnostic starts,
not every secondary label or end position.

Generic receiver method bodies are checked when selected for specialization.
For example, the following program checks successfully.

```text
type Wrap<T> { value: T } extend {
    fn broken(borrow self) -> i32 { true }
    fn valid(borrow self) -> i32 { 42 }
}
fn main() -> i32 { let w := Wrap<i32> { value: 0 }; w.valid() }
```

Selecting `w.broken()`, directly or through another selected method, reports
TE002 for the return value. Method declarations still have their signatures and
bounds resolved even when their bodies are unused. Earlier eager specialization
could report TE002 for the unused sibling as well. The regression suite checks
the selected body through check, run, test and build.

The added `check_cli` regressions exercise an aggregate returned through
conditional branches in check, test, source run, Core build and standalone
run. They also verify that a tuple signature accepted by source checking is
rejected for a library export with LE900 before an artifact is published.
The existing LSP suite additionally covers Core layout failures, source
overlays, and recovery. A successful editor report cannot certify a particular
export list or host configuration.
