# Compiler architecture options

Research only. The baseline is `1c95e0b`. The [roadmap](../../roadmap.md)
and [decision gates](README.md) still control scheduling. No new language
syntax, public ABI, optimizer or external parser is proposed for adoption here.

The [E1.3 measurements](progress.md#e13-ownership-cost) supersede the loan
replay recommendation and the validation counts below for current builds.

The [E2 implementation](progress.md#e2-compiler-library) records the shared
compiler API and measurements for the clean editor path.

## Recommendation

The strongest measured candidate is loan replay. In the release build of
the compiler, checking loans in mini-games fell from 187.3 to 156.5 ms in
a disposable prototype. Start there and preserve independent structural
and ownership checks. Then reuse typed facts in editor diagnostics.
Both changes are small enough
to measure and revert independently. Extract a reusable compiler library when
the command line and editor can exercise the same phase contracts.

| Order | Trial | What would justify the next step |
| --- | --- | --- |
| 1 | Reuse loan replay state and pass a structurally checked IR borrow to both workers | A single structural check per ownership request, same diagnostics on valid and malformed inputs |
| 2 | One semantic check per clean editor revision | Same ordered diagnostics and spans on incomplete files, lower median and p95 edit latency |
| 3 | Move compilation orchestration behind a library API | A second consumer can check in-memory files without linking an execution engine |
| 4 | Preserve source tokens and parse errors for editor and formatter | Byte-exact source reconstruction, stable edits and demonstrably cheaper local recovery |
| 5 | Cache independent front-end results | Dependency invalidation agrees with a cold rebuild and the memory cost is bounded |

These are candidate acceptance criteria. The measurements cover specific
compiler subroutines. End-to-end latency and peak memory still need
comparative measurements.

## Measurements

The [probes and raw samples](compiler-probes.md) cover three application
roots on Linux. The debug runs used two build jobs, incremental compilation
off and debug symbols off. Timings are medians of ten wall-clock samples
after two warmups. A row is a set of separate observations in milliseconds.
The [loader](../../../crates/memobits-resolve/src/loader.rs) parses
`test fn` bodies before filtering them out for application targets.
Reparsing includes those bodies. Semantic and IR timings exclude them.

| Application | Resolve | Reparse | Type check then lower and check ownership | Lower and check ownership | Difference |
| --- | ---: | ---: | ---: | ---: | ---: |
| basics | 0.85 | 0.44 | 3.38 | 3.12 | 7.9% |
| mini-games | 35.28 | 21.51 | 1,564.36 | 1,438.14 | 8.1% |
| guide | 18.12 | 14.80 | 39.11 | 33.72 | 13.8% |

The last two paths share a resolution and reverse order each trial.
The difference is relative to the longer path, using unrounded medians.
This models the successful semantic portion of an LSP request. It excludes
package graph construction, transport, conversion of diagnostics and editor
work. Resolve already includes parsing. The reparse column measures just
parsing the loaded source texts, including embedded modules. It is not
additional build time. These timings give little reason to replace the parser
for compilation speed. Editor recovery and source fidelity are better reasons
to experiment.

| Application | Validate | Check moves | Check loans | Combined ownership |
| --- | ---: | ---: | ---: | ---: |
| basics | 0.164 | 0.194 | 1.769 | 2.113 |
| mini-games | 26.355 | 32.442 | 1,184.639 | 1,225.652 |
| guide | 1.590 | 1.821 | 21.425 | 24.382 |

These are independent public API timings on prebuilt IR. In mini-games the
combined ownership check took about 1.23 seconds. A single structural check
took about 26 ms. Avoiding two structural checks per ownership request is
worth testing, but loan analysis merits the larger investigation.

### Loan replay experiment

After convergence, [loan checking](../../../crates/memobits-ownership/src/loans/mod.rs)
clones the incoming state, advances the clone to find active loans after the
instruction and later repeats the transfer on the original state. Both calls
clone the full loan metadata map. [The transfer](../../../crates/memobits-ownership/src/loans/provenance.rs)
merges metadata into that temporary copy. Replay discards the copy and
ignores the change flag. Conflict checks still read the converged table.

I tested two alternatives in an isolated archive of `1c95e0b`. The first
reuses the after-state once the before-state has served diagnostics. The
second also gives the replay transfer a new empty map for discarded writes.
The fixed-point computation retains its original map and convergence rules.
The following numbers measure `check_loans` alone, in milliseconds. They are
medians of twelve samples per implementation after three warmups, rotating
the order. These runs have their own baseline.

| Profile | Application | Baseline | Reuse | Reuse and temporary map | Reduction vs baseline |
| --- | --- | ---: | ---: | ---: | ---: |
| Debug | basics | 1.861 | 1.725 | 1.528 | 17.9% |
| Debug | mini-games | 1,142.521 | 1,110.495 | 1,001.157 | 12.4% |
| Debug | guide | 21.159 | 20.534 | 19.101 | 9.7% |
| Release | basics | 0.281 | 0.256 | 0.217 | 22.9% |
| Release | mini-games | 187.325 | 170.729 | 156.507 | 16.5% |
| Release | guide | 3.562 | 3.321 | 3.140 | 11.9% |

Both experimental implementations passed all 65 tests of the ownership
crate independently in the test profile. The probes also compared diagnostics
to the original on each measured input. The inputs are valid programs.
The separate regression tests include negative cases. The measurements
do not prove diagnostic equivalence on arbitrary IR or a whole-build saving.

For a production trial, give replay a read-only mode that skips collecting
discarded metadata. Keep the convergence transfer as the single source of
state updates. Compare every diagnostic, span and secondary label on the same
valid and invalid projects, nested closures, loops, enum variants and
overlapping projections. Compare peak RSS and allocation counts on fixed
inputs. Reject the change on any diagnostic difference. Benchmark generated
guest programs separately if code generation changes. Neither prototype is
part of the shipped compiler.

## Evidence from this tree

### Where a compiler boundary would help

The workspace already separates syntax, resolution, analysis, IR, ownership
and Wasm emission. `cargo tree --locked -p memobits-analysis --edges normal --depth 1`
and the same command for `memobits-wasm` show no execution engine in either
direct dependency list. [The CLI](../../../crates/memobits-cli/Cargo.toml)
joins those crates with the runner and runtime.
[Project commands](../../../crates/memobits-cli/src/project_commands.rs)
select targets and diagnostic behavior, assemble exports and invoke emission.
[Compiler helpers](../../../crates/memobits-cli/src/compiler.rs) also construct
package interfaces and runtime trap tables. The [LSP](../../../crates/memobits-cli/src/lsp.rs)
has its own path through resolution, checking, lowering and ownership.

Prototype a `memobits-compiler` Rust library in two slices.

1. Move the analysis entry point first. Accept a loaded package graph, immutable
   source overrides, target, requested phase and cancellation signal. Return
   diagnostics, source identities and the appropriate phase result. Keep
   analysis-only, recovery and executable paths distinct. A recovery result
   must have no conversion to executable IR. Use the same API from the CLI
   and LSP with their existing diagnostic policies.
2. Add a separate emission entry point taking checked input, export selection
   and build options. Return bytes, location data and interface metadata in
   memory. Retain file discovery, lockfile updates, artifact publication,
   permission grants and execution in their current adapters. First isolate
   the trap table format and custom section helpers currently supplied by
   `memobits-runtime`. Keep component wrapping and binary ABI versioning
   behind their existing tests.

Check `cargo tree` transitively for the new library in both feature profiles.
Exclude Wasmi, Wasmtime, the runner and CLI. Compare emitted bytes on identical
inputs and compare diagnostics including codes, order, spans and help.
A process boundary would also require a protocol, cancellation, source maps
and cache versioning. Revisit one only if process isolation becomes a
measured editor requirement.

### IR and ownership

The [IR](../typed-ir.md) already has typed blocks, local and value identities,
explicit transfers and [instruction effects](../../../crates/memobits-ir/src/inst.rs).
This fits the roles described in the [Rust MIR guide](https://rustc-dev-guide.rust-lang.org/mir/index.html).
Compare [Cranelift’s verifier](https://docs.rs/cranelift-codegen/latest/cranelift_codegen/verifier/index.html)
for an example of checking blocks, instructions and value definitions at a clear boundary.

On a successful ordinary project build, [lowering](../../../crates/memobits-analysis/src/lower.rs)
validates the resulting program. The [backend](../../../crates/memobits-wasm/src/lib.rs)
validates its input and calls [ownership](../../../crates/memobits-ownership/src/lib.rs).
Within `check_ownership`, `check_moves` validates, the guard validates, then
[`check_loans`](../../../crates/memobits-ownership/src/loans/mod.rs) validates again.
These five visible calls follow from the source path. They are not a sampled
count across every command, failing path or recovery retry.

- First retain the public entry points for raw, possibly malformed programs.
  Have `check_ownership` validate once and call private move and loan workers
  with a checked borrow. Report structural errors once as BE003. A move error
  on valid IR must still allow independent loan diagnostics.
- If the saving matters, let `memobits-ir` construct an opaque
  `ValidatedProgram<'a>` borrowing an immutable `Program` through a fallible
  constructor. A later mutation must end this borrow. Ownership success is a
  separate fact. Keep a validating wrapper for raw backend inputs and preserve
  its own diagnostic category. Reject any route from poisoned recovery IR
  into emission.
- Use the existing operand and successor visitors. For a new instruction require
  tests of result typing, operand order, effects, ownership and emission.
  For M03, compute call-graph summaries over strongly connected components.
  Include release separately from allocation. Treat unresolved targets
  conservatively. Give summaries an IR revision and invalidate them after a
  body or target change. [MLIR's analysis invalidation model](https://mlir.llvm.org/docs/PassManagement/)
  is a useful reference. Replacing the IR or adopting a general pass framework
  would add a translation layer before a second backend has demonstrated a need.

### Type checking and editor diagnostics

On clean input the [editor path](../../../crates/memobits-cli/src/lsp.rs)
calls `check_resolved_types`, then `lower_resolved`. Both invoke
[`check_resolved_mode`](../../../crates/memobits-analysis/src/types.rs).
The modes differ. The types-only path filters TE020 and TE021. On errors
the LSP keeps original type diagnostics and adds selected borrow diagnostics
from recovery. Simply deleting the first call could change user-visible errors.

Start by tracing repeated work per function in both modes. Separate diagnostic
selection from the [typed facts](../../../crates/memobits-analysis/src/types/facts.rs)
that lowering needs. Return typed facts once for a clean request, retain the
existing fallback for errors until differential tests pass, and keep
[recovery](../../../crates/memobits-analysis/src/lower.rs) bounded. Test malformed
expressions next to independent ownership errors, generic specializations,
interface aliases and changed files in dependencies. Compare an edit sequence
against fresh processes, including cancelled requests and stale responses.

The Core integration gives a concrete reason to carry resolved identities.
A project module called `ByteView` and a Core type called `ByteView` can
coexist. A [sibling dependency](../../../crates/memobits-cli/tests/byte_io.rs)
must not bind a constructor to a root function of the same spelling.
Prefer a canonical target attached to a use site over repeated string expansion
in resolution, type checking and lowering. Migrate qualified call sites first.
Preserve package identity, source span and the evidence selected for generics.

### Parser and incremental work

The [parser](../../../crates/memobits-syntax/src/parser/mod.rs) lexes the
input, expands grouped imports and optionally rewrites associated functions.
The [formatter](../../../crates/memobits-syntax/src/format.rs) requests a
surface form and lexes text for formatting. The LSP also parses open buffers
on several paths. Syntax and semantics have different reuse boundaries.

1. Keep the existing grammar and precedence. Give one immutable file revision
   a token buffer retaining whitespace, comments, byte offsets and errors.
   Prototype an event stream for grouped imports and malformed declarations.
   Construct both a lossless concrete syntax tree and the current AST from
   those events. Expand groups and rewrite associated functions only in the
   semantic conversion. [rust-analyzer's parser](https://github.com/rust-lang/rust-analyzer/blob/master/crates/parser/src/lib.rs)
   separates parser input and output from a concrete tree representation.
2. Test byte-for-byte reconstruction including CRLF, comments, Unicode,
   nested interpolation, `a--b` versus a statement update, malformed input
   and the nesting limit. Verify formatter idempotence and unchanged AST
   semantics, diagnostics, completion and rename ranges. Compare memory and
   full parse time before adding a permanent second representation.
3. If local edits still spend substantial time parsing, reparse a safe
   enclosing item with a full-file fallback on delimiter or lexical-state
   changes. [Tree-sitter](https://tree-sitter.github.io/tree-sitter/) is a
   credible independent editor experiment. A second grammar would require
   continuous parity testing. Keep one language authority.
4. Start with a bounded per-workspace cache of immutable syntax snapshots.
   Key files by identity, content revision and parser mode. Rebind spans
   or include the source ID. Add semantic caching only after recording
   dependency edges. Include targets, overlays, prelude and export choices,
   Core revision, host and allocation mode, and generic evidence. Invalidate
   importers on a changed public surface or visible extension. Drop cancelled
   results before publication. [rustc queries](https://rustc-dev-guide.rust-lang.org/query.html)
   illustrate memoization and dependency tracking. A global unbounded cache
   would be a poor fit for the shared runner.
