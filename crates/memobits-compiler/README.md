# memobits-compiler

Internal compilation API for project commands and the language server.
Its normal dependencies contain the WebAssembly encoder and no execution
engine. See the [in-memory client](tests/snapshot.rs) for a complete example.

1. Build a `PackageCompilation` with `memobits_project`. Keep the graph,
   target and canonical path overrides together in a `Request`. The client
   owns project discovery, external dependency preparation and revision
   selection. Supply all sources for a purely in-memory project. Missing
   overrides use the resolver's normal source loader.
2. Call `Request::resolve` for symbols or `Request::check` for a complete
   check. `Checked::resolution` retains file identities, source text and
   warnings. `Checked::program` contains validated typed IR on success or
   ordered diagnostics on failure. Never execute a partial recovery program.
3. Editors use `Checked::editor_diagnostics` for compatibility with type-only
   diagnostics on incomplete files. A clean check lowers once and checks
   ownership. A failed check can require additional analysis to retain
   the earlier error order and suppress cascades.
4. Builds use `lower` after resolution and pass the resulting IR through
   `backend_options` and `emit`. The backend runs its own ownership gate.
   For automatic selection call [`passes::emit_optimized`](../../docs/compiler/optimization-planner.md)
   with the original IR. Keep the returned decisions with this build.
   `Output` distinguishes an application entry from library exports.
   Both packaging modes use the [shared Core emitter](../../docs/compiler/architecture.md#shared-export-abi).
   The component setting requests its required adapter hooks. The
   caller maps trap spans, builds the final Component or package, writes
   artifacts and decides whether to execute them.

Keep emitted trap sites with their original resolution. A newer revision
may reuse the same source IDs for different bytes. The [IR contract](../../docs/compiler/typed-ir.md#effects-and-changes-to-ir)
defines what callers must recheck after a change. In particular, a raw
`Program` carries no evidence that ownership checks succeeded.

The API is synchronous. Keep a result attached to the snapshot that produced
it. A concurrent client must discard results whose revision is obsolete.
The [CLI](../memobits-cli/README.md) retains single-file commands, host
policy and presentation. No stable third-party API is promised.

## Optional IR passes

`passes::emit` accepts an ordered slice of internal pass functions.
An empty slice calls `emit` without allocating a second program. Otherwise
the driver checks the input, clones it once and verifies the result of
each pass before the next one runs. Manual and automatic passes must keep
the complete nominal type table, function count, ordered paths and signatures.
A layout change under an unchanged type ID fails before the next pass. The backend
checks the final revision independently. Caller-owned IR remains available
for diagnostics and a disabled comparison.

The driver checks structural validity, ownership and definition dominance
on reachable paths. It cannot establish semantic equivalence. Treat calls,
writes, captures, loans, cleanup and possibly trapping operations as
observable unless a dedicated proof applies. `passes::discardable` is a
conservative filter for removing an instruction after proving its output
unused. It grants no permission to reorder instructions.

The [pipeline tests](tests/pipeline.rs) compare empty and identity passes
with ordinary emission, including identical bytes and trap sites. They
also inject broken ownership, invalid closure targets, missing definitions
and changed export identities. Run `cargo test --locked -p memobits-compiler`.

The CLI selects [scalar passes and fixed-array proofs](../../docs/compiler/typed-ir.md#scalar-passes)
in a stable order. [Measurements and decisions](../../docs/compiler/research.md#scalar-pass-comparison)
cover folding, branch pruning, loop comparisons, bounds and final scalar
copies. Keep application and library entry checks in the
[combined pass suite](../memobits-cli/tests/optimization.rs).

## Incremental sessions

A caller can retain one `incremental::Session::default()` per project.
Use `session.check(request)` for a borrowed revision or
`session.compile(request, output, options, component)` for a borrowed
emission. Inspect `session.reuse` after releasing the borrow.

- Each request resolves the graph again. A whole-module hit requires identical
  text for the same module name. If adding or removing another file changes
  the numeric source ID, the [parser](../memobits-syntax/src/rebase.rs)
  rebinds every span in the saved parse, including diagnostics and labels.
  Offsets stay in bytes. A foreign span forces a fresh parse. The
  `reuse.rebased_modules` count is included in `reuse.modules`. On a text
  edit with the same ID the [parser](../memobits-syntax/src/parser/revision.rs)
  can keep a byte-identical prefix of complete imports and ordinary
  brace-bodied functions. It lexes and parses from the first changed or
  ineligible declaration through EOF at the original byte offsets. A change
  inside the first declaration still requires a fresh parse. Recovery,
  warnings and label metadata disable prefix reuse. Module-wide rewrites
  run again on a reused prefix so a later import can still affect earlier
  functions. Test filtering and resource expansion operate on fresh copies.
  Unreachable parse entries are evicted. Only whole hits count in `reuse.modules`.
  At 1 MiB of UTF-8 source or larger, a module bypasses this in-memory
  parse cache and evicts its previous entry. The resolved tree still
  participates in semantic reuse. This threshold limits duplicate trees
  per module. It does not bound total project memory or affect disk caches.
- The session keeps the current resolved revision, including editor diagnostics.
  Target, project and complete resolution equality permit a semantic hit.
  After a successful check the session can also retain checked IR and
  matching output across a comment or whitespace edit. The resolved
  syntax, every span, all source IDs, paths, warnings, symbols and module
  environments must still match. The revision exposes the latest source
  text. A shifted byte offset or a changed embedded resource invalidates
  this shortcut even when raw syntax was reused.
  On edits, `reuse.structural_functions` counts functions whose local IR
  checks were reused from the previous successful snapshot. See the
  [invalidation rules](../memobits-ir/README.md#incremental-validation).
  `reuse.ownership_functions` counts skipped move and loan checks separately.
  Both verification counters can include a function at the same slot
  that moved by one uniform byte offset. These hits do not retain old
  source positions or imply a declaration, parse or artifact hit.
  Ownership can still match after a global heap or indirect target change.
  During invalid edits the session also keeps the last verified revision.
  It never exposes that earlier program or artifact to a failed request.
  A successful repair can reuse verified evidence (`reuse.repaired`).
  The [dependency measurements](../../benchmarks/optimizer/dependencies.md)
  distinguish edits to bodies, helper signatures and nominal fields.
- One emission can be retained for the same revision, export kind and
  mappings, backend options and Component mode. The session owns the
  program and emitted bytes. Callers cannot change them in place.
- Retaining raw syntax and checked IR costs memory proportional to project
  size. Graph discovery, syntax copies and equality checks still cost time.
  CLI builds can opt into [cross-process reuse](#wasm-body-cache).

[Snapshot regressions](tests/snapshot.rs) compare cold and warm results
for valid and broken edits, embedded data changes and removal, mode switches,
heap settings and target changes.

### Function body reuse

A [local computation](../memobits-analysis/src/lower/reuse.rs) has owned
primitive parameters and results, local arithmetic, conditions or loops.
The session tries the following paths when the resolved revision changes.

1. If only such bodies changed in place, the session checks the exact
   declaration headers, locations and resolution metadata. It checks
   changed local computations in one batch per module, requiring an
   unambiguous source span and name, matching canonical path and unchanged
   signature for each slot. The session retains unchanged callers and
   generated functions. `reuse.local_edit` records this path.
2. `reuse.declaration_edit` records a checked, in-place change to a
   public or private local computation's parameter or result types, or a
   record's scalar field types. Names, access, spans and the resolved
   symbol and reference tables must match. The resolver marks declarations
   with nonliteral parameter defaults and calls that expand them.
   These owners are checked again. The checker follows references
   through simple nominal aliases and function signatures to include
   inferred users. For example,
   changing `Row.n` also rechecks `read(make()).n` when the record type
   comes from a call. Isolated definitions can be lowered independently,
   retaining generated helpers. A function that simply forwards the
   entire record can also keep its typed body if unused. Otherwise
   affected users and helper producers are checked again. The session
   rejects unexpected table changes and falls back on unsupported
   dependencies such as module prefix collisions, methods or generic users. See the
   [declaration regressions](tests/snapshot/declarations.rs).
3. With unchanged module environments and declaration headers, ordinary
   body edits can retain unchanged callers and aggregate operations.
   Item locations must match for reuse. The new type table, function paths
   and signatures must match in order. Functions that register anonymous
   functions, interpolation helpers or generic specializations run through
   the checker again. So do functions whose bodies or lazy default results
   first instantiate a type. For example, the first `string.byte_at` may
   register `u8?` and determine its type ID and source span. Later callers
   can still qualify for reuse. Two interpolations can share a helper until one
   string changes. Matching helper names and signatures alone cannot
   distinguish those implementations.
   Their unchanged ordinary callers can still qualify for reuse. The
   compiler checks closure creation, function constants, call operands
   and terminators for references to generated functions.
   `reuse.body_edit` records this path.
4. On broader edits the session checks declarations again. It skips typing
   and lowering unchanged local computations only when the entire resolved
   item and current signature match. If a signature change moves a different
   function, a self-contained scalar computation can keep its body. The
   item bytes must match and each nested location must translate by the same
   offset. A span from another source or outside this body rejects that copy.
   Functions with calls still need checking. The session borrows from the previous verified
   revision and rejects duplicate spans or a changed package, module or path.
   Only selected IR functions are cloned into the new program. No syntax
   addresses survive a check. The standalone `BodyCache` owns its entries.

`reuse.checked_bodies` counts reused functions. For each edit path the
incremental verifier checks the assembled program structurally before
checking ownership. A failed attempt retries normal checking and diagnostic
recovery. The standalone lowering APIs still validate the entire program.
Validation can skip independent functions even if
the preceding lowering step had to rebuild the whole program. Changing a
called signature, a referenced nominal definition or a propagated heap
fact can invalidate an unchanged caller. Calls, closures, generic instantiations,
aggregates and external data require the ordinary checker when edited.
For comments or whitespace between declarations, the
[relocation pass](src/incremental/relocate.rs) can translate byte spans in
unchanged items. It can also rebuild multiple independent scalar bodies,
including bodies moved by earlier edits. Each replacement requires an
unchanged signature and matching header spans relative to its new start.
The session checks symbol identities, resolved syntax and item bytes before
translating nested operands and trap locations. It reports moved, retained
functions in `reuse.relocated_functions` and
invalidates the artifact. Generated helpers, shifted extension names,
nonliteral parameter defaults and ambiguous ranges require broader checking.
When an eligible isolated edit fails lowering, the session goes directly to
ordinary error recovery. Only the full checker supplies the diagnostics.

Run `cargo test --locked -p memobits-compiler --test snapshot measure_repeated_edits -- --nocapture`.
With 256 unchanged numeric functions and 21 edits to the caller, three
paired local unoptimized runs measured a median of 35.15 ms per incremental
check on `e40d5917` and 22.03 ms with prefix reuse and owned IR transfer.
The corresponding cold medians were 69.22 ms and 68.22 ms. Each pair
checks IR equality. Timings exclude Wasm
emission and are descriptive. Other tests compare emitted bytes and trap
spans and verify diagnostic recovery after invalid changes.

### Incremental optimizer

Use `passes::emit_planned` with optional execution counts in IR function
order and an optional mutable `passes::OptimizationCache`. Counts affect
cost only. A mismatched slice length falls back to static planning with a
diagnostic in the decision log. The CLI rejects stale profiles before this
call. Keep encoded cache bytes in trusted, compiler-specific storage.
See [profile and plan invalidation](../../docs/compiler/profile-guided-optimization.md).

### Wasm body cache

Sessions keep the last reachable function bodies. On a full artifact miss,
`reuse.wasm_functions` counts replayed bodies. The backend fingerprints IR
including source locations, types, signatures, indices, static offsets,
helpers, frame and heap settings, call and loan facts and the starting
trap index. A hit restores both bytes and trap spans. Validation, module
planning, adapters and packaging still run. Changed layouts or shifted
locations can invalidate many bodies at once.

[CLI builds](../memobits-cli/README.md) with `--cache-dir DIR` retain one
successful artifact alongside the body snapshot when both fit within the
64 MiB file limit. The build script fingerprints compiler sources, manifests,
lockfile, toolchain, target and features. Resolution, resource expansion,
warning reporting and dependency checks run every time. The revision key
includes the project and host settings, output and optimization flags,
module environments, source text and binary dependencies. Modules with
resource expansion or synthetic inputs also contribute resolved syntax.
The output path is independent of this key.

An exact hit republishes the previous artifact and regenerates its sidecars
at the requested destination. This skips type checking, ownership analysis,
lowering and code generation for identical inputs. A partial hit can
reuse ordinary typed function bodies across CLI processes. The semantic
section has an 8 MiB budget within the 64 MiB file. Its declaration key
includes the compiler, project, target kind, binary dependencies, module
environments and all declarations. Output switches and training profiles
affect the artifact key only. A packaging or optimization change can reuse
eligible checked bodies while requiring new output.
Only the contents of ordinary non-constant, non-generic function bodies
can change independently. Each candidate must match its resolved body,
source span, function slot, name and signature. Ambiguous anchors and
producers of generated functions and first-use types are excluded. A second check compares
the complete ordered type and function tables. Any mismatch triggers
fresh analysis. Validation and ownership run on the rebuilt program.

Each retained section has its own checksum. The CLI reads an optional
[syntax section](../../docs/development/syntax-reuse.md) before graph
validation. Its compiler identity applies to both the selected export
indexes and successful raw file parses. Identical file contents can share
one encoded tree. On decode each consumer gets its own source ID. Reusing
a parse across source IDs supplies no proof about the old IR, which still
requires matching declaration and body spans. Resolution and expansion run
on fresh trees. A syntax hit alone never certifies a semantically valid build.
Exact artifact hits read the header, syntax, artifact and their checksums.
On edits the reader seeks past the executable.
A declaration index selects matching IR records for decoding only when
the checker reaches the corresponding function slot. Lowering takes
ownership of the decoded body. Accepted records can be copied into the
next generation without serializing the function again. Older private
cache formats rebuild once. Small hash writes are batched for SHA-256.
The IR serialization feature is private to the build cache. Never accept
a cache from an untrusted source. Checksums detect accidental damage.

### Cross-process measurements

For the current CLI see [cross-build syntax measurements](../../docs/development/syntax-reuse.md#measurements).
The following earlier experiments predate syntax reuse.

Run `python3 benchmarks/build-cache/measure.py /path/to/previous/mb`
from the workspace root with the current CLI in `target/debug/mb`.
The [probe](../../benchmarks/build-cache/measure.py) compares unchanged
builds, empty caches and alternating edits to one body. The calc256
fixture has 256 independent functions and calls just one. The session
fixture builds a Core session. Task flow uses the fixed-memory application.
Each triple requires identical output bytes across all three modes.

Local unoptimized medians in milliseconds over seven rotating triples
after one warm-up triple. The earlier CLI was built from `e40d5917`.
The small first-build timing for calc256 varied substantially between
runs. These are descriptive measurements and include process startup.

| Project | Scenario | Cache off | Earlier cache | Current cache |
| --- | --- | ---: | ---: | ---: |
| calc256 | first | 126.05 | 160.81 | 83.71 |
| calc256 | warm | 44.33 | 15.58 | 15.36 |
| calc256 | edit | 48.36 | 57.96 | 53.68 |
| async-session | first | 44.1 | 46.31 | 47.4 |
| async-session | warm | 40.51 | 10.16 | 9.77 |
| async-session | edit | 41.5 | 46.21 | 45.03 |
| task-flow | first | 533.62 | 529.52 | 534.53 |
| task-flow | warm | 495.02 | 21.93 | 21.85 |
| task-flow | edit | 497.84 | 519.76 | 502.84 |

Edited builds reused 256, 3 and 9 checked functions respectively.
On these workloads an edit still cost more with caching than with the
cache disabled. Prefer a live session for continuous editing. Use disk
caching for repeated builds with a significant share of unchanged inputs.
