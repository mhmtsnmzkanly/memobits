# Reusing parses across builds

A fresh `mb build --cache-dir DIR` process can reuse syntax even when a
changed function requires a new artifact. The cache is opt-in. No daemon
is needed. The [source loader](#source-loading) shares
work across exports and aliases within one graph, even without a cache.

The in-process incremental checker resolves the graph on every request.
It shares immutable project metadata only for an equal project and target.
After an error it checks the selected repair baseline again. Relocation
copies retained functions and inserts rebuilt functions in their original
positions. It compares every symbol field by reference after translating
the span. An extension declaration resolves its method signatures once
within a check. Visibility and generic receiver substitutions are still
computed for each use. Neither optimization changes disk cache keys.

## Try it

With the default CLI built, run these commands from the repository root.
Choose a new private directory for the cache and keep it separate from
the output set.

```sh
mb="$PWD/target/release/mb"
work=$(mktemp -d)
for name in first second; do
    "$mb" build --core --project examples/apps/reading-parser/project.toml \
        --cache-dir "$work/cache" --output "$work/$name.wasm"
done
cmp "$work/first.wasm" "$work/second.wasm"
```

The first build reports `Syntax reused: 0 export indexes, 0 module trees`.
With these sources the second reports a build cache hit and
`Syntax reused: 14 export indexes, 2 module trees`. The 14 indexes cover every
selected module of the portable dependency. The two trees are the
application entry and the portable text module. Editing that entry alone
can preserve all 14 indexes and one tree. These counters describe distinct
retained export inputs and restored parser results. They are independent
of the numbers of functions lowered or emitted.

## What a hit proves

| Stage | Evidence required | Work repeated on every invocation |
| --- | --- | --- |
| [Export validation](../../crates/memobits-project/src/export_cache.rs) | Same compiler and SHA-256 of current full source text | Read selected modules in target order. Check each current manifest selection against the first matching declaration's visibility. |
| [Resolver](../../crates/memobits-resolve/src/module_cache.rs) | Same compiler and exact text digest. Rebind spans if the source ID changed. Only successful, warning-free, file-backed parses qualify. | Discover reachable modules, load current bytes, filter tests for the requested target, apply resource substitutions, resolve names and collect diagnostics. |
| [Artifact and function reuse](../../crates/memobits-compiler/README.md#wasm-body-cache) | Independent revision, semantic, optimization or Wasm body evidence | Validate the current graph, applicable lock, binary inputs and resource contents before artifact lookup. Rebuild and validate changed programs according to the existing reuse rules. |

The export index contains no spans or alias-specific bindings. Identical
texts under different paths can share that index and one encoded raw
tree. Every use decodes a fresh tree. The resolver retains the encoded
origin and [rebinds source spans](../../crates/memobits-syntax/src/rebase.rs)
including loop labels when IDs change. A mixed origin during rebinding
requires a fresh parse. See [editor revisions](#editor-revisions) for semantic checks. Current paths, package identities and resource
roots come from the current graph. There is no previous resolution,
resource payload or authorization decision in the syntax section.
Expanded byte nodes cannot be encoded. Generated providers, synthetic
modules and unsaved overrides stay out of the disk tree cache.

The [editor](../language/lsp.md) retains one in-memory visibility cache
per root alongside its existing incremental compiler session. A request
uses its own current overlays. A busy session can cause a cold graph
load without waiting for another request. Removing the last dependency
clears the retained indexes on a successful cached load. Closing an
unsaved file returns to the disk text. Editor operations never read or
write the CLI cache.

## Storage and limits

- The [reader](../../crates/memobits-cli/src/build_cache/syntax.rs) checks
  output conflicts before opening the trusted file. It preserves the
  priority of graph, lock and resolution diagnostics over deferred cache
  errors. A single opened file supplies both early and late reads.
- The [writer](../../crates/memobits-cli/src/build_cache.rs) uses the
  existing atomic publication of `memobits-v1.bodies`. Private generation
  `MB-build-6` adds a length-delimited syntax section before the executable.
  The section checksum covers the compiler identity, the index length and
  both payloads. The compiler fingerprint includes source, crate manifests,
  Cargo.lock, toolchain, target and build configuration. Older generations
  miss once. Public artifacts and the platform ABI are unchanged.
- The total file budget remains 64 MiB. The syntax section allows 2 MiB
  for indexes and 6 MiB for up to 4,096 distinct texts, plus 68 framing bytes.
  These limits describe encoded bytes. Reading, decoding and retaining
  live records can require additional RAM. Individual trees are admitted
  whole. Files over 6 MiB bypass tree storage. The executable, Wasm bodies
  and optimization plans take priority when space runs out. Checked IR
  uses the remaining space up to its own 8 MiB limit.
- A missing, incompatible or oversized file falls back to a fresh build.
  Bad syntax evidence triggers reparsing. An independently valid artifact
  can still match after resolution. A failed source build leaves the
  previous generation available. An exact artifact hit reads without
  rewriting the cache. If only an unreachable selected file changed,
  that file can therefore be reparsed until a later artifact miss saves
  a new generation. Isolated libraries still compile separately and the
  resulting graph rechecks their interfaces.
- Use a private trusted cache per project and configuration. The file can
  contain source literals and executable code. Checksums detect accidental
  damage. They cannot authenticate a writer. No timestamp shortcut,
  filesystem-wide snapshot, concurrent writer coordination or shared
  remote cache is provided. Builds without `--cache-dir` retain ordinary
  parsing. The option still excludes `--tests` and source execution.

## Source loading

The [project loader](../../crates/memobits-project/src/graph.rs) checks selected
exports in sorted order. It reads a declaring file once per canonical path
and reuses its visibility index across targets. An empty import list selects
all exports. Even an unused selected declaration can therefore block the build.
The [CLI](../../crates/memobits-cli/src/external_sources.rs) keeps the graph
when preparing isolated packages leaves the edges unchanged. Preserve lock
checks, error ordering and current resource bytes on every path.

## Editor revisions

Keep parsed text, semantic evidence and generated bodies separate. A source
ID change requires rebinding each syntax span. A shifted function must match
the old text and structure under a checked offset. Ambiguous correspondence,
stale dependencies or spans outside the function invalidate reuse. See the
[relocation tests](../../crates/memobits-compiler/tests/snapshot/relocation.rs).

A shifted local edit copies just the header for comparison, retaining the
opening brace and relative spans. Its changed body still needs lowering.
An artifact hit compares borrowed export maps, output kind, component
mode and compile options. It still resolves the graph first so changes
on disk and in embedded resources stay observable.

Declaration changes can invalidate callers even when their text is identical.
Check inferred types, shadowed definitions, field projections and indirect
targets. Compare diagnostics including secondary labels with a cold build
after each edit and undo. The [LSP contract](../language/lsp.md) describes
which open buffers take precedence and when changes become visible.

Run `cargo test --locked -p memobits-compiler --test snapshot hundred_provider_edits`
to exercise 100 edits after an initial revision with an unchanged importer.
The [fixture](../../crates/memobits-compiler/tests/snapshot/declarations.rs)
cycles through public constants, visibility, signature mismatches, syntax
errors, moved values, Unicode span shifts and repairs. It compares each
revision with fresh resolution, diagnostics and typed results, then checks
Core output for valid programs. The [editor probes](../compiler/tools/README.md)
separately sample resident memory after 100 edits and exercise cancellation.

## Measurements

Run the [compiler checks](../compiler/verification.md#regression-corpus) and
use the [paired drivers](../compiler/tools/README.md) for loader, syntax,
revision and editor measurements. Alternate the two compiler builds. Separate
cold startup, cache population, exact hits, retained outputs and changed
modules. Compare CLI process time separately from in-process editor time.
Report cache misses and include unchanged artifacts in the comparison.
