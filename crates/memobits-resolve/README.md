# memobits-resolve

Loads reachable local modules from an application entry or library export roots.
It checks imports and preludes, module visibility, lexical names and shadowing,
annotation names, duplicate declarations/members, and enum variant paths.
Diagnostics retain source spans for the CLI renderer. Application entries must
refer to functions; library roots must be public.

One index per resolution locates a module and its original source ID.
Sorted inputs use a lower bound on the borrowed module slice. Unsorted
inputs use a map retaining the first position of duplicate names. Module
prefixes are probed at component boundaries from longest to shortest after
reserved namespaces. Package exports use exact lookup before shorter
component prefixes. Neither index grants visibility or host permissions.

Resolution constructs the Core fallback bindings once per invocation.
A module shares them until it shadows a name, supplies a package prelude
or adds explicit imports. The name checker and constant folder retain
their own scoped view. Provider conflicts are classified once per source
and reported in provider order. A visited module can still be the target
of a new reference that requires its own visibility check.

Reachability is currently module-level. The resolver loads reachable modules
and checks their declarations, including unused functions. The
[project loader](../memobits-project/README.md) separately checks selected
exports even if the target never calls them.

Enum variant paths in expressions and in `match` patterns are checked through local aliases
(`type S = Shape;`, chains included, NE004 for an unknown variant); a path through an alias of an
imported enum is expanded and checked by the module loader (ME006/ME007). Pattern bindings are
scoped to their arm.

`SymbolTable::references()` records the containing declaration, source span
and target `SymbolId` for resolved top-level uses. Import aliases and public
re-exports lead to the defining symbol. Local bindings shadow a global only
after their initializer. Uses inside cast operands, target types and tuple
elements also reach this index, including calls after an early return. This
dependency walk leaves ordinary unknown names to type analysis. Package
paths still request their selected export modules and undergo the same
visibility checks as calls outside casts and tuples.
Type analysis selects receiver methods and operators.
See the [resolver tests](tests/roots.rs).

`memobits-project` and the CLI load the package graph. Complete public-signature
visibility closure remains open. Direct exposure of private local types in public
functions, aliases, fields, and enum payloads is rejected (ME010). Imported annotation targets must be types, but
complete value/type namespace validation remains for semantic analysis.

## Parse reuse

Editor sessions use `ParseCache` to keep at most one raw syntax revision
per visited module name, including unsaved text. Modules at or above 1 MiB
of UTF-8 input bypass that cache and evict any previous entry for the name.
The [compiler session](../memobits-compiler/README.md) can still reuse the
resolved program. When a new file sorts before an existing one,
the old revision remains available even if its numeric ID has already been
assigned to another file. A whole-file hit requires identical text. For edits
to a file with the same ID, the parser can also reuse a clean declaration
prefix. Renaming a module or changing both its ID and its text triggers a
fresh live parse.

With the optional `syntax-cache` feature,
[`ModuleCache`](src/module_cache.rs) supports repeated builds in separate
processes. The caller must supply a trusted local snapshot and verify its
compiler identity and checksum before loading it.

`ModuleCache::trusted_snapshot_len()` gives the exact byte count before
serialization. Use `append_trusted_snapshot(&mut bytes)` to extend an existing
generation buffer with the same bytes as `trusted_snapshot()`. The caller owns
the prefix, compiler identity, checksum and total generation budget.

Each resolve reads current files and looks up the SHA-256 of their full
text. Identical inputs share one encoded tree. Each use decodes a private
copy. The original source ID stays with the encoded bytes even when a tree
moves repeatedly. Both caches [rebind spans](../memobits-syntax/src/rebase.rs)
before the loader performs test filtering, resource expansion and name
resolution. Synthetic modules, overrides and parses with warnings or errors
stay outside the disk snapshot.

One disk generation holds at most 4,096 distinct reachable texts and 6 MiB
of encoded data including headers. Files larger than 6 MiB bypass the disk
cache. A full cache or an undecodable tree falls back to parsing. These caps
apply to the snapshot, not total process memory. The
[regressions](tests/roots.rs) cover edits, reordering, failed reads, overlays,
changes of target and nested syntax near the parser limit.

Both caches reset their counters each resolve. `hits()` counts whole-file
reuse, including decodes for identical files in the same build. `rebased()`
counts the subset whose current ID differs from the cached live revision
or encoded origin. A disk entry can therefore count as rebased on successive
builds. `ModuleCache::len()` counts distinct stored trees.

```sh
cargo test -p memobits-resolve
cargo test --locked -p memobits-resolve --features syntax-cache module_cache
```
