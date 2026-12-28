# memobits-resolve

Loads reachable local modules from an application entry or library export roots.
It checks imports and preludes, module visibility, lexical names and shadowing,
annotation names, duplicate declarations/members, and enum variant paths.
Diagnostics retain source spans for the CLI renderer. Application entries must
refer to functions; library roots must be public.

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
after their initializer. Type analysis selects receiver methods and operators.
See the [resolver tests](tests/roots.rs).

`memobits-project` and the CLI load the package graph. Complete public-signature
visibility closure remains open. Direct exposure of private local types in public
functions, aliases, fields, and enum payloads is rejected (ME010). Imported annotation targets must be types, but
complete value/type namespace validation remains for semantic analysis.

## Parse reuse

Editor sessions can use `ParseCache` for in-memory text and unchanged
declaration prefixes. With the optional `syntax-cache` feature,
[`ModuleCache`](src/module_cache.rs) supports repeated builds in separate
processes. The caller must supply a trusted local snapshot and verify its
compiler identity and checksum before loading it.

Each resolve reads current files and reuses a successful parse only when
the source ID and SHA-256 of the full text match. Inserting a module that
sorts earlier can change later source IDs, forcing a fresh parse so spans
stay accurate. The loader applies test filtering, resource expansion and
name resolution again. Synthetic modules, editor overrides and parses with
warnings or errors stay outside the snapshot.

One generation holds at most 4,096 reachable modules and 6 MiB of encoded
data. A full cache or an invalid tree falls back to parsing. The
[regressions](tests/roots.rs) cover source edits, reordering, failed reads,
changes of target and nested syntax near the parser limit.

```sh
cargo test -p memobits-resolve
cargo test --locked -p memobits-resolve --features syntax-cache module_cache
```
