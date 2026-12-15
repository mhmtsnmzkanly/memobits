# memobits-resolve

Loads reachable local modules from an application entry or library export roots.
It checks imports and preludes, module visibility, lexical names and shadowing,
annotation names, duplicate declarations/members, and enum variant paths.
Diagnostics retain source spans for the CLI renderer. Application entries must
refer to functions; library roots must be public.

Reachability is currently module-level. Unrelated modules are inventoried by the
project crate but their contents are not parsed. All declarations inside a
reachable module are checked, including unused functions.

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

```sh
cargo test -p memobits-resolve
```
