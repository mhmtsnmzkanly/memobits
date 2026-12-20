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
   `Output` distinguishes an application entry from library exports.
   The component setting selects component-compatible core Wasm. The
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
