# Language Server Protocol

Status: initial stdio server implemented, updated 2026-12-06.

## Launch and project selection

Run `mb lsp` from any directory. The server communicates only on stdin/stdout
using JSON-RPC 2.0 messages framed by `Content-Length`. The LSP client's
`workspaceFolders` select the workspace roots; if absent, `rootUri` supplies one
root. For each root, if its directory contains `project.toml`, the server loads
its discovered Memobits source modules. Otherwise it scans the workspace for
`.mb` modules using the project module-path rules. The server keeps documents and semantic
diagnostics associated with those roots. It also accepts folder additions and
removals while running, and falls back to `rootUri` for clients that do not
provide workspace folders.

The server supports full-document and ranged `didChange` updates. Change events
are applied in order to the in-memory text before diagnostics are published;
`didSave` reloads from disk, and `didClose` returns the document to its saved
on-disk contents. Definition and completion requests run asynchronously,
respond with JSON-RPC cancellation error `-32800` when canceled, and check the
cancellation token while scanning workspace symbols and completion results.
`shutdown` and `exit` follow the LSP lifecycle.

## Features

- Syntax errors and parser warnings are published for every tracked document.
- Workspace diagnostics run package resolution, type checking, lowering and
  ownership checking against the current in-memory text of open buffers. After
  type errors in bodies or declarations, validated diagnostic IR also reports
  ownership errors in functions that do not depend on the failed code in the
  same update (see F38 in the known limits).
- Source dependencies marked `external = true` are prebuilt for diagnostics;
  open-buffer overrides are used while compiling their package artifacts.
- Newly opened `.mb` files under the project source root participate in
  workspace module resolution without first being written to disk.
- Go-to-definition follows same-module definitions and direct, grouped or
  module-only imports to a unique top-level declaration, and follows visible
  function and closure parameters, local and loop bindings, and match-arm
  pattern bindings to their declaration.
- Completion returns language keywords and top-level symbols from the current
  module and modules named by direct, grouped or module-only imports, plus
  visible function and closure parameters, local and loop bindings, and
  match-arm pattern bindings.

The semantic pipeline stops after the first failing phase to avoid cascading
errors; for example, type checking is skipped when package resolution fails.
Local navigation handles function and closure parameters, block and loop
bindings, match-arm bindings, and nested expression-block scopes. Closure
captures are represented by their enclosing local declarations. Direct source-package aliases,
grouped symbol imports and module-only imports resolve for top-level symbols.

## Verification

The `memobits-cli` LSP integration test starts `mb lsp` as a child process and
exchanges framed JSON-RPC messages. It checks initialization capabilities,
import-aware workspace completion and definition in the presence of a duplicate
name, local parameter/binding navigation and completion, semantic type
diagnostics from an unsaved buffer, full and ranged text changes, virtual module
resolution and orderly shutdown.

References, rename, formatting, and semantic tokens remain open. A cancellation
may arrive while a package graph is loading; those library calls are not
interruptible, but the canceled response is still suppressed.
