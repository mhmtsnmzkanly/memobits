# Language Server Protocol

## Launch and project selection

Run `mb lsp` from any directory. The server communicates only on stdin/stdout
using JSON-RPC 2.0 messages framed by `Content-Length`. The server rejects
incoming message bodies larger than 64 MiB. The LSP client's
`workspaceFolders` select the workspace roots; if absent, `rootUri` supplies one
root. For each root, if its directory contains `project.toml`, the server loads
its discovered Memobits source modules. Otherwise it scans the workspace for
`.mb` modules using the project module-path rules. The server accepts folder
additions and removals while running.

The server supports full-document and ranged `didChange` updates. Change events
are applied in order to the in-memory text before diagnostics are published;
`didSave` reloads from disk, and `didClose` returns the document to its saved
on-disk contents. Definition, completion and document formatting run
asynchronously and respond with JSON-RPC error `-32800` when canceled.
`shutdown` and `exit` follow the LSP lifecycle.

## Features

- Syntax errors and parser warnings are published for every tracked document.
- Workspace diagnostics run package resolution, type checking, lowering and
  ownership checking against the current in-memory text of open buffers. After
  type errors in bodies or declarations, validated diagnostic IR also reports
  ownership errors in functions that do not depend on the failed code in the
  same update. Syntax and name-resolution errors still block further
  analysis. See
  [F38 in known limits](known-limits.md#diagnostics-after-errors-f38).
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
- `textDocument/formatting` applies the [`mb fmt` rules](formatting.md)
  to the current buffer. It returns one edit replacing the entire document
  when formatting changes it, or no edits if the source is unchanged,
  unavailable or cannot be formatted.

## Limits and recovery

References, rename and semantic tokens remain open. Cancellation cannot
interrupt loading a package graph, but the server suppresses the canceled
result. A panic in an asynchronous request handler returns an internal error.
If semantic analysis panics, the server logs the error on stderr and
continues to publish syntax diagnostics.

## Verification

The [CLI integration tests](../../crates/memobits-cli/tests/lsp.rs) start
`mb lsp` as a child process and exchange framed JSON-RPC messages.
They check initialization capabilities,
import-aware workspace completion and definition in the presence of a duplicate
name, local parameter/binding navigation and completion, semantic type
diagnostics from an unsaved buffer, full and ranged text changes, virtual module
resolution, document formatting and orderly shutdown.
