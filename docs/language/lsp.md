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
stale versions are ignored without republishing diagnostics. Open buffers survive `didSave`. On `didClose`
the server reloads a tracked file from disk or clears its diagnostics if
the workspace no longer contains it. Local file URI aliases share one
canonical document. Responses use the open client's spelling and UTF-16
offsets. The deepest matching root takes precedence. If dependencies are
missing, navigation still uses the local project's source directory.

Definition, completion, formatting, references, rename and semantic tokens run
asynchronously and respond with JSON-RPC error `-32800` when canceled.
`shutdown` and `exit` follow the LSP lifecycle.

## Revision lifetime

An in-flight request keeps the document revisions captured at dispatch.
Each accepted change or save with different text creates a fresh revision,
even if a save keeps the same client version. An identical save reuses the
revision. Parsing returns its original tokens in the same lexer pass, including
syntax recovery. Requests can share an immutable
parse, tokens and local symbol index within that revision. An edit to a
tracked file without a preceding open also establishes an in-memory overlay
until close.

Before publishing diagnostics the server refreshes the workspace inventory,
checks closed files by content and clears removed files. Open buffers take
precedence. The server resolves dependencies and resources on each publication.
Each active root has a [single-revision session](../../crates/memobits-compiler/README.md#incremental-sessions).
Unchanged modules reuse raw parses, and identical resolved inputs reuse
checked results. [Function body reuse](../../crates/memobits-compiler/README.md#function-body-reuse) skips repeated typing and lowering of independent computations and unchanged ordinary callers under stable declarations. Generic and closure producers are checked again while ordinary callers can still reuse their bodies. Changes to declarations and unsupported bodies trigger broader analysis.
Previously validated functions can reuse move and loan results when their
IR and dependencies match. Removed roots lose their sessions. A disk change alone does not
trigger a publication. There is no background file watcher or atomic
filesystem snapshot across roots.

## Features

- Syntax errors and parser warnings are published for every tracked document.
- Workspace diagnostics run package resolution, type checking, lowering and
  ownership checking against the current in-memory text of open buffers. After
  type errors in bodies or declarations, validated diagnostic IR also reports
  ownership errors in functions that do not depend on the failed code in the
  same update. Syntax and name-resolution errors still block further
  analysis. See
  [F38 in known limits](known-limits.md#diagnostics-after-errors-f38).
- Definition and completion use the open source text to resolve package
  exports. A broken export produces PE003 on the importing project's
  `project.toml`. Project graph errors have no source range and use the
  start of the manifest. Repairing the dependency or removing the root
  clears the manifest diagnostic. The manifest itself is read from disk.
- Secondary diagnostic locations appear in `relatedInformation`, including
  the start and later use of a conflicting loan. The CLI renders these
  as notes. Errors without a source range such as ME006 for a missing
  application entry after a syntax error can appear only in CLI output.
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

- `textDocument/references` returns sorted, unique source locations for
  local bindings and resolved top-level symbols. The declaration is included
  when requested. A use through an import alias counts as a reference.
- `textDocument/rename` returns a workspace edit for supported bindings.
  Explicit aliases keep their spelling. The server applies the proposed
  edits to a temporary snapshot and checks resolution and types first.
- `textDocument/semanticTokens/full` returns delta-encoded UTF-16 tokens.
  Classification uses lexical and syntactic context, so highlighting can
  work while a file contains errors. It does not infer receiver types.

## Limits and recovery

Rename returns null for unsupported or ambiguous targets, external or
manifest-bound definitions, changes across packages, and unsafe pattern
edits. A whole-word match for the requested name in an edited document
can prevent a rename, including occurrences in comments or strings.
References are limited to the active source graph and available buffers.
Cancellation cannot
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
resolution, formatting, alias and folder changes, references, rename
preflight, Unicode positions, cancellation and orderly shutdown.
