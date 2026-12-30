# Language Server Protocol

## Launch and project selection

Run `mb lsp` from any directory. The server communicates only on stdin/stdout
using JSON-RPC 2.0 messages framed by `Content-Length`. The server rejects
incoming message bodies larger than 64 MiB. Headers including the blank
separator have an 8 KiB aggregate limit. A duplicate Content-Length or a
truncated header ends the session with a framing error. The LSP client's
`workspaceFolders` select the workspace roots; if absent, `rootUri` supplies one
root. For each root, if its directory contains `project.toml`, the server loads
its discovered Memobits source modules. With no manifest, a
[Web project](../../crates/memobits-runner/web/platform/build.md) uses
`policy.json`, `src/main.mb` and SDK modules from the tool installation.
The SDK is available for navigation. Project rename edits and project-wide
formatting exclude those SDK files. The policy is read from disk.
Otherwise the server scans the workspace for
`.mb` modules using the project module-path rules. The server accepts folder
additions and removals while running.

After `initialized`, the server checks configured roots and omits empty
startup reports for clean source files. It advertises save notifications.
A client can send `workspace/didChangeWatchedFiles` to refresh the workspace
and its local dependencies. The server does not register watchers. Open
source buffers take precedence during refresh. Save changes to `project.toml`
and `policy.json` to validate them on disk. See the
[dependency replay](../development/editor-checks.md).

The server supports full-document and ranged `didChange` updates. Change events
are applied in order to the in-memory text before diagnostics are published;
stale versions are ignored without republishing diagnostics. Open buffers survive `didSave`. On `didClose`
the server reloads a tracked file from disk or clears its diagnostics if
the workspace no longer contains it. Local file URI aliases share one
canonical document. Responses use the open client's spelling and UTF-16
offsets. The deepest matching root takes precedence. If dependencies are
missing, navigation still uses the local project's source directory.

Definition, completion, formatting, document symbols, references, rename
preparation, rename, code actions and semantic tokens run asynchronously.
Canceled requests return JSON-RPC error `-32800`.
At most four asynchronous requests are active. Queued input has sixteen
credits. A frame uses one credit per 4 MiB of body length rounded up, so at
most sixteen messages totaling at most 64 MiB on the wire can wait for
dispatch. The reader can hold one additional frame. Parsed JSON, active
requests and project state can use more memory than the wire limit.
A full window applies backpressure to stdin. The reader signals cancellations
as it reads them, without waiting for dispatch. A cancellation behind unread
frames can still be delayed. Completion replies bypass the input window.
Normal shutdown and EOF drain outstanding replies.

## Revision lifetime

An in-flight request keeps the document revisions captured at dispatch.
Each accepted change or save with different text creates a fresh revision,
even if a save keeps the same client version. An identical save reuses the
revision. Parsing returns its original tokens in the same lexer pass, including
syntax recovery. Requests can share an immutable
parse, tokens and local symbol index within that revision. An edit to a
tracked file without a preceding open also establishes an in-memory overlay
until close.

Navigation keeps top-level names, kinds and byte spans for each immutable
document. It resolves module aliases against the requesting workspace.
An interrupted scan cannot install an incomplete index. Closed documents
can retain this index without keeping a parse tree. For a matching open
buffer, a resolution with no errors or warnings can establish an empty
syntax diagnostic list before navigation asks for tokens. See the
[editor replay](../development/editor.md) for the memory and latency costs.

Before publishing diagnostics the server refreshes the workspace inventory,
checks closed files by content and clears removed files. Open buffers take
precedence. The server resolves dependencies and resources on each publication.
Each active root has an [incremental session](../../crates/memobits-compiler/README.md#incremental-sessions).
For source dependencies each root can also keep one in-memory
[export index generation](../../crates/memobits-project/README.md).
Inventory, diagnostics and navigation recheck the full text of each
selected module, including the request's own overrides. Concurrent
queries can fall back to a fresh parse when the session is busy. The
editor never writes these indexes or unsaved trees to the CLI build cache.
The compiler session can reuse an unchanged module's raw parse after a
source ID change. Modules of 1 MiB or more of UTF-8 source bypass this
parse cache but still qualify for semantic reuse. All locations, including
related diagnostics, follow the new ID. A comment edit can preserve a
checked revision when resolved syntax, spans and other inputs still match.
When comments or whitespace move later declarations, the session can also
relocate spans within unchanged items. It can also rebuild several independent
scalar bodies in one revision even when their edits move later declarations.
It checks unchanged signatures, item identity, resolved references and nested
source locations before accepting this path. Navigation uses the current text.
See the [revision checks](../development/syntax-reuse.md#editor-revisions).
[Function body reuse](../../crates/memobits-compiler/README.md#function-body-reuse)
can skip repeated typing and lowering of independent computations and
unchanged ordinary callers. For [eligible declaration edits](../development/syntax-reuse.md#editor-revisions)
the editor follows public and private scalar signature and record field
edits across modules, including inferred uses and expressions after an
early return. Declarations with nonliteral parameter defaults and calls
that expand those defaults receive fresh checks. Declaration reuse needs
stable locations and a matching resolution environment. Broader analysis
can still retain an independent scalar computation at a new position when
its identity, source bytes, resolved syntax and signature match. The
compiler checks dependent callers again. After an error, a repair can use the previous
successful revision when the inputs still qualify.
Previously validated functions can reuse move and loan results when their
IR and dependencies match. This includes a [uniform move](../development/syntax-reuse.md#editor-revisions)
of all source sites in a function at the same slot. Diagnostics, labels and
trap locations still refer to the current text. Removed roots lose their
sessions. A disk change alone does not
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
- Once semantic and ownership checks succeed, the server also checks
  aggregate layouts and internal record call signatures for Core. It
  caches these diagnostics with the checked revision. This catches layout
  errors such as [overflow in an array field](known-limits.md#engine-and-tooling-boundaries)
  without generating every function body. Build the target artifact to
  check emission, stack frames and export adapters.
- Definition and completion use the open source text to resolve package
  exports. A broken export produces PE003 on the importing project's
  `project.toml`. Project graph errors have no source range and use the
  start of the manifest. Repairing the dependency or removing the root
  clears the manifest diagnostic. The manifest itself is read from disk.
- Secondary diagnostic locations appear in `relatedInformation`, including
  the start and later use of a conflicting loan. The CLI renders these
  as notes. Errors without a source range such as ME006 for a missing
  application entry after a syntax error can appear only in CLI output.
- Source dependencies with isolated memory, including `external = true`,
  are prebuilt for diagnostics. Open buffers determine export visibility
  and the compiled library signature. An incompatible call is marked at
  the caller. Errors inside an isolated library use its own source spans
  and can prevent the root from being checked until the library is valid.
  [Overlay tests](../../crates/memobits-cli/tests/lsp.rs) exercise two aliases,
  a changed return type, an invalid body, repair and close.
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

- `textDocument/codeAction` offers a `quickfix` for a single SE002 that
  explicitly expects a semicolon, colon or comma. For example, requesting a
  fix at `i32` in `fn read(x i32) { }` inserts a colon after `x`. The edit
  uses the open URI, document version and UTF-16 position. The client
  decides whether to apply it. See [punctuation fixes](#punctuation-fixes).
- `textDocument/documentSymbol` lists top-level functions, types, interfaces
  and constants in source order, including unsaved declarations. Clients
  advertising `hierarchicalDocumentSymbolSupport` receive a declaration
  range and a name-only `selectionRange` for each entry. Other clients get
  flat locations with the open URI and the name range. Both use UTF-16.
- `textDocument/references` returns sorted, unique source locations for
  local bindings and resolved top-level symbols. The declaration is included
  when requested. A use through an import alias counts as a reference.
- Clients advertising `textDocument.rename.prepareSupport` receive
  `renameProvider.prepareProvider`. Send `textDocument/prepareRename` at
  a declaration or use to get the editable identifier's UTF-16 range
  and current spelling as `placeholder`. A null result means the server
  cannot safely offer a rename there. For an explicit import alias,
  select the original name in the import or its declaration.
- `textDocument/rename` returns a workspace edit for supported bindings.
  Explicit aliases keep their spelling. The server applies the proposed
  edits to a temporary snapshot and checks resolution and types first.
  Clients advertising `workspace.workspaceEdit.documentChanges` receive
  one `TextDocumentEdit` per file with that open buffer's captured version
  or null for a closed file. Other clients receive `changes`.
- `textDocument/semanticTokens/full` returns delta-encoded UTF-16 tokens.
  Classification uses lexical and syntactic context, so highlighting can
  work while a file contains errors. It does not infer receiver types.

## Punctuation fixes

During initialization the client must advertise `quickfix` in the literal
code action kind set and support `workspace.workspaceEdit.documentChanges`.
Only versioned, open `.mb` buffers up to 256 KiB qualify. SDK modules are
excluded. The requested range must touch the parser diagnostic. A nonempty
diagnostic context must include the same source, code, range and message.
Requests with more than 64 diagnostics or a kind filter excluding
`quickfix` receive no actions.

A save that replaces text without advancing the version invalidates pending
quick fixes across the open buffer's version history. Closing or reopening
the buffer also revokes pending fixes, even if the next open reuses a
version number. Skipped changes, clamped or reversed ranges,
inconsistent UTF-16 range lengths and unversioned updates also suspend
quick fixes. Further incremental edits cannot reestablish the contents of
the buffer. Send a full versioned replacement or reopen the file with its
current version to restore fixes. Any later edits in the same batch must
also have valid ranges.

The server inserts punctuation immediately after the preceding token,
before any intervening comment or whitespace. It reparses the edited text
once and offers the edit only if the entire file parses without errors.
The action makes no type or ownership guarantee. The normal diagnostic
pipeline checks the resulting buffer after the client applies the edit.
The [stdio regression](../../crates/memobits-cli/tests/lsp.rs) covers
unsaved revisions, stale diagnostics, comments, URI aliases and UTF-16.

## Limits and recovery

Rename and preparation return null for unsupported or ambiguous targets,
external or manifest-bound definitions, changes across packages, SDK edits,
unsafe pattern edits and untrusted open revisions. A complete versioned
buffer replacement restores trust after a malformed incremental change.
Requests normally identify the document by URI. If the client also supplies
`textDocument.version` for document symbols, preparation or rename, it must
match the trusted version captured at dispatch. Preparation checks the
current binding without changing its name. Rename checks the proposed name
again. For both requests the worker rereads closed targets and rejects
changed or missing files. Before replying, the server checks that the
initiating document and all edit targets still have the same revisions.
Closed files can change after the disk check. Legacy edits carry no
version, so clients should discard a reply if their buffers have advanced.

A whole-word match for the requested name in an edited document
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

## Burst profiling on Linux

Use [editor_burst.py](../compiler/tools/editor_burst.py) with existing matched
binaries. The probe writes one JSON object per run. It separates startup from
opening the initial document, records publication times relative to launch
and checks formatted text against the requested revision. Cancellation may
race a completed reply. Inspect the requested and observed cancellation
flags separately. The outstanding counts refer to client requests and
versions awaiting replies, including time spent writing to the pipe.
Linux memory fields are in KiB. VmPeak includes virtual stack reservations.
VmHWM measures resident memory. Thread sampling can miss short-lived workers.

```sh
python3 -B docs/compiler/tools/editor_burst.py "$old" "$new" --functions 300 --burst 24 --versions 3
python3 -B docs/compiler/tools/editor_burst.py "$new" "$old" --cancel-every 0
python3 docs/compiler/refactor/semantic-latency.py "$old" --compare-diagnostics "$new"
```

For a separate diagnostic run build with `--features editor-timings`.
The burst probe enables `MEMOBITS_REQUEST_TIMINGS` and collects dispatch
queue time, active request count and deferred input count. Queue time
starts after a complete frame arrives. The serial and burst edit probe
uses its own timings for parsing, semantic work and publication.

```sh
cargo build --locked --release -p memobits-cli --bin mb --features editor-timings
python3 docs/compiler/tools/editor_profile.py target/release/mb 0
python3 -B docs/compiler/tools/editor_burst.py target/release/mb
```
