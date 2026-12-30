# Editor checks for local dependencies

A copied [reading-parser](../../examples/apps/reading-parser/project.toml)
keeps its relative path to the portable library. Moving only the application
can break that path. At `9f5c05b9`, `mb check` reported PE001 for the
missing directory. The editor sent no diagnostics after `initialized`.
Opening the TOML file added two SE002 errors from the Memobits parser.

The [language server](../language/lsp.md) now checks the workspace on
`initialized` and sends the project error at the start of `project.toml`.
It skips empty startup reports for clean files. Opening a manifest or Web
policy leaves validation to the project loader, which reads both from disk.
Diagnostics use the selected name, such as `project.toml`, even if a symlink
points at another filename. While that input is open the server uses the
client's URI spelling and clears diagnostics at the previous URI. Closing
it restores the workspace URI if the disk error remains.
To repair the example, restore the relative layout or change the dependency
path in the saved manifest to point at the portable library.

## Refresh and recovery

The server advertises save notifications and accepts client-supplied
`workspace/didChangeWatchedFiles` batches. Each batch refreshes all configured
roots, including their source dependencies. The server does not register
file watchers or read arbitrary paths supplied by events. Without a client
notification a disk change waits for the next publication. Startup performs
a workspace check even when no document opens. Opening a document performs
another check because its text can differ from disk.

A live stdio replay on Linux used sibling application and library directories
under a temporary path containing spaces, `#` and a non-ASCII letter. Both
`internal` and `isolated` source dependencies gave the following results.
The caller returns the library's `answer()` as an `i32`.

| Action | Caller diagnostic |
| --- | --- |
| Start with an integer result | None |
| Change the library result on disk to a Boolean and notify the server | TE002, also reported by `mb check` |
| Open an unsaved integer repair and send another file notification | None |
| Close the draft without saving it | TE002 |
| Restore the integer result on disk and notify the server | None, also clean in `mb check` |

## Repeatable coverage

Run the [stdio integration tests](../../crates/memobits-cli/tests/lsp.rs)
from the repository root.

```sh
cargo test --locked -p memobits-cli --test lsp
```

- `relocated_example_reports_the_cli_dependency_error_before_opening_source`
  compares the CLI error message with startup and manifest-open reports.
  The temporary path exercises URI escaping without a hardcoded OS error string.
- `project_input_diagnostics_follow_client_aliases_and_clear_previous_uris`
  checks URI changes for both manifest and Web policy errors.
- `symlinked_manifest_keeps_its_logical_uri_and_disk_diagnostic` checks
  a Unix manifest link whose target has a different filename.
- `dependency_overlays_recheck_aliased_calls_and_report_invalid_bodies`
  checks two aliases, both memory modes, a file notification during an
  unsaved signature change, an invalid body, repair and close.

These tests use temporary fixtures and the Cargo-built CLI. The live replay
also changed a closed library on disk between requests in one session.
Windows and macOS results require their own runs.
