# Native platform host

`mb platform FILE.wasm --policy POLICY.json` and
`mb-runtime platform FILE.wasm --policy POLICY.json` run a persistent Core
application. Use `--engine wasmi` or `--engine wasmtime` to select an engine.
The default is Wasmi. Each turn receives one event through the scalar wire
imports and emits a bounded batch of commands. A turn returning the configured
`stopOnResult` or issuing shutdown ends the session. The default prints the
last i32 result. `--exit-code` uses it as the process status. Fuel applies to
each turn. An idle session fails after 30 seconds by default.

The artifact must be a standalone CLI application requesting only `custom`.
Its memory must have an explicit maximum of at most 256 pages by default. Start functions,
tables, tags, other imports, components and package dependencies are rejected.
The trusted policy may raise the module limit to 16 MiB and the memory limit to
4096 pages. Queue capacity is at most 128 events and the turn limit is at most
1,000,000. Invalid limits are rejected. The existing `run` command and its grants remain unchanged. A custom import is
a host capability. Run only artifacts you intend to authorize with this host.

## Policy

A policy is a local JSON file. All grants default to denied. This example uses
a directory created by the operator and an explicit SQLite database path.

```json
{
  "grants": ["timer", "files", "storage", "system"],
  "dirs": {
    "1": {"path": "/tmp/memobits-data", "read": true, "write": true, "delete": false}
  },
  "storage": {"path": "/tmp/memobits.sqlite", "namespace": "demo", "keys": [1, 2]},
  "limits": {"moduleBytes": 4194304, "pages": 256, "queue": 128, "turns": 100000},
  "idleMs": 30000,
  "stopOnResult": 42
}
```

`dirs` names are numeric capability IDs. Guest file names are single ASCII
children of the granted directory, and symlinks cannot be opened as files.
The host limits chunks to 64 KiB, open files to 16, and total transfers to
1 GiB per session. Directory grants should contain only data intended for the
guest. Named directory grants require Unix atomic no-follow support and are
rejected on other platforms. System temporary files are anonymous and removed
when closed. File locks are advisory where supported.

The `process` grant additionally requires `commands`, a map from numeric IDs
to objects with an absolute `path`, fixed `args` array and optional
`timeoutMs` and `cwd`. The working directory defaults to the resolved
program's parent. Executable paths and working directories must be absolute,
owned by root or the host user, and have no group or other write permission
on any ancestor. Writable directory grants and the storage directory cannot
overlap the working directory or executable installation tree. For programs
in bin, sbin or libexec, the installation tree includes the enclosing directory unless
that directory is the filesystem root. The environment is cleared and the configured path is preserved as
argv[0]. Guests cannot select executable paths or arguments. Process execution
requires Unix. Termination sends SIGTERM
and the timeout or session cleanup kills and reaps the direct child. Commands
are trusted programs with the host user's OS privileges. They can create
descendants or access other resources, so grant only programs and runtime
dependencies you trust. Ownership and mode checks cover the resolved paths
and their ancestors. The operator must keep the installation and its runtime
dependencies immutable to untrusted users.

HTTP uses the `network` grant, an `endpoints` map, an exact `origins` array,
and optional `httpMethods` keyed by endpoint ID. GET is the default method.
HTTPS is required except for loopback HTTP. Redirects and proxies are disabled.
Native sockets use the separate `native-network` grant and
`nativeNetwork.routes` mapping IDs to loopback `address` and an
`operations` array. They do not grant arbitrary DNS or non-loopback access.
SQLite keys are explicitly listed and isolated by namespace. Its path is
chosen by the operator, and the database survives session exit.

## Native wire operations

The shared wire protocol uses six i32 arguments and a UTF-8 or binary payload.
A completion has kind 2, request ID and status. Immediate rejection has kind 3.
Status 1 means denied, 2 invalid, 3 I/O failure, 4 limit, and 5 unavailable.
The following operations are available to typed SDK wrappers. Unlisted
operations are denied.

| Operation | Arguments | Result |
| --- | --- | --- |
| 1000 | request, directory | JSON list of child names |
| 1001 / 1002 | request, directory; name payload | Create / delete file |
| 1003 | request, directory; name payload | Size in x, type in y (1 file, 2 directory) |
| 1004 | file ID, directory, mode; name payload | Open read (0), create new (1), append (2) |
| 1005 | request, file, count | Binary chunk, length in x |
| 1006 | request, file; binary payload | Written count in x |
| 1007 | request, file, offset | Seek from start |
| 1008 | file | Close |
| 1009 / 1010 | request, directory; name payload | Create / remove empty directory |
| 1100 | process ID, command ID | Start fixed command |
| 1101 | request, process; binary payload | Queue stdin |
| 1102 / 1103 | process | Close stdin / terminate |
| 1400 | request | JSON OS, architecture and parallelism |
| 1401 | file ID | Anonymous temporary file |
| 1402 | request, file | Acquire exclusive advisory lock |
| 1403 | file | Release lock |
| 1404 | none | End session |

Process output arrives as binary events 160 (stdout) and 161 (stderr).
Event 162 follows output and carries the exit code in x. Publication releases
the process ID for immediate reuse. A process is bounded
to 1 MiB per output stream. Timer events have kind 50 and use operations 300
and 301 with the `timer` grant. Timers accept 10 to 86,400,000 ms, with at most
64 active timers. Browser-only DOM, graphics and UI operations
are unavailable in the native host. Native process and socket grants are
trusted host capabilities, separate from browser Worker isolation.

## Network and database policy

HTTP requests use the `network` grant. Streaming additionally requires
`streams`. Endpoint IDs select complete URLs from policy. The host rejects
URL credentials, redirects, nonapproved origins and nonloopback cleartext HTTP.
Requests and responses are bounded. Browser CORS rules apply to browser
requests. Native requests do not use the browser's CORS enforcement.

The `native-network` grant enables loopback TCP, UDP, HTTP listeners and
WebSockets. Each route specifies an address and permitted operations such as
`tcp-connect`, `tcp-listen`, `http-listen` and `ws-listen`. Use port zero
for an ephemeral listener and read the assigned port from the completion.
These listeners bind only to loopback. A route may specify a single
`corsOrigin` for HTTP responses. A WebSocket listener accepts only clients without Origin unless
`wsOrigin` names the required exact HTTP(S) origin. See the
[network protocol](../../crates/memobits-runner/src/platform/net/PROTOCOL.md)
and [SDK examples](../../crates/memobits-runner/platform/README.md).
Socket resources must be closed explicitly
or are released on session exit.

The `storage` grant permits key operations only for the listed keys in its
namespace. Chunk operations additionally require `streams`. Native SQL
operation 1300 selects an operator-approved statement from
`storage.statements`. Each numeric ID maps to an object with `sql` and
`mode` (`read` or `write`). The payload is a JSON array of scalar bound
parameters. Read results contain `columns` and `rows` arrays. The operator
must scope each approved statement to the intended tables and tenant.
Statement IDs confer the full authority of their SQL. SQL execution has
a VM deadline and result-size limits.
