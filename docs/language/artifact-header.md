# Artifact header and locator

B16 specifies two projections of the same artifact metadata. The
[codec](../../crates/memobits-package-abi/src/artifact.rs) implements v2.
The CLI and [standalone runner](../../crates/memobits-runner/src/lib.rs)
share the loader. The [package dependency contract](package-dependencies.md)
defines the binary interface. A locator is optional for a self-contained
artifact. If present it must match. An external dependency requires the
locator and the matching dependency directory. Rebuilding refuses to
overwrite unrelated companions. The artifact header carries requests,
and the runner grants access at startup only for the selected host.

## Encoding decision

The owner selected postcard for the Wasm header and JSON for the external
locator. In a preliminary serde comparison, a CLI application named
`args` at version `0.1.0`, requesting console with a 10240-byte stack and
entry `main::main`, produced the following payload sizes in bytes.

| Dependencies | Compact JSON | postcard |
| ---: | ---: | ---: |
| 0 | 196 | 61 |
| 1 | 309 | 141 |
| 10 | 1335 | 861 |

The trial used integer schema 1, string tags `application` and `growable`,
empty optional permissions, required `console` and dependencies named
`library0` through `library9` with version `0.1.0` and 64 hexadecimal hash
characters each. It excluded section framing. The v2 schema uses enum
tags, optional versions and raw digest bytes. Its exact byte fixture is
in the codec tests. The trial measured size only.

JSON remains easy to read from a separate host. A postcard reader must
know the schema and field order. A map-based CBOR representation would
also require a policy for key ordering and integer widths. A custom format
would require an additional encoder and parser. Keep the existing
`memobits.entry`, `memobits.library.exports`, `memobits.package.interface`,
`memobits.package.dependency`, `memobits.component.outcome` and
`memobits.traps` sections separate so each retains its own consumers
and version rules.

## Wire contract

The outer module or component has one `memobits.artifact` custom section.
A nested module's header belongs only to that module. The first byte is 2.
The rest is a postcard tuple in the following order.

1. Package identity (name, optional version).
2. Kind (application, library or tests, in that order).
3. Host name and optional entry definition. Only applications carry an entry.
4. Allocator (growable, or fixed with optional page count) and stack bytes.
5. Required permissions, then optional permissions. Each list is sorted
   and unique and they have no common elements.
6. Linked dependencies sorted by package key (`name` or `name@version`).
   Each has its package identity, 32 SHA-256 bytes and an external flag.
7. Direct dependency aliases in sorted order mapped to resolved memory models
   (internal then isolated). JSON uses lowercase names. Rebuild v1 artifacts
   into a fresh output directory and regenerate old locks with `mb lock`.

Reject duplicate sections, payloads larger than 1 MiB, unsupported versions,
noncanonical encodings, trailing bytes, invalid identities and inconsistent
policy. Paths and URLs stay out of the header. Any incompatible schema or
field-order change requires a new version.

The adjacent `<name>.json` has `format_version`, `module`, `dependencies` and `dependency_memory`.
Each location has `package`, `path` and lowercase hexadecimal `sha256`. Hash
the final Wasm bytes including the header. Paths are relative to the
locator. For non-UTF-8 names and the reserved prefix `~hex-`, encode the
native filename bytes as lowercase hex after `~hex-`. Limit the resulting
filename to 255 UTF-8 bytes and the locator to
16 MiB. Bundled packages have a null path. Readers accept omitted optional
paths and versions as null. External dependencies follow
the existing `<file>.wasm.dependencies/dependency-0000.wasm` convention,
numbered in external package order. No permissions appear in JSON.

The codec checks the locator against the expected filename, header and
module digest. The loader must validate Wasm, check actual dependency
bytes, reject path substitutions and apply permission checks before
instantiation. Hashes alone establish no publisher identity. A requested
capability needs a separate runner grant. Grants are fixed at startup.

## Native provider v1

The [native provider](../../crates/memobits-host/src/lib.rs) negotiates
version 1 with the runner before linking. An unsupported provider version
fails at startup. The provider version is independent of the postcard,
locator and package ABI versions. No extra bytes are added to old modules.

| Console request | Runner allows console | Runner denies console |
| --- | --- | --- |
| Absent | No imports | No imports |
| Required | Console available | Startup fails |
| Optional | Console available | Query returns false and direct I/O traps |

The runner keeps the negotiated snapshot for one execution. A read-only
`Grants::granted` query lets an embedder inspect the decision. The existing
`Permission::console()` exposes the same decision to guest code. Keep this
typed query so a program cannot enumerate unrelated provider configuration.
Generated optional wrappers return a permission error before attempting I/O.

The `args` and `env` requests carry no values or names. The runner builds
the snapshot at launch. Both modules expose `granted`, `get_len` and
`get_copy`. Only `memobits:args` exposes `count`. Length uses an index
or a UTF-8 key pointer and byte length. A missing value returns -1.
Copy repeats the lookup with the same inputs followed by destination
pointer and exact length. Nested calls have no shared pending result.

The `http` request enables `memobits:http`. The `granted` query returns
i32. `start`, `poll`, `close` and `body_len` each map one i32 to one i32.
`body_copy` accepts the handle, destination pointer and exact length as
i32 values. Handles and destinations are runtime state outside the header.

The `custom` request covers `memobits:custom` imports. The Wasm function
types are authoritative for linking. The `granted` query takes no arguments
and returns i32. The [SDK](../../crates/memobits-runner/README.md) rejects
conflicting signatures across linked modules before running start functions.

The native modules `memobits:wall`, `memobits:monotonic` and
`memobits:random` each expose a no-argument i32 `granted` query.
`unix_ms` and `elapsed_ns` return i64. `next_u32` returns all 32 bits
through an i32 result. These imports require no guest memory.

File headers carry only `fs_read` and `fs_write` requests. The former
uses the same key-based length and copy ABI as `env`. The latter exposes
`granted` and `create` with four i32 parameters for the name and text
pointer-length pairs and one i32 success flag. See the
[raw import tests](../../crates/memobits-runner/tests/standalone.rs).

Check each linked record against the dependency bytes. A library header,
when present, must agree with its package identity and kind. A dual-purpose
project can carry application requests even when the library has no host
imports. Those requests grant nothing. Before any linked module starts,
both engines check every dependency importing a native service against its own CLI
library header and the root's effective policy. Missing declarations and
missing required grants fail. An optional import can use the root's denied
stubs only when the root requested that service. Older libraries without headers
remain usable for host-independent code. See the
[runner tests](../../crates/memobits-runner/tests/standalone.rs).

## Generated WIT

Building a Component writes a sibling `.wit` containing the decoded world
and the interface packages it references. The runner reads the executable.
The WIT file is for consumers and tooling. A Core build publishes Wasm
and JSON only. Switching a destination to Core removes its generated WIT
after verifying the previous world. A modified WIT blocks replacement.
Publication rolls back the artifact set on a write error. This does not
guarantee crash recovery across separate filesystem operations.
