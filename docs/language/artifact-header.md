# Artifact header and locator

B16 specifies two projections of the same artifact metadata. The
[codec](../../crates/memobits-package-abi/src/artifact.rs) implements v1.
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
characters each. It excluded section framing. The v1 schema uses enum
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
A nested module's header belongs only to that module. The first byte is 1.
The rest is a postcard tuple in the following order.

1. Package identity (name, optional version).
2. Kind (application, library or tests, in that order).
3. Host name and optional entry definition. Only applications carry an entry.
4. Allocator (growable, or fixed with optional page count) and stack bytes.
5. Required permissions, then optional permissions. Each list is sorted
   and unique and they have no common elements.
6. Linked dependencies sorted by package key (`name` or `name@version`).
   Each has its package identity, 32 SHA-256 bytes and an external flag.

Reject duplicate sections, payloads larger than 1 MiB, unsupported versions,
noncanonical encodings, trailing bytes, invalid identities and inconsistent
policy. Paths and URLs stay out of the header. Any incompatible schema or
field-order change requires a new version.

The adjacent `<name>.json` has `format_version`, `module` and `dependencies`.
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
