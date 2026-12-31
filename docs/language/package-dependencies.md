# Local package dependencies

Choose the input for each dependency in the importing project's `project.toml`.
Paths are relative to that manifest. Memobits resolves local files only.

| Input | Manifest declaration | What to supply |
| --- | --- | --- |
| Source | `type = "source"` | A directory containing `project.toml` or the manifest itself |
| Binary | `type = "binary"` | A Core library produced by `mb build --lib --core` |

Use `mb build --lib` for a WIT consumer. Its Component output cannot serve
as a binary dependency. The [binary package example](../../examples/apps/binary-package/README.md)
builds a codec, locks the application and runs it from source and Core Wasm.

## Source export validation

An empty `import` list selects all manifest targets. An explicit list
selects the named targets. The loader checks targets in sorted order and
requires public top-level functions, types or interfaces. It parses the
whole declaring module on first use, including syntax in test bodies.
Other exports and aliases of that file share its visibility index for
this graph load. Each new graph starts fresh, including editor builds
with different open buffers. Normal target resolution and type checking
keep their existing reachability rules.

When a lock applies, the CLI checks it against the declared graph before
building isolated dependencies. A graph with only internal source or
binary dependencies can be reused directly. Isolated source packages
need a second graph with their compiled interfaces. See the
[measurements and regressions](../development/syntax-reuse.md#source-loading).

## Dependency memory

Each dependency can choose its own memory model. This application compiles
a helper into the application and gives the codec a private linear memory.

```toml
[dependencies.helper]
type = "source"
path = "../helper"
import = []
memory = "internal"

[dependencies.codec]
type = "source"
path = "../codec"
import = ["api::echo"]
memory = "isolated"
```

| Dependency | Omitted or `memory = "auto"` | Allowed explicit choices |
| --- | --- | --- |
| Bundled source | `internal` | `internal`, `isolated` |
| External source | `isolated` | `isolated` |
| Binary | `isolated` | `isolated` |

- **Memory** determines whether calls cross a module boundary. Internal
  source shares its importer's memory. Isolated source compiles to a Core
  library before the importer is resolved. It must satisfy the binary ABI.
  Incompatible choices fail before execution.
- **Placement** determines which files to ship. Core bundles by default.
  `external = true` keeps a separate artifact. A bundled codec can still
  be isolated. Components embed the resolved libraries in either case.
- **Allocation** determines whether a module's memory can grow. Source
  packages inherit the root policy. Conflicting allocator settings or
  conflicting explicit page counts produce PE006. With an automatically
  sized fixed root, an isolated source package can set its own page count.
  A fixed root rejects growable binary dependencies, including nested ones.

Check `dependency_memory` in the [output JSON](artifact-header.md) for
the resolved model of each direct alias. Inspect `memobits.lock` for
transitive source edges. Memory selection grants no host permissions.

## Identity and references

A package identity pairs its exact name and optional version. An omitted
version is distinct from every named version. Source aliases for one
identity must resolve to the same canonical manifest and agree on selected
exports, placement and resolved memory. Cycles report the alias path.

The `import` list is required. An empty list selects all public exports.
Otherwise list definition paths from the dependency's `[exports]` table.
If the codec exports `encode = "api::echo"`, select `"api::echo"` and
call `codec::encode(value)` or import `use codec::encode;`. Internal module
paths cannot bypass this selection.

Internal source packages can export functions, types and interfaces such
as `KeyIdentity`. Public extensions become visible on direct module import.
Importing an individual symbol does not activate extensions. Run `mb test`
in each source package separately. Consumer tests exclude dependency tests.

A qualified record literal uses the same selected export name as its type
annotation. In a dependency, sibling module constants and calls through
another dependency resolve relative to the declaring package. An identically
named module in the root package does not redirect them. See the
[namespace checks](../../crates/memobits-cli/tests/source_namespace.rs).

## Calls across isolated memories

The binary package interface uses `memobits.package.interface` v12. The
loader checks identity, selected exports, Wasm signatures and required
memory and allocator exports. A numeric address has meaning only in its
own instance. The bridge copies data into the receiving module's storage.

| Signature | Source run or Core artifact | [Component package link](component-model-contract.md#linking-local-packages) |
| --- | --- | --- |
| Owned scalars | Direct call | Direct call |
| Owned strings, lists, fixed arrays, records and enums within the ABI | Runtime bridge | Generated adapter |
| Supported `borrow` and `share` parameters | Temporary copy | Rejected |
| Supported borrowed string results | View into the caller's source | Rejected |

Empty-tuple parameters use the zero-sized sentinel. Owned transfers
validate UTF-8 and ranges, copy live list elements, preserve array strides
and visit only the active enum payload. Lists can nest through sixteen
levels. Arguments move into the callee and results move into the caller.
Successful calls release temporary storage. See the
[fixed-memory tests](../../crates/memobits-cli/tests/fixed_memory_packages.rs).

Core package functions can take or return lists of nonempty nominal rows
directly or within a record. Row fields must be public. They can hold
non-Unit primitives, owned strings, nested records and further lists.
Each list chain is limited to sixteen levels. Row trees must be acyclic
and have at most 32 active record levels. The package metadata supplies
row strides and field offsets for recursive copying and cleanup.
See the [nested shipment fixture](../../benchmarks/row-transfer/src/main.mb)
and the [Component rules](component-model-contract.md#aggregate-adapters).

Private collections such as Queue and IntMap can stay in an
[instance-local owner](../../crates/memobits-runner/web/state-session.md#private-collection-owners).
The session format cannot be imported as a binary dependency.

When preparing a Core package call, the runtime checks each reserved
block against memory after the allocator returns. If preparation fails,
the runtime attempts to release valid pending copies. The callee entry
does not run. A rejected allocation address is never passed to release
as a new block. The allocator must still provide fresh, disjoint storage.
See [allocator checks and rollback](../compiler/refactor/README.md#package-transfers)
for failure ordering and limits.

On Core, Wasmi and Wasmtime retain caller ownership for reference
parameters. The bridge releases the temporary callee copy after the call.
For mutations that must be visible across a package boundary, use internal
source or return the updated value explicitly.

A borrowed string result identifies its source parameter and Option depth.
The bridge checks the returned byte offset while the temporary source is
alive and redirects the view into the caller's original string. The
caller's loan rules still apply. Supported wrappers include nested Options,
a record with one borrowed Option field, a fixed array of such chains and
one payload path in a custom enum. See the
[package integration tests](../../crates/memobits-cli/tests/cli_cases/project.rs).

## Local lock file and reproducible dependency graph

Run these commands in the importing project after building its binary inputs.

```sh
mb deps
mb lock --diff
mb lock
mb lock --check
mb run --locked
```

`mb deps` shows the graph. `mb lock` atomically refreshes `memobits.lock`.
Review changes before committing it. `mb lock --check` verifies without
writing. Project builds, checks, runs and tests validate an existing lock.
`--locked` also fails if the lock is missing.

Lock format v2 records the root identity and edges sorted by parent and
alias. Each edge includes the dependency kind, path, target identity,
imports, resolved memory and placement. The lock hashes source manifests
and modules, [embedded files](static-resources.md) referenced by those modules
(including tests), plus the exact bytes of binary inputs, including a library
under `target/` if selected explicitly. Moving the workspace preserves
relative paths. Refresh the lock when these inputs change.

### Explain a dependency

Run `mb deps --why codec` from the binary package application after building
its codec. Replace `codec` with an exact package name or dependency alias.
The command reads the current declared graph without reading or writing
`memobits.lock`. An unknown name is an error.

The command prints one JSON object. It includes the lock `format_version`,
the `root` identity, the original `query`, the sorted matching target
identities in `matches` and the full edge records in `dependencies`.
A package name selects all versions. An alias selects edges with that
alias, even in transitive dependencies. If both match, the report includes
both sets of paths. Each edge on a path from the root to a matching edge
appears once in lock order. Unrelated branches and dependencies below a
match are omitted unless they lead to another match.

### Review before refreshing

`mb lock --diff` prints one compact JSON object and leaves the project
unchanged. It resolves the declared local graph and hashes the same inputs
as `mb lock --check`. It does not compile isolated packages or fetch remote
inputs. Build any required binary dependencies first.

| Field | Meaning |
| --- | --- |
| `status` | `missing` shows the complete proposed lock as additions. `changed` means the decoded lock differs. `unchanged` means it matches. |
| `format_version` | The lock format being compared. |
| `root` | Root identity change, or null if unchanged. |
| `packages` | Changed source records in name and version order, including the root and each input digest. |
| `dependencies` | Changed edges in parent identity and alias order, including transitive dependencies. |
| `noncanonical_order` | Sections out of order in the existing lock. Reordering alone can fail the lock check even when both change arrays are empty. |

Each change contains `before` and `after`. A null side means an addition or
removal. A source version change removes one identity and adds another,
since two versions can coexist. A retained parent alias shows both target
versions on the same edge. Edge records also include the source path, kind,
selected imports, external placement, resolved memory and binary digest.
For example, making a bundled source dependency external changes the
default memory from `internal` to `isolated`. Editing the manifest also
changes its package digest.

All three statuses exit successfully. Use `mb lock --check` separately
to require a current lock. An unreadable, undecodable or unsupported lock,
a duplicate package identity or parent alias, or an invalid graph causes
an error without JSON output. See the [review tests](../../crates/memobits-cli/tests/lock_diff.rs).

## Artifacts and composition

Core builds with external dependencies distribute three items together.

- `name.wasm` contains the application and bundled dependencies.
- `name.json` identifies the application and locates separate libraries.
- `name.wasm.dependencies/` contains the libraries and `manifest.json`
  with aliases, selected exports, paths, identities and SHA-256 hashes.

Each edge controls placement within its parent. The build collects
transitive sidecars in the root directory. A bundled library can satisfy
an external reference if both identity and digest match. The runner checks
the artifact set before starting the guest. Failed builds preserve the
previous output set. See [publication and grants](artifact-header.md) for
Component companions and startup checks.
