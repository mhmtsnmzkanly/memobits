# memobits-project

Parses project manifests and inventories module candidates without reading,
executing, or compiling source files. The default manifest is `project.toml`;
`Project::load` accepts another manifest path (relative to its directory argument,
or absolute). Relative source paths resolve against the selected manifest.

Use `Project::load_host` to override the default target. See the
[language rules](../../docs/language/rules.md#1-programs-projects-and-builds)
for shared and per-host settings. Host profiles select the permitted
[Core signatures](../memobits-core/src/host.rs). Selecting a signature
allows type checking. Execution still requires a runner grant.

```toml
[package]
name = "example"
version = "0.1.0"
src = "./src"
default_host = "cli"

[host.cli]
entry = "main::run"
stack_size = 1048576
allocator = "growable"
permissions.required = ["console"]

[host.core]
entry = "main::compute"
allocator = "fixed"

[exports]
PublicName = "geometry::internal_name"

[prelude]
Point = "geometry::Point"

[dependencies.math]
type = "binary"
path = "./math.wasm"
import = []
external = false
```

The stack size in bytes must be a multiple of 16 between 4096 and
268435456 (PE007). A fixed allocator can reuse a bounded memory pool.
Each host needs an entry or at least one export. Unknown fields are
rejected. Dependency `type`, `path` and `import` are mandatory.
`PackageGraph::declared` retains the source graph, including packages
marked external, for dependency inspection and lock verification.
`Project::load` inventories the selected package without following dependencies.
`PackageGraph::load` resolves local source and binary paths, shares repeated
source package nodes, and rejects source cycles, duplicate package identities,
conflicting alias selections, missing exports, and exports that are not public
top-level functions, types or source interfaces.

Each graph load validates selected targets in sorted order. It reads the
module's current disk or editor text during validation, then shares the first
matching declaration's visibility across exports and aliases. Ordinary
loads parse once per selected module and drop the index.

For an uncached implicit selection, the loader may parse the first batch
of distinct disk modules concurrently. It stops planning at an overlay,
an invalid target, a non-regular file, 32 modules or 512 KiB of reported
file sizes. The size estimate guides scheduling and does not bound parser
memory. At least four modules and 64 KiB are required. Up to three threads
including the caller share the batch, limited by available CPUs, one
thread per two modules and one per 32 KiB. Only one such batch can run
per process. The caller handles unclaimed work if spawning fails.
Speculative reads may reach later selected files before an earlier error,
but errors are reported in selection order. Explicit selections and
cache-backed loads keep their sequential path.

With
`PackageGraph::declared_cached`, a caller-owned [ExportCache](src/export_cache.rs)
can reuse the visibility index by SHA-256 of the entire source text.
Every load still checks manifest selections and reports errors in order.
A successful load replaces the previous generation. Whole modules that
exceed the remaining 2 MiB snapshot budget are checked and omitted from
the next generation. A failed load leaves the previous generation intact.
Persisted indexes require a trusted writer, a matching compiler identity
and an enclosing checksum. Resolution, resource expansion and semantic
checks remain separate. The [graph tests](src/tests.rs) count validation
parses and check error order, edits and overlay removal.

`PackageGraph::compilation` produces an
alias-qualified source module view, selected export mapping, package identities,
package-local preludes and canonical resource roots for the resolver.
[Resource expansion](../../docs/language/static-resources.md) and lock
verification share one scoped traversal and the same file access checks. Core Wasm builds can resolve and
bundle direct source package functions and types through that view. It also
exposes selected, validated binary export signatures to the linking stage.
Core Wasm library builds attach versioned `memobits.package.interface` metadata
for supported scalar, empty-tuple, owned String, recursive List, record, array,
enum, outcome, and borrowed String Option result signatures. The current package
interface format is v12, independently versioned from entry outcome metadata.
Wasmi and
Wasmtime copy supported owned values and nested String/List allocations across
independent module memories, then clean transferred inputs and results. The
exact public shapes and metadata compatibility rules are in the [package
dependency contract](../../docs/language/package-dependencies.md).
Binary graph loading validates metadata, package selections, and exact Wasm
function signatures, and rejects unlisted function exports. Selected binary
functions have resolver-visible external declarations; their calls lower to
package-qualified Wasm imports. Non-external binary dependencies are embedded
with their selected export sets and instantiated in dependency order by both
runtimes, including transitive bundled packages. Core builds store external
binary dependencies in a deterministic adjacent sidecar with SHA-256 hashes;
nested external dependencies are flattened into the same sidecar. Artifact
`run` validates and loads this graph before starting the guest.
Source and binary dependencies may be marked `external = true`; external
dependencies are carried in the adjacent hash-checked sidecar. Source package
builds are compiled into their own artifacts before being linked.

`src/math/vector.mb` maps to `math::vector`; `mod.mb` has no special meaning.
Candidates sort by module name. Paths are canonical absolute paths; symlink
entries inside the source tree are rejected to prevent loops and aliases.
Non-`.mb` files are ignored. Directories may contain non-module assets; only
paths leading to a `.mb` file must have identifier components.

The project layer inventories all source candidates; the resolver selects
reachable modules and checks references and visibility. Discovery includes
unreachable candidates, without implying that every candidate will be compiled.
Remote fetching and broader linking modes remain open. See the [package dependency
design](../../docs/language/package-dependencies.md) for the staged local linking
contract.
