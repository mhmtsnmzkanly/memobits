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

Each graph load validates selected targets in sorted order. It parses a
selected source module on first use and shares its declaration visibility
index across exports and aliases. The index retains the first matching
declaration. It expires at the end of graph loading, so a later load sees
disk edits and fresh editor overrides. Resolution performs its own parsing
and semantic checks. The [graph tests](src/tests.rs) count validation
parses and check error order.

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
