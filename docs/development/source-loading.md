# Source dependency loading after V3

This report measures graph loading through `5bb1d216`. The subsequent
[syntax cache](syntax-reuse.md) extends reuse to independent builds with
`--cache-dir` and to successive in-memory editor graphs.

The [V3 review](core.md#compile-cost) measured an extra 59–62 ms per
uncached build of three existing applications with the compiler held
constant. Even a full body-cache hit paid most of the extra cost.
The [project loader](../../crates/memobits-project/src/graph.rs) and
[CLI preparation](../../crates/memobits-cli/src/external_sources.rs)
now avoid repeated work before resolution. Neither change depends on
the package name or on an opt-in cache.

## Where the time went

A dependency with `import = []` selects every exported target. The old
loader read and parsed the entire declaring module for each selected
target. The CLI also declared the graph before preparing isolated source
packages and loaded it again even if no edge changed. A lock could require
another traversal. All of this preceded the artifact-cache lookup.

| Portable package | Distinct selected targets | Declaring files | Bytes parsed per graph before | Bytes parsed per graph after |
| --- | ---: | ---: | ---: | ---: |
| V2 | 61 | 10 | 425,401 | 54,803 |
| V3 | 97 | 14 | 1,129,671 | 152,515 |

The byte counts sum the full source file lengths over selected targets
and then over distinct declaring files. They describe export validation
on the default selection. They exclude subsequent resolution and lock
hashing. The application keeps access to all selected exports.

1. The loader visits the same sorted targets, checking membership for
   explicit selections. On the first use of a canonical module path it
   parses the entire current source and records the visibility of the
   first matching top-level function, type or interface per name.
   Repeated aliases share the index. Syntax errors still fail immediately.
   Lazy indexing preserves the first failure across different modules.
2. The original graph loader dropped its index after each load. This
   remains the default without a caller-owned export cache. No timestamp
   shortcut is used. The resolver still assigns
   source IDs, expands resources and checks the relevant modules. Parser
   diagnostics in unused selected modules still matter. Semantic checks
   follow the existing target reachability rules.
3. Build, check, run and test validate any applicable lock against the
   declared graph. The CLI checks the memory policy on every incoming
   source edge and traverses a package's children once. It keeps the graph
   for internal source and binary dependencies. Only an isolated source
   build needs temporary files and a new graph with the compiled ABI.
   The temporary workspace survives while its files are in use and is
   released on success or error.
4. The language server supplies its current overlays to isolated library
   compilation as well as export validation. A library error uses that
   library's source IDs and exact text. The [editor](../language/lsp.md)
   can separately load graphs for inventory, fallback and navigation.
   The filesystem has no cross-command snapshot guarantee.

### File opens

A separate Linux trace counted `openat` calls for paths under
`crates/memobits-core/portable/src/`, following the CLI worker thread.
For each project the counts were identical on an uncached build and on a
confirmed exact hit. Each row uses V3 sources with no lock. Cargo Index
also imports Unicode, which is excluded from these counts.

| Project | Before | After |
| --- | ---: | ---: |
| Embedded Config | 196 | 16 |
| Reading Parser | 195 | 15 |
| Collection Report | 197 | 17 |
| Cargo Index | 198 | 18 |
| Stream Report | 199 | 19 |
| Batch Summary, no source dependency | 0 | 0 |

Reading Parser therefore went from `2 × 97 + 1` opens to `14 + 1`.
The extra read is the resolver loading the text module. For a trace
outside the timed runs, choose a new output directory and run from the
repository root.

```sh
out=$(mktemp -d)
strace -qq -f -s 600 -e trace=openat -o "$out/opens" "$mb" build --core \
    --project examples/apps/reading-parser/project.toml --output "$out/app.wasm"
grep -c '/portable/src/' "$out/opens"
```

## Correctness gates

- [Graph regressions](../../crates/memobits-project/src/tests.rs) directly
  count two validation parses for eight selections across two aliases.
  They cover nested modules, `self::`, a private declaration ahead of a
  public duplicate, syntax and missing-target order, and reloading after
  editor or disk changes.
- [Warm and cold builds](../../crates/memobits-cli/tests/cache_tests.rs)
  compare diagnostics for a private unused export, an unused body with
  a type error in a loaded module, broken test syntax and malformed
  syntax in a selected module with no callers. The previous cache, Wasm
  and locator survive the failure. Restoring the text hits the cache.
  A same-length edit changes the executable result.
- [Project tests](../../crates/memobits-cli/tests/cli_cases/project.rs)
  require a stale lock to win over an isolated compilation error and
  exercise workspace cleanup after an invalid root. [Editor tests](../../crates/memobits-cli/tests/lsp.rs)
  use two aliases and both memory modes. Before the fix the isolated
  path missed a changed return type and an invalid body in an unsaved
  dependency. It now reports `TE002` at the caller or in the library
  as appropriate, then clears it on repair.
- The [equivalence script](../compiler/tools/equivalence.sh) captured all
  68 V3 projects using both release CLIs at the same source path. All 136
  Wasm digests, diagnostics, outputs and exit codes matched. Both test
  builds for each project compared equal. All project commands succeeded.
  Standalone file-only `analyze` and `ownership` probes retained the same
  63 nonzero exits each on entry files lacking project context.

## Reproduce the paired measurements

Use Linux, Python 3 and GNU time. Keep the two release tools outside the
build directory while measuring. The earlier binary was built from
`3d6febaf`. Its source is identical to `c31d16c1` apart from documentation.
The loader change is `b5b2e191` and the integrated CLI is `a2bb0624`.
Use default features, `--locked`, `CARGO_INCREMENTAL=0` and
`CARGO_BUILD_JOBS=3`. Build each revision sequentially. For example, in
each checkout, set `dest` to a different absolute path.

```sh
MEMOBITS_REVISION=$(git rev-parse HEAD) cargo build --release --locked \
    -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
cp target/release/mb "$dest"
```

From the current checkout, set `before` and `after` to those binary paths.
The second invocation checks the same two compilers against a frozen V2
source tree. Neither invocation changes a tracked application.

```sh
results=$(mktemp -d)
python3 -B docs/compiler/tools/source_load.py "$before" "$after" > "$results/v3.json"
mkdir "$results/v2"
git archive 8fd7beb3 examples crates/memobits-core/portable crates/memobits-core/unicode | tar -xC "$results/v2"
python3 -B docs/compiler/tools/source_load.py "$before" "$after" \
    --source-root "$results/v2" --projects embedded-config reading-parser collection-report > "$results/v2.json"
```

The [comparison script](../compiler/tools/source_load.py) launches a new
process per trial. It uses two warmups per binary to match the V3 protocol,
then five ABBA rounds for ten measured builds per side. Each side has
private output and cache directories. The first cached invocation populates
the cache. Every later cached call must report a complete artifact hit.
Output files are removed in pairs before each call. Core bytes must agree
across both tools and both modes. The script checks the locator digest
each time and records raw wall times and peak RSS in JSON. Wall time
includes process startup and GNU time. RSS is the compiler process peak.
The guest does not execute during measurement.

## Results on Linux

Ubuntu 24.04.5 x86-64, AMD Ryzen 9 9950X, Rust 1.99.0. Both CLIs use
default features, Wasmi 2.0.0 and Wasmtime 38.0.4. They ran with the
same inputs and project settings. Each pair in the
[raw samples](source-loading-samples.csv) lists wall milliseconds followed
by peak process RSS in KiB, in trial order. The baseline CLI SHA-256 was
`f8d300678a3d40f1647f9e8365aeeaebcb630b460b7865d40c5bf78770bfd369`
and the integrated CLI SHA-256 was
`2ba15b54c7b4e3f898d63f188adf9ebc5e90d01206ed9a893028debcd2d10c69`.

### Uncached Core builds with V3 packages

The first three applications now build faster than they did with the
earlier compiler and the smaller V2 package. Both new V3 applications
also benefit. Batch Summary is a control without a source dependency.
The two control distributions overlap. Values below give median wall
milliseconds with the observed range and the maximum of ten RSS readings.

| Application | Before ms | After ms | Time reduction | Peak KiB before → after | Core bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| embedded-config | 150.99 (146.12–158.00) | 65.66 (60.67–79.24) | 56.5% | 20,416 → 20,520 | 8,692 |
| reading-parser | 110.35 (106.12–117.10) | 24.35 (22.84–28.34) | 77.9% | 17,468 → 16,688 | 7,140 |
| collection-report | 149.21 (143.31–162.57) | 61.22 (59.96–66.63) | 59.0% | 21,188 → 21,164 | 9,871 |
| cargo-index | 167.75 (166.00–177.05) | 73.64 (70.64–78.41) | 56.1% | 21,696 → 21,804 | 121,133 |
| stream-report | 212.82 (206.89–217.01) | 125.71 (120.00–132.65) | 40.9% | 24,640 → 25,280 | 82,614 |
| batch-summary | 10.20 (9.41–11.44) | 9.53 (8.88–13.40) | 6.6% | 14,976 → 15,104 | 4,207 |

### Confirmed exact hits with V3 packages

All measured cached calls reported complete reuse. For example, Reading
Parser reused five of five Wasm bodies and Stream Report reused 58 of 58.
The cache still checks the current source graph and resolves the target.

| Application | Before ms | After ms | Time reduction | Peak KiB before → after | Core bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| embedded-config | 100.39 (98.09–121.17) | 15.35 (14.66–16.55) | 84.7% | 14,268 → 13,104 | 8,692 |
| reading-parser | 99.68 (98.69–104.26) | 15.32 (14.23–16.87) | 84.6% | 14,396 → 13,360 | 7,140 |
| collection-report | 101.87 (99.57–107.59) | 16.80 (16.01–17.32) | 83.5% | 13,752 → 13,352 | 9,871 |
| cargo-index | 114.13 (109.37–117.98) | 19.75 (18.26–24.28) | 82.7% | 13,904 → 13,744 | 121,133 |
| stream-report | 104.94 (103.87–127.29) | 20.90 (19.70–21.88) | 80.1% | 14,520 → 14,636 | 82,614 |
| batch-summary | 4.55 (4.39–5.93) | 4.42 (4.19–5.30) | 2.9% | 10,752 → 10,880 | 4,207 |

Memory varied slightly in both directions. The largest uncached peak
increase in these samples was 640 KiB for Stream Report. The smaller
index lives only during graph construction. Later compiler phases can
still determine peak memory. The results establish a build-time benefit
without a universal memory reduction or guest speed claim.

### Separate package size from compiler changes

The same application sources and tool pair also ran against the smaller
V2 source tree. The table shows uncached median milliseconds. Within
each compiler the difference is the measured cost of moving from V2
to V3 sources. These are separate runs of the paired script.

| Application | Earlier compiler V2 → V3 | New compiler V2 → V3 | Extra time for V3 before → after |
| --- | ---: | ---: | ---: |
| embedded-config | 86.20 → 150.99 | 51.70 → 65.66 | 64.79 → 13.96 |
| reading-parser | 48.51 → 110.35 | 15.71 → 24.35 | 61.83 → 8.64 |
| collection-report | 85.39 → 149.21 | 51.79 → 61.22 | 63.82 → 9.43 |

The larger package still costs about 9–14 ms on these three applications
with the new compiler. Each newly selected module must be read and checked
and the target may resolve more declarations. The [follow-up](syntax-reuse.md)
measures cross-build reuse. The [revision comparison](revision-reuse.md)
covers changes to source IDs with byte-identical content.

### Reading Parser probes

These supplementary runs used the same process timer, four warmups per
side and ten measured trials per side in ABBA order. Run `mb deps` and
`mb check` with `--project examples/apps/reading-parser/project.toml`.
For the locked build first run `mb lock` in a disposable copy, then use
`mb build --locked --core` with that manifest and an explicit output.
The command output or emitted Wasm agreed between the two tools.

| Operation | Before ms | After ms |
| --- | ---: | ---: |
| Dependency listing | 52.69 (50.84–54.07) | 13.57 (12.32–15.43) |
| Dependency listing with test bodies blanked | 31.92 (31.42–33.34) | 9.95 (9.02–12.07) |
| Project check | 269.28 (262.57–282.31) | 185.20 (177.39–202.51) |
| Locked Core build | 159.62 (153.79–161.96) | 25.04 (22.87–29.28) |

For the second row only, a temporary copy of the formatted portable
package replaced every non-newline byte inside the 63 top-level `test fn`
bodies with a space. Signatures, braces, file lengths and offsets were
preserved. This isolates a portion of parsing work without changing
the shipped package. The compiler still validates test syntax during
normal imports. The measured gap between the two listing medians fell
from 20.77 to 3.62 ms. Listing also computes input digests.

A separate trace of the locked build counted 306 portable source opens
before and 29 after. The new count includes 14 validation reads, 14 reads
for the lock digest and one resolver read.

## Local verification

The [workspace commands](../compiler/verification.md#local-and-ci-checks)
ran serially with `CARGO_PROFILE_TEST_DEBUG=0` and `CARGO_PROFILE_DEV_DEBUG=0`.
Both profiles cover overlapping tests.

| Check | Result |
| --- | --- |
| Format, workspace check, Clippy with warnings denied | Passed, including the editor timing feature in a separate Clippy run |
| Default workspace | 2,987 passed, plus the separately invoked extended fixed-memory workload |
| CLI and runner without default features | 1,658 passed, plus the same extended workload |
| Guide | 432 passed in both profiles. Both standalone test builds matched the V3 guide digest. |
| Editor replay | Identical diagnostics in seven ordinary snapshots including three repairs. Isolated dependency corrections have their own tests. |
| [V3 matrix](core.md#standalone-workloads) | Five unchanged digests on debug and release. Source, Wasmi, Wasmtime, Component, Chromium page and Worker all returned 42. |
| [Host checks](../compiler/tools/host-matrix.sh) | 57 commands passed on Chromium 161.0.8219.4 and native tools |
| [Default installation checks](../../benchmarks/development/verify/README.md) | 28 groups, ten upgrade and ten rollback groups with the previous default tool pair |
| [Extracted Linux ZIPs](../../.github/scripts/package-tools.py) | Default passed 28 groups and light passed 21. Both gave 432 guide passes and identical Inventory Wasm. |

The host matrix used a virtual display, software graphics and simulated
media devices. No physical hardware, other operating systems or remote
CI runs are included.
