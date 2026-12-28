# Reusing parses across builds

A fresh `mb build --cache-dir DIR` process can reuse syntax even when a
changed function requires a new artifact. The cache is opt-in. No daemon
is needed. The [preceding optimization](source-loading.md) still shares
work across exports and aliases within one graph, even without a cache.

## Try it

With the default CLI built, run these commands from the repository root.
Choose a new private directory for the cache and keep it separate from
the output set.

```sh
mb="$PWD/target/release/mb"
work=$(mktemp -d)
for name in first second; do
    "$mb" build --core --project examples/apps/reading-parser/project.toml \
        --cache-dir "$work/cache" --output "$work/$name.wasm"
done
cmp "$work/first.wasm" "$work/second.wasm"
```

The first build reports `Syntax reused: 0 export indexes, 0 module trees`.
With these sources the second reports a build cache hit and
`Syntax reused: 14 export indexes, 2 module trees`. The 14 indexes cover every
selected module of the portable dependency. The two trees are the
application entry and the portable text module. Editing that entry alone
can preserve all 14 indexes and one tree. These counters describe distinct
retained export inputs and restored parser results. They are independent
of the numbers of functions lowered or emitted.

## What a hit proves

| Stage | Evidence required | Work repeated on every invocation |
| --- | --- | --- |
| [Export validation](../../crates/memobits-project/src/export_cache.rs) | Same compiler and SHA-256 of current full source text | Read selected modules in target order. Check each current manifest selection against the first matching declaration's visibility. |
| [Resolver](../../crates/memobits-resolve/src/module_cache.rs) | Same compiler and exact text digest. Rebind spans if the source ID changed. Only successful, warning-free, file-backed parses qualify. | Discover reachable modules, load current bytes, filter tests for the requested target, apply resource substitutions, resolve names and collect diagnostics. |
| [Artifact and function reuse](../../crates/memobits-compiler/README.md#wasm-body-cache) | Independent revision, semantic, optimization or Wasm body evidence | Validate the current graph, applicable lock, binary inputs and resource contents before artifact lookup. Rebuild and validate changed programs according to the existing reuse rules. |

The export index contains no spans or alias-specific bindings. Identical
texts under different paths can share that index and one encoded raw
tree. Every use decodes a fresh tree. The resolver retains the encoded
origin and [rebinds source spans](../../crates/memobits-syntax/src/rebase.rs)
including loop labels when IDs change. A mixed origin during rebinding
requires a fresh parse. See the [revision comparison](revision-reuse.md)
for the latest measurements and semantic checks. Current paths, package identities and resource
roots come from the current graph. There is no previous resolution,
resource payload or authorization decision in the syntax section.
Expanded byte nodes cannot be encoded. Generated providers, synthetic
modules and unsaved overrides stay out of the disk tree cache.

The [editor](../language/lsp.md) retains one in-memory visibility cache
per root alongside its existing incremental compiler session. A request
uses its own current overlays. A busy session can cause a cold graph
load without waiting for another request. Removing the last dependency
clears the retained indexes on a successful cached load. Closing an
unsaved file returns to the disk text. Editor operations never read or
write the CLI cache.

## Storage and limits

- The [reader](../../crates/memobits-cli/src/build_cache/syntax.rs) checks
  output conflicts before opening the trusted file. It preserves the
  priority of graph, lock and resolution diagnostics over deferred cache
  errors. A single opened file supplies both early and late reads.
- The [writer](../../crates/memobits-cli/src/build_cache.rs) uses the
  existing atomic publication of `memobits-v1.bodies`. Private generation
  `MB-build-6` adds a length-delimited syntax section before the executable.
  The section checksum covers the compiler identity, the index length and
  both payloads. The compiler fingerprint includes source, crate manifests,
  Cargo.lock, toolchain, target and build configuration. Older generations
  miss once. Public artifacts and the platform ABI are unchanged.
- The total file budget remains 64 MiB. The syntax section allows 2 MiB
  for indexes and 6 MiB for up to 4,096 distinct texts, plus 68 framing bytes.
  These limits describe encoded bytes. Reading, decoding and retaining
  live records can require additional RAM. Individual trees are admitted
  whole. Files over 6 MiB bypass tree storage. The executable, Wasm bodies
  and optimization plans take priority when space runs out. Checked IR
  uses the remaining space up to its own 8 MiB limit.
- A missing, incompatible or oversized file falls back to a fresh build.
  Bad syntax evidence triggers reparsing. An independently valid artifact
  can still match after resolution. A failed source build leaves the
  previous generation available. An exact artifact hit reads without
  rewriting the cache. If only an unreachable selected file changed,
  that file can therefore be reparsed until a later artifact miss saves
  a new generation. Isolated libraries still compile separately and the
  resulting graph rechecks their interfaces.
- Use a private trusted cache per project and configuration. The file can
  contain source literals and executable code. Checksums detect accidental
  damage. They cannot authenticate a writer. No timestamp shortcut,
  filesystem-wide snapshot, concurrent writer coordination or shared
  remote cache is provided. Builds without `--cache-dir` retain ordinary
  parsing. The option still excludes `--tests` and source execution.

## Measurements

This section records the original ID-bound implementation. For current
results see [reusing syntax after edits](revision-reuse.md).

The baseline is `5bb1d216` (compiler sources at `a2bb0624`). The new
build includes `08d6094d` for the graph, `2fe47b2d` for raw trees and
`6abd4313` for integration. Both used Rust 1.99.0 on Ubuntu 24.04
x86-64, AMD Ryzen 9 9950X, with default features, Wasmi 2.0.0 and
Wasmtime 38.0.4. No guest runs inside the timed region. The measurements
cover process startup through publication, including GNU time. Peak RSS
is the compiler process high-water mark. The largest observed value of
ten samples is shown for each side.

Build sequentially at each revision and copy the executables outside
the target directory. Substitute a different empty `dest` for each build.
For the baseline release, use `a2bb0624` as the revision stamp. The
debug measurements used unstamped executables and include the same
production changes. The last editor regression test was added after the
measured debug executable was built.

```sh
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=3
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
MEMOBITS_REVISION=$(git rev-parse HEAD) cargo build --locked --release \
    -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
cp target/release/mb "$dest/mb"
cargo build --locked -p memobits-cli --bin mb
cp target/debug/mb "$dest/debug-mb"
```

Set `before` and `after` to those directories. Use Linux with Python 3,
GNU time and an available CPU number for the repeat.

```sh
trial=$(mktemp -d)
bench=docs/compiler/tools/syntax_reuse.py
python3 -B "$bench" "$before/mb" "$after/mb" > "$trial/release.csv"
python3 -B "$bench" "$before/debug-mb" "$after/debug-mb" \
    --projects reading-parser semver-resolver batch-summary batch-selected > "$trial/debug.csv"
taskset -c 2 python3 -B "$bench" "$before/mb" "$after/mb" > "$trial/repeat.csv"
taskset -c 2 python3 -B "$bench" "$before/debug-mb" "$after/debug-mb" \
    --projects reading-parser semver-resolver batch-summary batch-selected > "$trial/debug-repeat.csv"
bash docs/compiler/tools/syntax_matrix.sh "$before/mb" "$after/mb"
```

The [benchmark](../compiler/tools/syntax_reuse.py) copies the application
and dependencies to a fresh directory. Both compilers see the same paths
and byte sequences. It writes the entry before each invocation, even
when the bytes are unchanged. Each side gets a private cache, four
warmups and ten measured builds in ABBA order. Each invocation starts
with the output pair removed. The script compares Core bytes for the
same inputs, verifies the locator digest and checks expected reuse. In
the edited runs it also requires the two source versions to produce
different bytes.

- `off` omits `--cache-dir`.
- `fill` removes the previous cache file. This leaves the OS file cache
  alone.
- `hit` reuses the same text and requires an exact artifact hit. Mini
  Games runs only this case.
- `edit` alternates equal-length literal replacements in `src/main.mb`.
  They change a reading, a packet value, a JSON chunk width or a
  successful return value. Each edit must miss the full artifact.

Batch Selected adds the portable dependency to a disposable copy of
Batch Summary without calling it. The reachable source stays at one
file. This estimates the added cost of graph discovery, export checks
and dependency metadata. The package header can differ. Semver Resolver
and Mini Games have multiple local files and no source dependencies.
They exercise tree reuse independently of the export index.

| Profile | Earlier mb SHA-256 | Integrated mb SHA-256 |
| --- | --- | --- |
| Release | `2ba15b54c7b4e3f898d63f188adf9ebc5e90d01206ed9a893028debcd2d10c69` | `220ff39c0fa9c0bf17ecef349ca582b706e177fdac22a0779148c2038093a90e` |
| Debug | `c62ddf2b79fb7c9b8d998514587e2d18da005f83a3eef23d79135149b8c462a2` | `278181584a4ad0a6d3c900e3da242e62b529d26937bbd0eb6f31029e48993054` |

### Release results

The tables use the repeat pinned to logical CPU 2. Wall time in
milliseconds is the median with the observed range. Each arrow runs
from `5bb1d216` to `6abd4313`. See the [raw samples](syntax-reuse-samples.csv)
for both series. The new counts distinguish reused export indexes from
reused resolver trees.

#### Exact hits

| Project | Before ms | After ms | Reduction | Peak RSS KiB | Cache bytes | Indexes / trees |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| embedded-config | 17.18 (16.21–18.12) | 7.04 (6.56–7.58) | 59.0% | 13,352 → 10,752 | 51,094 → 89,090 | 14 / 3 |
| reading-parser | 16.49 (15.62–19.16) | 6.59 (6.08–7.99) | 60.1% | 13,356 → 10,624 | 41,488 → 70,911 | 14 / 2 |
| collection-report | 17.54 (16.39–21.22) | 7.53 (6.26–8.49) | 57.1% | 13,360 → 11,776 | 51,925 → 115,598 | 14 / 4 |
| cargo-index | 21.06 (20.36–22.25) | 10.48 (9.80–11.46) | 50.3% | 13,740 → 12,416 | 513,416 → 632,838 | 15 / 6 |
| stream-report | 22.83 (20.73–25.45) | 12.06 (11.18–13.21) | 47.2% | 14,636 → 12,788 | 219,500 → 406,035 | 14 / 6 |
| batch-summary | 5.97 (5.45–7.37) | 5.70 (5.42–8.22) | 4.5% | 11,008 → 10,752 | 9,341 → 13,749 | 0 / 1 |
| semver-resolver | 11.60 (10.61–12.66) | 9.12 (8.58–9.87) | 21.4% | 13,220 → 12,416 | 312,517 → 403,655 | 0 / 5 |
| batch-selected | 16.10 (15.34–16.94) | 6.51 (4.78–7.31) | 59.5% | 13,360 → 10,880 | 9,351 → 19,282 | 14 / 1 |
| mini-games | 23.82 (22.30–25.08) | 18.54 (17.31–19.21) | 22.2% | 17,084 → 15,280 | 719,687 → 943,575 | 0 / 34 |

On the five portable clients, warm wall medians fell by 47.2–60.1%.
Their peak RSS decreased by 1,324–2,732 KiB. Cache files grew by
29,423–186,535 bytes. The cost appears in storage even on projects that
gain little time. The release CLI itself grew from 46,555,704 to
46,838,216 bytes.

The difference in hit medians between Batch Selected and Batch Summary
fell from 10.13 to 0.81 ms. That pair adds 14 indexes and no reachable
dependency tree. With no source packages, Semver Resolver and Mini Games
saved 2.48 and 5.28 ms respectively on a hit. Their benefits come from
reusing local module trees. The single-file Batch Summary ranges overlap.

#### One edited module

| Project | Before ms | After ms | Reduction | Peak RSS KiB | Indexes / trees |
| --- | ---: | ---: | ---: | ---: | ---: |
| reading-parser | 28.21 (26.03–31.70) | 19.58 (17.48–27.77) | 30.6% | 16,816 → 16,000 | 14 / 1 |
| stream-report | 172.84 (156.77–209.68) | 157.62 (149.06–178.97) | 8.8% | 25,772 → 25,016 | 14 / 5 |
| batch-summary | 13.14 (12.01–16.07) | 12.83 (11.69–16.00) | 2.4% | 15,104 → 15,104 | 0 / 0 |
| semver-resolver | 179.57 (172.37–190.97) | 178.69 (173.12–189.79) | 0.5% | 42,108 → 41,456 | 0 / 4 |

Reading Parser saved 8.63 ms after the packet edit. In Stream Report,
the cached edit still cost more than a normal uncached build of the
original input. Reusing five trees leaves semantic checking, code
generation and cache publication costs. The two measurements use
different input sequences. Batch Summary has no unchanged tree during
an edit. Semver Resolver reused four, with little change in overall
build time. No general edit speedup is assumed.

#### Uncached builds and empty cache

| Project | Off ms | Fill ms | Fill CPU ms | Fill peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| embedded-config | 62.41 → 62.20 | 63.80 → 63.10 | 61.48 → 60.25 | 20,652 → 20,656 |
| reading-parser | 25.20 → 25.19 | 25.70 → 25.83 | 23.48 → 23.67 | 16,816 → 16,944 |
| collection-report | 61.92 → 61.47 | 64.30 → 63.94 | 62.51 → 62.17 | 21,420 → 21,428 |
| cargo-index | 76.33 → 78.36 | 77.74 → 77.78 | 75.42 → 75.36 | 22,052 → 22,468 |
| stream-report | 127.56 → 124.48 | 130.34 → 130.09 | 128.09 → 127.72 | 25,900 → 25,264 |
| batch-summary | 13.36 → 12.05 | 12.58 → 12.60 | 10.16 → 10.45 | 15,104 → 15,104 |
| semver-resolver | 265.53 → 269.32 | 183.26 → 183.14 | 180.92 → 180.75 | 42,316 → 42,168 |
| batch-selected | 20.60 → 20.95 | 21.61 → 21.88 | 19.33 → 19.72 | 16,808 → 16,820 |

The initial unpinned run showed a 32.5% longer fill on Collection Report
and a 33.2% longer fill on Cargo Index. Collection Report ranged from
64.83 to 124.09 ms before and 65.53 to 187.36 ms after. The repeat added
child CPU time to separate execution from scheduling. Both fill wall
medians moved by under 1% on these projects, with CPU medians within
0.34 ms. The first regressions did not repeat. Batch Summary's off
medians moved by 9.8% while CPU time moved from 10.32 to 10.18 ms.
A cold build remains sensitive to other activity. There is no claim of
a general improvement on the first build or in guest execution.

### Debug results and variation

These are the debug repeats on CPU 2, in milliseconds.

| Project | Off | Fill | Exact hit | One edited module | Peak RSS on hits KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| reading-parser | 96.67 → 103.09 | 99.73 → 101.34 | 44.38 → 15.97 | 103.86 → 76.87 | 31,148 → 29,056 |
| semver-resolver | 817.91 → 808.51 | 833.92 → 819.31 | 33.23 → 43.99 | 821.59 → 798.88 | 31,060 → 30,592 |
| batch-summary | 32.90 → 32.58 | 36.66 → 37.53 | 12.61 → 12.55 | 37.65 → 38.94 | 28,244 → 28,544 |
| batch-selected | 69.48 → 65.01 | 68.89 → 72.14 | 46.20 → 16.90 | — | 30,888 → 28,672 |

The Semver Resolver hit took longer in the first debug run
(40.12 → 71.44 ms) and in the CPU 2 repeat. Yet median child CPU time
on CPU 2 fell from 30.88 to 28.09 ms. Wall samples ranged from 32.21
to 89.41 ms before and from 29.03 to 81.81 ms after. To check the
discrepancy, run the same isolated hit series twice on each of two
other logical CPUs.

```sh
for cpu in 1 3; do
    for i in 1 2; do
        taskset -c "$cpu" python3 -B "$bench" "$before/debug-mb" "$after/debug-mb" \
            --projects semver-resolver reading-parser batch-summary --modes hit \
            > "$trial/d$cpu-$i.csv"
    done
done
```

All four Semver Resolver follow-ups measured 2.5–3.8% lower wall
medians. Reading Parser saved 59.0–61.5%. The single-file Batch Summary
changed by at most 2.4% in either direction. The measurements do not
establish a consistent debug speedup on small or dependency-free
projects. Reading Parser's uncached median moved in opposite directions
across the first two runs (115.88 → 107.99 and 96.67 → 103.09 ms).

[Raw samples](syntax-reuse-samples.csv) group 2,000 fresh processes by
run, project, mode and compiler. Each row gives the peak file size, reuse
counts and ten ordered wall and RSS readings. `release` and `debug` are
the first unpinned series. `repeat` and `debug-repeat` use CPU 2. The
`d1-*` and `d3-*` series are the additional debug hit checks. CPU time
(user plus system in the child processes) was added for the repeats.
Blank fields indicate unreported counters.

## Verification of the original cross-build cache

The [verification contract](../compiler/verification.md) was exercised
locally on Linux. The baseline and candidate used identical example
sources. The observed result covers the current language and artifact
formats. No language, ownership, ABI or permission change was needed.

- [Graph tests](../../crates/memobits-project/src/tests.rs) cover disk
  changes, overlays and closure, selection changes, aliases, first-match
  visibility and partial generation rejection. Snapshot unit tests cover
  the export budget, truncation and malformed records.
- [Resolver tests](../../crates/memobits-resolve/tests/roots.rs) compare
  source IDs, target switches, near-limit binary and postfix chains,
  rejected nesting, overlays and read errors with fresh resolution.
  The [round-trip checks](../../crates/memobits-resolve/src/module_cache.rs)
  compare the 29 guide and portable modules, including spans and loop
  labels. Review caught a variant-number mismatch when omitting the
  expanded byte variant. The encoder now preserves its ordinal and
  explicitly rejects the payload. Tests exercise characters, `false`,
  interpolation and paths after that variant.
- [CLI tests](../../crates/memobits-cli/tests/cache_tests.rs) cover the
  cache-disabled diagnostics, same-size edits with a preserved timestamp,
  changed and removed embedded data, valid and invalid unreachable exports,
  compiler mismatch with a valid checksum, damaged syntax, old generations,
  oversized records, cache path collisions and precedence of lock and
  resolver errors. The editor replays matched on seven snapshots including
  three repairs. Busy-session and root isolation checks passed.
- The [ordinary equivalence comparison](../compiler/tools/equivalence.sh)
  matched all 136 ordinary and test Wasm hashes and 748 command statuses
  on 68 projects. All project commands succeeded. Standalone file probes
  without project context retained 63 nonzero exits each for `analyze`
  and `ownership`.
- The [cache comparison](../compiler/tools/syntax_matrix.sh) used one new
  private cache per example and separate empty output locations. For
  each of 68 projects, a Core build and hit were followed by a Component
  rebuild and hit. Every target switch missed the artifact and reused at
  least one tree. All 272 Wasm and JSON pairs and 136 WIT files matched
  the corresponding uncached reference bytes.

| Local gate | Result |
| --- | --- |
| Formatting, locked workspace check and strict Clippy | Passed, including Clippy with editor timings and a resolver check without the syntax feature |
| Workspace | 3,001 passed, zero failures. The single ignored extended fixed-memory workload passed separately. |
| CLI and runner without default features | 1,661 passed, zero failures. The extended workload also passed separately. The two profiles overlap. |
| CLI smoke and guide | Debug and release, both feature sets. 432 guide tests passed. Two independent standalone test builds matched the baseline hash. |
| [V3 matrix](../compiler/tools/v3-matrix.sh) | Five workloads returned 42 from source, Wasmi, Wasmtime, Component, Chromium page and Worker. Each Core digest matched between page, Worker, debug and release builds. |
| [Host matrix](../compiler/tools/host-matrix.sh) | 57 commands passed, including Chromium 161.0.8219.4 with virtual display, software graphics and simulated media inputs. |
| [Installation and compatibility](../../benchmarks/development/verify/README.md) | Default tools passed 28 groups, ten upgrade and ten rollback checks against the prior pair. Extracted Linux ZIPs passed 28 default and 21 light groups. The two ZIPs produced identical Inventory Wasm. |

Physical hardware, other operating systems and remote CI were outside
the local run.
