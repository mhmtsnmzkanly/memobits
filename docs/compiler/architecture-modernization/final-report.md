# WP-09 architectural review

The reviewed code and tests are at
[`846965b`](https://github.com/mhmtsnmzkanly/memobits/commit/846965baa588358530675369ede5a0f09a76cc3b)
on `feat/worklist-language`. The comparison starts at
[`4db2049`](https://github.com/mhmtsnmzkanly/memobits/commit/4db2049123f6ec962fae11ef2bed7d1f473f1bd0).
The [ledger](progress.md) records the individual slices, regressions
and decisions. This report and its evidence follow in a documentation
commit so the measured tree can be identified exactly.

## Inventory and responsibility

Run `python3 -B docs/compiler/tools/review.py 4db2049 f2182ca 846965b`.
The [inventory](../tools/review.py) counts tracked Rust under each crate's
`src`, including unit tests, comments and blank lines. Integration tests
and Memobits source libraries are outside these counts. Edges are direct
normal path dependencies.

| Revision | Files | Lines | Bytes | Edges |
| --- | ---: | ---: | ---: | ---: |
| Main `4db2049` | 178 | 105943 | 4078662 | 36 |
| After B16 `f2182ca` | 189 | 110053 | 4230866 | 39 |
| Review `846965b` | 190 | 110724 | 4256217 | 39 |

The largest files remain [type checking](../../../crates/memobits-analysis/src/types.rs)
(11785 to 12274 lines) and [lowering](../../../crates/memobits-analysis/src/lower.rs)
(5800 to 5989). The Component List and record adapters stayed at 3485
and 3308 lines. Additional syntax, inference, ownership and editor paths
outweigh the lines removed. D1 eliminated a second decision about which
`concat` method to call. Using the selected operation fixed a crash on
an unrelated zero-argument method. Name lookup, diagnostics and untyped
constant expressions still depend on spellings. In `lower.rs` the direct
comparisons of `name` or `operator` to `concat`, `-`, `&&` and `||`
fell from seven on six lines at both `4db2049` and `96bc1a6` to zero
at `846965b`.

As a textual duplication check, take each file from the inventory,
strip leading and trailing whitespace on each line and discard blank
lines and lines starting with `//`. Count every overlapping ten-line
window without crossing files. Subtract the number of distinct windows
across the tree from the total. Main had 2987 extra occurrences in
98145 windows (3.04%). B16 had 2991 in 101871 (2.94%). The reviewed
tree had 3010 in 102496 (2.94%). This measures repeated text, including
boilerplate. It cannot detect equivalent algorithms with different names.
In particular, six sites in type checking initialize the same vectors
for temporary projections and selected calls. New facts require keeping
those initializers in sync. A future extraction should leave the enclosing
scope and specialization state explicit.

All three new edges support the [runner](../../../crates/memobits-runner/src/lib.rs).
The CLI depends on it, and it depends directly on the runtime and package
ABI. `cargo tree --locked -p memobits-runner -e normal` also shows the
entry ABI transitively. The compiler stays out of the runtime executable.
Moving dependency verification and rendering into the loader gives both
commands the same behavior. The CLI retains project selection and source
compilation. The [header codec](../../../crates/memobits-package-abi/src/artifact.rs)
keeps wire validation independent of filesystem access.

The [range lowering](../../../crates/memobits-analysis/src/lower/ranges.rs)
and [permission wrappers](../../../crates/memobits-resolve/src/permissions.rs)
each have a narrow phase-specific role. The former handles loop bounds and
progression. The latter binds optional calls and the permission query before
analysis. Keep these helpers private to their phases. The
[byte operations](../../../crates/memobits-core/byte-io.md) and
[collections](../../../crates/memobits-core/collections.md) now use Rust Core
definitions and the existing analysis pipeline. A separate trusted loader
remains subject to [D4](progress.md#d4-physical-library-gate).

The independent review also checked narrow internal types. Assignment
steps preserve target paths for overlap checks. Default expression
identities must survive specialization. Dependency records support
diagnostic recovery. None of these requires a public abstraction.
Supported legacy collection imports and the [CLI fallback](../../../crates/memobits-cli/README.md)
for headerless modules remain intentional. The standalone runner
requires the new header.

## Contracts and remaining limits

- F38 recovery follows resolved symbols and selected calls. Physical paths,
  workspace URIs and import aliases must preserve package identity. The
  [LSP](../../language/lsp.md) refuses ambiguous edits. Its tokens describe
  syntax. A repeated source manifest requires consistent import selection
  and placement across the graph.
- [A1](progress.md#a1-owner-transfers) transfers whole owners at the three
  formerly rejected boundaries. Temporary loans must still end before
  conflicting access. Primitive projections support immediate shared call
  arguments. Stored handles and escaping loans remain subject to the
  [language rules](../../language/rules.md). [A4](progress.md#a4-tuple-transport-design)
  is a transport specification. TE017 and LE900 still apply there.
- The [project contract](../../language/package-dependencies.md) rejects
  the old manifest. Source exports can include interfaces. Artifact requests
  are distinct from startup grants. Postcard header v1 and the JSON locator
  leave entry and package ABI metadata separate. Hashes detect mismatches
  but do not authenticate publishers. See [host and linking regressions](../../../crates/memobits-cli/tests/host_selection.rs).
  The [Component contract](../../language/component-model-contract.md) still
  limits supported signatures and linking.
- [D2](core-api-inventory.md) inventories APIs without introducing names.
  [D3](progress.md#d3-optimization-gate) and D4 remain deferred. A future
  pass must account for trap order, allocation, loan ends, releases and host
  calls. No optimizer, trusted intrinsic mechanism or unconditional hashing
  policy was enabled.

## Correctness evidence

[Main Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49548209544)
passed on `4db2049`. [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634575555)
passed on `846965b`. [Release CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799)
ran the full three-platform workflow on the same commit with Rust
1.100.1 (20ddd0171). Formatting, workspace check, Clippy, both test
configurations, both builds and both debug smoke tests passed. Counts
below exclude the separate guide smoke runs, which each passed 345 tests.
No test failures or ignored tests were reported.

| Full CI job | Default workspace | Light CLI and runner |
| --- | ---: | ---: |
| [Linux x86-64](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152864744695) | 2363 | 1254 |
| [macOS ARM64](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152864744513) | 2363 | 1254 |
| [Windows x86-64](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152864744816) | 2364 | 1256 |

Release builds and smoke tests also passed on
[Linux](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152889784192),
[macOS](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152889784024)
and [Windows](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799/job/152889784156).
All six release profiles passed 345 guide tests each. The workflow
uploaded three platform archives with default and light builds of
`mb` and `mb-runtime`. There was no tag or publication to main.

The B16 schema change prevents comparing a single manifest unchanged
across the entire branch. For the final analysis refactor the
[equivalence script](../tools/equivalence.sh) used light debug builds of
`f2182ca` and the final compiler sources with the same B16 examples and
libraries on disk. [All 2048 files matched](progress.md#d1-typed-dispatch).
The SHA-256 of each 124-entry `wasm.sha256` was
`11a863c4c4c8f027bd663d17766bd6dcb1d85bd3ee6a2ae62f25a466f9ec9b72`.
The 54 single-file failures in each of analysis and ownership involved
imports. All 62 project checks succeeded.

The revised [guide](../../../examples/guide/README.md) includes the
`concat` regression. Its 345 tests passed from source and prebuilt Wasm.
Source, Core on both engines and the Component returned `Ok(i32(42))`.
Two independent release test builds were byte-identical at 894034 bytes
(SHA-256 `08b0f56329896c2bd7fd94793fc232ee9b6ba517ece42ad75e24c80d9f620b6a`).
Both passed all 345 tests. The ordinary module was 3767 bytes.
The [WP-01c archive](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md) recorded 264 tests
and 3694 bytes. Both the input program and artifact schema have changed
since then.


## Measurement conditions

Linux 6.8.0-155-generic x86-64, shared AMD Ryzen 9 9950X guest, Rust
1.99.0 (b940084d7), LLVM 23.1.1, Wasmi 2.0.0 and Wasmtime 38.0.4.
The default release build used the same compiler sources, manifests,
lockfile and libraries as `846965b`. On a clean target the command below
took 916.42 s and 1289464 KiB maximum RSS. Repeating with no edits took
0.10 s and 46972 KiB. Touching `crates/memobits-cli/src/main.rs` and
rebuilding just the affected crate took 25.11 s and 457260 KiB. These
are single observations. Cargo reused dependencies for the latter builds.
Rust incremental code generation was off. The clean build shared the
machine with tests and other low-priority work.

```sh
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1 CARGO_INCREMENTAL=0
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=32
/usr/bin/time -v nice -n 19 cargo build --release --locked -p memobits-cli -p memobits-runner
```

Main, with only `-p memobits-cli`, took 537.47 s and 1293156 KiB
from clean, 0.14 s and 46664 KiB unchanged, and 17.82 s and 450216 KiB
after touching the CLI entry file. The new distribution includes the
standalone runner. The clean review build also received 72% CPU and
incurred 8722 major faults, versus 93% CPU and 4215 major faults on main.
The wall-time difference cannot be assigned to source changes alone.

A [matched rebuild](review-release.csv) isolates the release CLI crate.
Keep the release environment above, omit the runner target on both sides,
pin each build with `taskset -c 2` before `nice` and touch the entry file
before each trial. Alternate build order and discard the first three pairs.
Across ten pairs the median rose from 14.43 s (14.25–15.38) to 16.12 s
(15.46–18.37), **+11.7%**. Median peak RSS rose from 446194 to 454384 KiB.
This is a reproducible cost of rebuilding the optimized Rust CLI.

Cargo rebuilt only `memobits-cli`. GNU `nm -SC --size-sort` on the two
binaries showed 442210 and 498385 bytes summed across text symbols
(`T` and `t`) whose names start with `mb::`. Project commands grew from
18499 to 42460 bytes and LSP from 49742 to 65005. The Component group
stayed near 263000. Inlining and code sharing limit attribution by symbol.
The complete release CLI grew from 34365416 to 35245576 bytes (+2.6%).
The separate runtime executable was 25721816 bytes. Recheck optimized
build costs before expanding editor or project commands. These times
measure building the tool itself. Guest compile times appear below.

### Developer iteration

The [debug run](review-debug.csv) used two clean checkouts, separate
targets and one job per build. In each checkout run the following once
from clean, then touch `crates/memobits-cli/src/main.rs` before every
rebuild. Alternate which checkout builds first. Discard trials 1–3.
GNU time reports seconds and peak RSS in KiB.

```sh
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=1 CARGO_PROFILE_DEV_DEBUG=0
/usr/bin/time -f '%e %M %U %S' nice -n 19 cargo build --locked -p memobits-cli --no-default-features
```

| Run | Main seconds | Review seconds | Main / review peak RSS KiB |
| --- | ---: | ---: | ---: |
| Clean, one build | 118.29 | 125.48 | 688296 / 687996 |
| Rebuild, 10 samples | 1.140 (0.98–1.28) | 1.235 (1.11–1.37) | 276652 / 289032 |
| Rebuild on CPU 2, 30 samples | 0.77 (0.57–1.33) | 0.77 (0.58–1.42) | 276870 / 288124 |

The first rebuild median increased 8.3%. The [repeat](review-rebuild.csv)
put `taskset -c 2` before `nice` for both builds. Both user CPU medians
were 0.55 s and the elapsed medians matched. Only the CLI crate rebuilt.
Its light debug executable grew from 40924832 to 43262296 bytes (+5.7%).
GNU `size -A` showed the text section growing from 16853077 to 17926357
bytes. Additional compiler work and linking a new loader both increase
the amount of code shipped in the CLI. Rebuild peak RSS medians rose
about 4%. The two clean runs overlapped a separate low-priority release
build. They describe one shared-host session and cannot establish a
repeatable clean-build regression. Repeated clean builds would recompile
all dependencies on this resource-constrained runner.

### Guest compilation

Run the [measurement command](verification.md#repeated-map-measurements)
five times. The deterministic [513-byte input](../../../crates/memobits-cli/tests/fixtures/alloc_layer/map_reuse.mb)
replaces 256 owned values in a 32-entry map, attempts a 131072-byte
reservation and removes a key twice. Both policies use a 10240-byte
stack. Each trial includes three warmups and ten measurements per
operation. The [raw samples](review-timings.csv) are nanoseconds.
The tables show medians with minimum and maximum in microseconds.
Checks and stripped builds include process startup. Peak RSS was sampled
once per command with `/usr/bin/time -v` outside the harness.

| Memory | Check | Build | RSS KiB check / build |
| --- | ---: | ---: | ---: |
| Fixed | 29968 (29113–121089) | 17318 (15930–71527) | 13160 / 12780 |
| Growable | 29948 (28972–95533) | 17494 (16073–67452) | 13164 / 12392 |

### Direct main comparison

The [paired series](review-pairs.csv) used separate projects on CPU 2.
Each ran the same source under the matching manifest for each compiler.
For `4db2049` place the entry in `[package]`, use `[build]` with `alloc`
false or true, and retain the one fixed heap page and stack limit.
For `846965b` use the [test policies](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs).
Both use the name `layers` and entry `main::main`. Build the older CLI
with the same release options, omitting the new runner package.

For each of five series run fixed then growable, `mb check` then
`mb build --strip --output map.wasm`. Alternate which CLI starts each
pair, with main first on odd measured trials. Discard three warmup
pairs per command and record 50 pairs with Python `perf_counter_ns`
around `subprocess.run` with captured output. Read the artifact after
stopping the clock. This gives 250 samples per cell. The fourth and fifth series
overlapped other local measurement work. Their long tails illustrate why
these runs are unsuitable for precise speed estimates.

| Operation | Main µs | Review µs | Median change |
| --- | ---: | ---: | ---: |
| Fixed check | 36445 (29532–129785) | 36114 (29525–262466) | −0.91% |
| Fixed build | 19436 (16106–103755) | 19350 (16393–105686) | −0.44% |
| Growable check | 33684 (28967–185102) | 33420 (28758–185969) | −0.78% |
| Growable build | 20528 (16076–216803) | 21321 (16227–157610) | +3.87% |

The first growable build median rose 5.06%. Four repeats gave −3.01%,
+1.58%, +6.01% and +0.50%. Fixed check exceeded 5% in the last two
series. Neither pooled median crossed the review threshold. The new CLI
also hashes the module and writes a locator when building. Checks do not
write files. The comparison below repeats the measurements with no
overlapping local benchmarks.

For the control, run six pairs of full [measurement tests](verification.md#repeated-map-measurements),
alternating which revision goes first. In the private main checkout use
the same test module, fixture, `Shape` and `shape` from the review tree
with main's own `make_fixture`. Replace `allocator='fixed'` with
`alloc=false` and `allocator='growable'` with `alloc=true`. The
[control data](review-control.csv) include six setups and 60 timed
samples per revision and operation. Median fixed builds increased from
16867 to 17290 µs (+2.51%), growable from 17622 to 18068 µs (+2.53%).
Check medians decreased about 1% in each case. Warm call median changes
ranged from −2.9% to +4.9%. The largest change was fixed Wasmtime
(35.78 to 37.52 µs). The first review trial alone had a 64.32 µs
median, and the next five were between 35.62 and 37.79 µs. Neither
check, build nor warm call costs showed a repeatable increase above 5%.

Fixed Wasmi setup did cross the threshold in the six control pairs,
from 192.68 to 234.00 µs (+21.45%). Five of six pairs were over 5%
slower. To isolate the inputs from the two different test executables,
we repeated setup with a single release test binary and three fixed
modules. The [setup measurements](review-setup.csv) contain 60 fresh
processes per input, rotating all six input orders ten times on CPU 2.

To reproduce, copy the measurement helpers from `samples` through
`execute` and their warmup and trial constants into one integration
test. Read the selected file and call `execute(&expose_memory(&bytes), 2, 1)`
once per process without fuel instrumentation. For the diagnostic third
input remove the final 54-byte custom section from the stripped review
module. Both engines still returned 1 and retained two pages.

| Input | Wasmi setup µs | Wasmtime setup µs |
| --- | ---: | ---: |
| Main | 183.24 (146.90–256.51) | 4574 (4249–5938) |
| Review | 183.84 (146.73–311.36) | 4587 (4220–6051) |
| Review without header | 184.17 (149.34–257.31) | 4624 (4261–5738) |

With a common binary the Wasmi setup difference was +0.33%. The header
and changed instructions did not reproduce the earlier gap. These tests
isolate engine setup. The original difference between harnesses remains
unattributed. CLI startup and locator validation are outside this test.

The stripped main and review code sections differed despite identical
lengths (5368 bytes fixed and 5394 growable). In both modules
`wasmprinter` showed five loop initializations where the assignment of
the lower bound now follows evaluation of the upper bound. The new custom
section accounts for the size change. The instruction count, fuel,
results and retained pages matched for each policy.

## Artifact and engine costs

Each stripped Core module had 11 defined functions and zero imports.
The fixed image had 2559 decoded operators and no `memory.grow`.
The growable image had 2575 and included growth. The
[allocation tests](../../../crates/memobits-cli/tests/alloc_layer.rs)
also check helper omission for the allocation-free program, refusal,
nested releases and fixed-pool reuse. Compared with the
[B13 measurements](progress.md#b13-step-8-collection-measurements)
the fixed Core and Component gained 54 bytes each and the growable pair
52 bytes each, under 1% in all four cases.

| Policy | Core / Component bytes | Initial / max pages | Host cap | Retained | Result | Fuel Wasmi / Wasmtime |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed | 5656 / 5712 | 2 / 2 | 2 | 2 | 1 | 1362786 / 859210 |
| Refused growth | 5682 / 5738 | 1 / 65535 | 1 | 1 | 1 | 1362976 / 859217 |
| Successful growth | 5682 / 5738 | 1 / 65535 | 5 | 3 | 2 | 1365033 / 859249 |

Each engine got a separate Core instance with an extra memory export.
After the first call, page counts stayed constant in both engines.
This bounds linear memory growth for the workload. It does not count
live heap bytes. Fuel was identical across the five first calls in
each engine and policy on separate instances with a 10-billion-unit
budget. Engine units are not comparable. Wall-time runs had metering off.
Setup includes engine creation through instance and export lookup
(five samples). Warm calls include the result and memory checks (50 samples).

| Policy | Wasmi setup | Wasmi call | Wasmtime setup | Wasmtime call |
| --- | ---: | ---: | ---: | ---: |
| Fixed | 187 (181–210) | 212.3 (205.6–327.5) | 5131 (4926–5539) | 37.1 (34.1–59.5) |
| Refused growth | 142 (129–162) | 211.9 (205.9–493.4) | 5517 (5232–6038) | 36.9 (33.9–71.4) |
| Successful growth | 119 (110–125) | 210.9 (205.4–290.6) | 4362 (4168–4494) | 36.0 (33.9–70.5) |

The revised B13 build and warm engine medians were all within 5% of
these results. Individual checks exceeded 120 ms and the first growth
trial had a Wasmtime median of 54.2 µs. Later trial medians ranged from
34.0 to 43.4 µs. The shared host and fresh JIT setup limit precision.
The workloads in the equivalence corpus have correctness coverage.
Only the map workload has this timing and fuel breakdown. No general
speedup or specialization-count claim follows.

## Next step

Main passed [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49649958148)
at `a6b0400` after integration. The
next compiler task is to reproduce the remaining [temporary receiver
limits](../../language/known-limits.md#temporary-owners-f04) with a concrete
consumer and a failing test. Preserve the existing loan and cleanup
boundaries. Research proposals and any DG-2 decision stay separate.
