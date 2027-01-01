# Compiler and runtime measurements

## Reproduce local application and boundary checks

Keep one copy of each release CLI. Run from the source root on Linux
with Playwright resolvable from Node. Use a new output directory.
The [application pair driver](../../../benchmarks/development/guest-pairs/run.py)
requires the optional local RGB Studio and Gelgit V2 fixtures. The pixel
probe checks deterministic frames in separate Chromium processes. It edits
only the staged copy, fails on an unknown probe layout and never adds
hashing time to the timing samples. The Gelgit replay checks every word of
the state. Use the same executable twice for an A/A control.

```sh
python3 -B benchmarks/development/guest-pairs/run.py "$BEFORE" "$AFTER" \
  --pairs 10 --patterns sequential mirror_tiles --check-pixels
python3 -B docs/compiler/tools/source_shapes.py "$BEFORE" "$AFTER"
node benchmarks/development/codegen/run.cjs "$BEFORE" "$AFTER"
"$AFTER" build --lib --core --project benchmarks/state-session/project.toml \
  --output "$OUT/state.wasm"
node benchmarks/state-session/transfer.cjs "$OUT/state.wasm"
```

The [transfer probe](../../../benchmarks/state-session/transfer.cjs)
compares 1, 16, 256 and 4096 elements using one trusted Core file on a
page and in a dedicated Worker. A scalar peek crosses the boundary once per
element. A projection calls the guest once and copies a list. A snapshot
reads the existing state into an owned copy. Each arm verifies a checksum,
adapter calls and payload bytes. It then checks range failure, growth and
retirement after a trap. Three warmups precede twelve samples. Timer
resolution can make short operations appear to take zero time. Use the
counters for those cases. These measurements exclude network and Worker
startup and do not model arbitrary untrusted modules.

For the [CPU and instruction probes](../../../examples/cryptography/benchmarks/README.md#follow-a-sampled-function),
keep the IR effects conservative. An append through a shared String mutates
the buffer even when a Boolean reports allocation success. The planner
tests cover the compact prefilter boundary at 4095, 4096 and 4097 units
in both directions, comparing cold, incremental and repeated plans.
No pass is enabled by default by these checks.

## Bulk numeric append and trusted list calls

Release builds `974507dc` → `3629bb01`, Linux x86-64, Chromium 161.
The [prefill guard](../architecture.md#fixed-array-checks-and-cell-transfers)
applies only to an invariant integer append in a recognized counted loop.
The [list session adapter](../../../crates/memobits-runner/web/list-session.md#call-overhead)
is measured separately because the application fixtures use their own JS.

### Application measurements

Run [guest pairs](../../../benchmarks/development/guest-pairs/run.py)
with `taskset -c 1,2` and six pairs in each compiler order. Each RGB
row gives median Worker time from 12 fresh launches and 12 samples on
a reused page per side. The latter used a fresh Worker per sample and
three ABBA then three BAAB groups after warmup. RSS is the fresh-launch
peak renderer increase in MiB. Guest pages are 64 KiB. SHA-256 matched
for each of the seven 4096 × 4096 RGBA buffers.

| Pattern | Fresh ms | Reused page ms | Pages both | Renderer MiB |
| --- | ---: | ---: | ---: | ---: |
| Sequential | 299.5 → 268 | 347.5 → 377.5 | 1,073 | 143.5 → 147.5 |
| Mirror tiles | 283 → 258 | 340.5 → 328.5 | 1,073 | 143.5 → 144.5 |
| Random grid lines | 161 → 133 | 152.5 → 115.5 | 1,052 | 140.5 → 145.5 |
| Photo grid lines | 197 → 173.5 | 177.5 → 155.5 | 2,092 | 225 → 225 |
| Truchet halftone | 749.5 → 741 | 1,076 → 1,028.5 | 2,050 | 221 → 222 |
| Quadtree mosaic | 271.5 → 272.5 | 420 → 435.5 | 1,038 | 282.5 → 279 |
| AllRGB photo | 814.5 → 776.5 | 866 → 729 | 2,069 | 222 → 222 |

Sequential changed direction across launch modes. Quadtree showed
no consistent gain. All eight RGB modules together grew from 217,784
to 218,977 bytes. Gelgit grew from 125,596 to 125,702 bytes. Both
Gelgit versions used 17 pages and agreed over 38,436 ticks and 768
checks. On the candidate page with the original fixture adapter, 100
single ticks took 1.465 → 1.485 and 1.475 → 1.555 ms. A 100-tick
batch took 0.040 ms on both sides. The compiler alone showed no
clear simulation speedup.

With CPU affinity set to core 2, 40 stripped Core builds per side after
four warmups took 14.90 → 14.98 ms for art and 39.10 → 38.19 ms for
Gelgit. Median peak RSS was 19,072 → 19,072 and 25,276 → 25,404 KiB.

### Operations and adapter controls

In separate untimed Chromium runs with named functions and temporary
64-bit counters, one Random Grid Lines frame executed 67,108,866 → 12
`i32.load` and 33,554,432 → 16,777,218 `i32.store` instructions inside
`main::blank`. In AllRGB Photo, `rank::zeros` executed 16,843,014 → 9
`br_if`, 33,686,016 → 9 `i32.store` and 9 → 12 `memory.fill`.
These counts exclude work internal to a bulk instruction.

The two SDKs ran the same baseline Gelgit Core binary
(`a9958d7c843ea417ad96d2e0ce8a7e5238bfba93871c64c837c2dc40142bd781`)
through `openListSession` on a Chromium page. Each trial used eight
warmups and 32 samples per side, alternating order. Restore and full
snapshot comparison were outside the timed interval. Each run checked
all 2,048 words, 4,006 guest calls, 335,872 bytes read, 327,680 bytes
written and 17 pages per side. Median times for 100 individual ticks
were 0.95 → 0.90 and 1.00 → 1.00 ms. The [single-element control](../../../benchmarks/state-session/src/main.mb)
used 50,000 `step` calls per sample. Their total took 12.50 → 7.80 and
12.25 → 7.50 ms. The control emphasizes adapter overhead. A simulation
doing substantial guest work should expect a smaller effect.

### Synchronous render

A page timed only the Wasm `render` export through the fixture adapter,
with verification and image consumption disabled. Each column used
three warmups and 12 samples per side. The second trial reversed the
order. The first two patterns used 1,041 pages on each side here.
The other five matched the Worker page counts.

| Pattern | Trial 1 ms | Trial 2 ms |
| --- | ---: | ---: |
| Sequential | 58.85 → 60.10 | 78.65 → 81.80 |
| Mirror tiles | 40.85 → 40.40 | 40.85 → 40.05 |
| Random grid lines | 49.25 → 40.55 | 48.10 → 39.35 |
| Photo grid lines | 67.55 → 61.90 | 67.60 → 59.75 |
| Truchet halftone | 530.25 → 554.00 | 373.65 → 375.70 |
| Quadtree mosaic | 30.10 → 30.35 | 29.90 → 29.25 |
| AllRGB photo | 503.30 → 538.00 | 334.45 → 332.30 |

Both grids improved in each trial. Sequential and Truchet were slower
here. Quadtree and AllRGB changed direction. The instruction savings
in initialization alone cannot predict end-to-end duration.

## Function and operation profiles

Release `4c63ee22` → `632f0ba4`, Linux x86-64, Chromium 161. The
intermediate compiler `aa4dc457` changes [dispatch](../optimizer-dispatch.md)
only. Revision `35049857` specializes [primitive List pushes](../architecture.md#fixed-array-checks-and-cell-transfers).
The final revision emits [native loops](../optimizer-dispatch.md#single-entry-loops). The fixtures are unchanged.

Diagnostic builds used `--function-names` and Chromium's CPU profiler
with a requested 100 µs interval. Counts below are leaf sample shares
including JS and idle samples. The RGB profile called the SDK renderer
on a page for three frames per pattern. The Gelgit profile ran 200 groups
of 100 single ticks. Shares describe where time went within one recording.
Use separate, uninstrumented comparisons for elapsed time.

| Workload | Function | Before | After |
| --- | --- | ---: | ---: |
| Gelgit single ticks | ocean::valid | 52.5% | 7.4% |
| Gelgit single ticks | ledger::valid | 14.2% | 26.0% |
| Gelgit single ticks | ledger::checksum | 6.3% | 11.1% |
| Gelgit single ticks | JS call adapter | 17.2% | 39.1% |
| Sequential | metrics::unique | 33.1% | 48.3% |
| Random grid lines | main::blank | 45.5% | 41.5% |
| Truchet halftone | main::luminance_plane | 29.5% | 23.9% |
| Truchet halftone | main::clip | 12.3% | 6.2% |
| Quadtree mosaic | main::pyramid | 35.1% | 25.6% |
| AllRGB photo | rank::scatter | 30.3% | 21.2% |

A second run added 64-bit counters to selected Wasm instructions in
temporary copies. Counts cover one RGB frame or the complete Gelgit
comparison including its timing loops. The previous comparison chain
for `ocean::valid` exceeded the old 256-block threshold. Routing its
forward edges directly avoids most equality tests. The inline append
still checks whole-element capacity on each iteration.

| Function | Dynamic operation | Before | After |
| --- | --- | ---: | ---: |
| ocean::valid | i32.eq | 10,541,008,656 | 2,310,490 |
| ocean::valid | i32.load | 168,240,078 | 168,240,078 |
| ledger::checksum | i32.eq | 1,380,211,920 | 0 |
| ledger::checksum | i32.ge_u | 275,853,720 | 275,853,720 |
| main::clip | i32.eq | 563,744,151 | 0 |
| main::blank | direct calls | 16,777,219 | 3 |
| rank::zeros | direct calls | 16,843,017 | 9 |
| main::pyramid | br_table | 17,367,300 | 568,240 |

### Runtime and memory

Run [guest pairs](../../../benchmarks/development/guest-pairs/run.py)
with `taskset -c 1,2` and `--pairs 6` in each compiler order. Both
runs verified Gelgit V2 over 38,436 ticks and 768 checks at 17 pages.
With both binaries on the candidate page, 100 single ticks took
3.380 → 1.430 and 3.495 → 1.450 ms. Across pages, 10-tick batches
took 0.350 → 0.150 and 0.360 → 0.160 ms per 100 ticks. The 100-tick
batch took 0.070 → 0.040 ms in both runs. Gelgit shrank from 135,210
to 125,596 bytes.

All seven 4096 × 4096 RGB frames matched SHA-256 separately. Each row
uses 12 Worker samples per side with fresh Chromium launches, plus
12 per side on a reused page with a new Worker each time, three ABBA
then three BAAB groups after warmup. RSS is the sampled peak renderer
increase in MiB for fresh launches. Guest pages are 64 KiB.

| Pattern | Fresh launch ms | Reused page ms | Pages both | Renderer MiB |
| --- | ---: | ---: | ---: | ---: |
| Sequential | 440.5 → 417 | 393 → 382 | 1,073 | 147 → 143 |
| Mirror tiles | 399.5 → 368 | 344 → 330.5 | 1,073 | 143 → 143 |
| Random grid lines | 252 → 205.5 | 276 → 246 | 1,052 | 144 → 145 |
| Photo grid lines | 300 → 314.5 | 370.5 → 255 | 2,092 | 223.5 → 223 |
| Truchet halftone | 1,110 → 1,112 | 915 → 688 | 2,050 | 221 → 221 |
| Quadtree mosaic | 489.5 → 479.5 | 341.5 → 328 | 1,038 | 282.5 → 278 |
| AllRGB photo | 1,404 → 1,212 | 1,301 → 1,051.5 | 2,069 | 221 → 221 |

Photo grid lines and Truchet had slower fresh-launch medians. Worker
times include setup and transfers. Timing differences of a few ms are
small compared with the observed variation between launches.

The eight RGB modules totalled 220,662 → 217,784 bytes. Three grew
(glass +40, vector +186 and metrics +36 bytes). On CPU 2, 40 release
builds per side after four warmups gave median wall times of
14.95 → 14.96 ms for art and 39.48 → 40.22 ms for Gelgit. Peak RSS
medians were 19,328 → 19,328 and 25,342 → 25,276 KiB respectively.

### Isolated render and engine controls

A separate page timed only the synchronous Wasm `render` call inside
the SDK adapter. Each compiler had three warmups and 12 samples per
pattern in all six compiler orders, repeated twice. This run disabled
image verification and consumption. The first two workloads therefore
used 1,041 pages on both sides. Timings exclude the JS copy and Worker
setup. The intermediate compiler had regressed Quadtree in an earlier
trial (52.7 → 82.25 ms). The baseline varied between trials, so compare
columns within this run only.

| Median ms | 4c63ee22 | 35049857 | 632f0ba4 |
| --- | ---: | ---: | ---: |
| Sequential | 84.50 | 66.25 | 58.65 |
| Mirror tiles | 70.30 | 54.35 | 42.00 |
| Random grid lines | 77.35 | 57.20 | 48.75 |
| Photo grid lines | 100.30 | 79.60 | 67.65 |
| Truchet halftone | 497.20 | 409.00 | 386.20 |
| Quadtree mosaic | 86.00 | 80.55 | 30.05 |
| AllRGB photo | 522.70 | 510.80 | 337.40 |

An independent 780,000-item String workload used the same baseline
runner for both binaries. The unpinned Wasmtime median rose from 68.65
to 87.49 ms. Individual times ranged from 57 to 196 ms. On CPU 2 with
40 samples per side, Wasmtime took 59.29 → 59.16 ms and Wasmi took
207.13 → 198.41 ms including startup. Median peak RSS held at 14,336 KiB
and 8,448 KiB respectively. This control gives no reliable evidence of
a Wasmtime speedup.

## Large block release

Release `e3ad4c1d` → `2fc1176f`, Linux x86-64. The
[allocator](../architecture.md#guest-allocator) now skips the list walk
when a conservative range excludes all neighbors. A single free block
uses its exact header in either release order. The bound occupies eight
bytes inside each nonterminal free block. There are no extra static
bytes, allocations or changes to live block headers.

The Chromium 161 [large block workload](#large-free-block-reuse) below
used the same three batch patterns and two more release orders.
For reverse, release indices 15 through 0. For scattered, release
`(7 * i) % 16` for i from 0 to 15. Each sample includes allocation and
release. Medians use 24 fresh instances per side after six warmups each.

| Pattern | Before ms | After ms | Pages both |
| --- | ---: | ---: | ---: |
| Same size, contiguous | 17.95 | 17.70 | 20 |
| Same size, isolated | 28.25 | 14.10 | 20 |
| Alternating sizes | 10.40 | 9.45 | 20 |
| Reverse | 14.05 | 15.00 | 20 |
| Scattered | 23.90 | 21.30 | 20 |

To isolate release, Node 20.20.2 on CPU 2 called the same Wasm helpers
on 48 live blocks per batch. Only the loop calling `free` was timed.
This includes JS to Wasm call overhead. Each sample averaged 4,000
timed batches after 400 warmups. Each run used 24 measured samples per
version and the second reversed the starting order. Sizes were 80,000
bytes or 12 for the small control. The scattered order uses
`(17 * i) % 48`. Values are median nanoseconds **per 48 releases**.

| Pattern | First run | Reversed order | Pages both |
| --- | ---: | ---: | ---: |
| Isolated | 600.6 → 301.1 | 611.6 → 323.5 | 59 |
| Contiguous | 316.4 → 277.9 | 323.1 → 295.6 | 59 |
| Reverse | 327.9 → 303.8 | 325.5 → 304.1 | 59 |
| Scattered | 472.4 → 451.9 | 482.0 → 452.9 | 59 |
| Small | 287.9 → 285.7 | 297.8 → 294.2 | 3 |

The clearest benefit is for isolated blocks released outside the free
list's address range. Gaps inside that range may still need all eight
probes. The combined Chromium reverse-order case was slower even though
the release-only control improved. A separate 100,000-operation trace
matched returned addresses, 10,969 refusals, cursor, pages, class table
and large free list order and capacities against the previous allocator.
Run `cargo test --locked -p memobits-wasm --lib string_heap` for the
in-tree bounds, overlap, failure and live-data regressions.

### Application checks

[Guest pairs](../../../benchmarks/development/guest-pairs/run.py)
ran with the two release CLIs under `taskset -c 1,2`, six pairs per
compiler order. Each pattern also ran on one page with fresh Workers
in ABBA and BAAB order, two warmups and 12 measured samples per side.
The table gives medians. Renderer RSS is the sampled peak increase in
MiB for fresh Chromium launches. Each guest page is 64 KiB.

| RGB Studio | Fresh launch Worker ms | Same page Worker ms | Pages both | Renderer MiB |
| --- | ---: | ---: | ---: | ---: |
| sequential | 419 → 346.5 | 267 → 265 | 1,073 | 142.5 → 146.5 |
| mirror_tiles | 401 → 376.5 | 260.5 → 267 | 1,073 | 147 → 146 |
| random_grid_lines | 236.5 → 214.5 | 183.5 → 187.5 | 1,052 | 146.5 → 140.5 |
| photo_grid_lines | 368 → 315.5 | 229 → 224 | 2,092 | 224.5 → 225 |
| truchet_halftone | 1,255 → 1,322.5 | 1,010.5 → 1,024.5 | 2,050 | 221 → 222 |
| quadtree_mosaic | 384.5 → 443.5 | 471 → 515 | 1,038 | 281 → 282 |
| allrgb_photo | 1,257 → 1,543 | 1,544 → 1,530.5 | 2,069 | 221 → 221 |

All seven 4096 × 4096 frames matched SHA-256. Gelgit V2 matched over
38,436 ticks and 768 checks with 17 pages. With both versions on the
candidate page, 100 single ticks took 4.05 → 4.28 and 5.25 → 3.495 ms.
Across pages the 100-tick batches took 0.070 → 0.075 and 0.075 → 0.070 ms.
Each of the nine stripped modules grew by 159 bytes. The runs establish
neither a general application speedup nor a reduction in guest pages.

A separate untimed Chromium replay with counters in temporary copies
of the candidate modules counted 134,760 nonzero releases in Gelgit
(including the benchmark loops), none above 65,536 bytes. RGB released
2–7 large blocks per frame. Only random grid lines and photo grid lines
entered the bounded scan (three and five times respectively). Quadtree
mosaic was slower in both Worker comparisons but its three large releases
never entered the scan. The timings alone do not establish the cause.

With both release CLIs pinned to CPU 2, 40 interleaved builds per side
after four warmups gave median wall times of 17.90 → 17.20 ms for art
and 41.04 → 42.00 ms for Gelgit. Median peak RSS was 19,072 → 19,072
and 25,148 → 25,024 KiB respectively. The 780,000-item String workload
with the baseline runner took 121.13 → 118.41 ms in Wasmi and
60.01 → 60.83 ms in Wasmtime. Peak RSS medians stayed at 8,256 and
13,952 KiB.

## Large free block reuse

Release `d232d1cf` → `23ae62cf`, Linux x86-64. See the
[allocator rules](../architecture.md#guest-allocator). Run
`cargo test --locked -p memobits-wasm --lib string_heap` to exercise
the generated allocator in Wasmi. Start with three pages and the first
block at byte 1,024. Allocate all blocks on the left, release them in
order, then keep all requests on the right live. Sizes exclude headers.

| Released bytes | Requested bytes | Fixed, before → after | Growable pages |
| --- | --- | --- | ---: |
| 80,000 + 80,000 | 160,008 | refused → fits | 5 → 3 |
| 160,008 | 79,999 + 80,000 | refused → fits | 4 → 3 |
| 160,008 | 9 + 159,988 | refused → fits | 5 → 3 |

The last row rounds 9 to the 12-byte class. That prefix returns to its
small class on release and cannot later rejoin the large remainder.
The tests also cover both-neighbor merges, an unrelated list head,
a live separator, 1,024 split and merge cycles and a 6,000-operation
mixed trace per memory mode. After each mixed operation the test walks
all lists and live ranges, checks the class bitmap and verifies that
the blocks partition the allocated extent exactly.

A separate Chromium 161 harness used the two revisions' emitted
`reserve` and `releaser` in growable Wasm modules starting at three
pages. Each fresh instance ran 100,000 rounds without touching payloads.
Allocate sixteen 80,000-byte blocks, free them in allocation order,
then repeat the same
batch or allocate and release eight 160,008-byte blocks instead.
The isolated variant interleaves permanent four-byte allocations during
setup. Timings are medians of 24 calls per side, excluding instantiation.

| Batch pattern | Pages | Time ms |
| --- | ---: | ---: |
| Same size, contiguous | 20 → 20 | 10.15 → 13.90 |
| Same size, isolated | 20 → 20 | 10.10 → 22.10 |
| Alternating sizes, contiguous | 40 → 20 | 11.20 → 10.00 |

Only the alternating case saved pages. With isolated ranges the scan
does extra work on every release without finding a neighbor. The time
increase there covers 3.2 million allocation and release pairs. These
figures isolate allocator bookkeeping and exclude application work.

### Applications

[Guest pairs](../../../benchmarks/development/guest-pairs/run.py) ran
twice under `taskset -c 1,2` with `--pairs 6` and reversed compiler order.
The medians below cover 12 fresh Chromium 161 launches per version per
pattern. Renderer memory is the sampled peak increase in MiB. Guest
pages stayed identical. All seven 4096 × 4096 frame hashes matched in
a separate run. Each of the nine stripped modules grew by 98 bytes.

| RGB Studio | Worker ms | Generation ms | Pages both | Renderer MiB |
| --- | ---: | ---: | ---: | ---: |
| sequential | 308 → 370.5 | 145.5 → 187 | 1,073 | 145.5 → 147.5 |
| mirror_tiles | 296.5 → 353.5 | 145.5 → 144 | 1,073 | 145 → 146 |
| random_grid_lines | 206 → 240 | 167 → 183.5 | 1,052 | 151.5 → 149 |
| photo_grid_lines | 281 → 269 | 210 → 199 | 2,092 | 225 → 224.5 |
| truchet_halftone | 861 → 1,041.5 | 818 → 991 | 2,050 | 222 → 222 |
| quadtree_mosaic | 298 → 354.5 | 248.5 → 292.5 | 1,038 | 282.5 → 285.5 |
| allrgb_photo | 1,175.5 → 1,219.5 | 980.5 → 1,010 | 2,069 | 221 → 222 |

A second check kept one page open, started a new Worker per sample
and alternated versions in ABBA and BAAB order. Each side had two warmups
and 12 measured samples per pattern. Median Worker time and cumulative
renderer CPU deltas from Chromium process counters are in ms. CPU includes
other renderer work during the sample.

| Pattern | Worker ms | Renderer CPU ms |
| --- | ---: | ---: |
| sequential | 269 → 274.5 | 280 → 285 |
| mirror_tiles | 284 → 287.5 | 285 → 300 |
| random_grid_lines | 188.5 → 188 | 210 → 210 |
| photo_grid_lines | 253.5 → 265 | 320 → 320 |
| truchet_halftone | 1,139 → 1,128.5 | 1,175 → 1,155 |
| quadtree_mosaic | 435.5 → 397.5 | 435 → 470 |
| allrgb_photo | 1,421 → 1,423 | 1,450 → 1,430 |

The large cold-run differences did not consistently repeat. Neither
application demonstrated a reduction in guest pages or a general speedup.

Gelgit V2 matched over 38,436 ticks and 768 checks at 17 pages.
With the candidate as the current module and both versions on one
page, 100 single ticks took 3.550 → 3.525 ms and 3.955 → 4.655 ms
in the two runs. Batches of 100 took 0.070 → 0.070 and 0.080 → 0.070 ms
across pages. The application timings varied substantially between runs.

On CPU 2, 40 builds per side after four warmups each gave median wall
times of 16.23 → 15.57 ms for art and 41.52 → 40.16 ms for Gelgit V2.
Peak RSS medians were 19,200 → 19,200 and 25,276 → 25,024 KiB.
The 780,000-item String workload below took 116.24 → 116.39 ms in
Wasmi and 62.90 → 61.45 ms in Wasmtime with the baseline runner.
Peak RSS medians changed from 8,192 to 8,256 and 14,016 to 14,080 KiB.

## Guest execution and memory

Release `59879d2e` → `d11b6583`, Linux x86-64 and Chromium 161.
Run [guest pairs](../../../benchmarks/development/guest-pairs/run.py)
with the two release CLIs and `--pairs 6`, repeat in reverse order,
then repeat the first order under `taskset -c 1,2`. The fixtures are
local. The table shows medians for that last run at 4096 × 4096.
Worker time includes setup. Generation is measured inside the Worker.
Renderer RSS is the sampled increase over the initial renderer total,
including browser overhead, sampled every 10 ms. Guest pages are 64 KiB.

| RGB Studio | Worker ms | Generation ms | Pages both | Renderer MiB |
| --- | ---: | ---: | ---: | ---: |
| sequential | 353.5 → 280 | 140 → 141.5 | 1,073 | 144.5 → 146.5 |
| mirror_tiles | 348.5 → 280 | 143 → 139.5 | 1,073 | 145 → 141.5 |
| random_grid_lines | 215.5 → 184 | 173 → 151.5 | 1,052 | 143.5 → 150 |
| photo_grid_lines | 216.5 → 230.5 | 185 → 187.5 | 2,092 | 225 → 224.5 |
| truchet_halftone | 1,024 → 783 | 974 → 752.5 | 2,050 | 222.5 → 223 |
| quadtree_mosaic | 270 → 261.5 | 229.5 → 225.5 | 1,038 | 281 → 276.5 |
| allrgb_photo | 956.5 → 959.5 | 827.5 → 828 | 2,069 | 221.5 → 223 |

All seven output buffers matched SHA-256 in a separate run. The eight
RGB modules totalled 219,527 → 218,606 bytes. Gelgit V2 fell from 135,476
to 134,953 bytes. Its state matched over 38,436 ticks and 768 checks
at 17 pages per instance. In the same page (candidate as current),
single-step delivery took 3.905 → 3.765 ms per 100 ticks. On the other
page (baseline as current) it took 3.430 → 3.440 ms. Across pages the
10-tick batches took 0.360 → 0.375 ms and 100-tick batches 0.070 → 0.070.
The first two unrestricted runs also varied. For example, truchet
generation took 1,234.5 → 823 and 809 → 791 ms. A same-binary control
also varied, so the data support smaller artifacts and unchanged guest
pages, without establishing a general speedup or RSS reduction.

With both CLIs pinned to CPU 2, 40 interleaved builds per side after
four warmups each gave median wall times of 15.34 → 15.16 ms for art
and 39.55 → 39.86 ms for Gelgit. Median peak RSS stayed at 19,072 and
25,280 KiB respectively. A separate 3,000-round List of String workload
(780,000 items, same baseline runner, 16 samples per side including
process startup) took 179.06 → 163.60 ms with Wasmi and 60.81 → 59.99 ms
with Wasmtime. Peak RSS changed from 8,128 to 8,320 KiB and stayed at
14,080 KiB respectively. Neither browser app measures native package
bridge allocation costs.

The [allocator tests](../../../crates/memobits-wasm/src/string_heap.rs)
exercise every small class, 256 small-block reuse cycles and 4,096
non-head large-block reuse cycles with refusal in three fixed pages.
That baseline used whole blocks. See [large free block reuse](#large-free-block-reuse)
for current splitting and release behavior.

## Dependency-free startup and fault reporting

Release `46d299d6` → `da6802ec`, Linux x86-64, Rust 1.99.0. Pin each
CLI pair to one CPU, warm three times per side and run 12 ABBA plus 12
BAAB rounds. The table gives medians in ms for 48 processes per side
(20 for Gelgit V2). CPU includes user and system time. The last column
counts glibc allocation requests in separate runs. Use the Core build
commands below, `mb syntax examples/apps/stock-ledger/src/main.mb`, and
top-level help and version. All seven build pairs matched SHA-256.

| Operation | Wall ms | CPU ms | Requests |
| --- | ---: | ---: | ---: |
| Version | 1.384 → 1.286 | 1.187 → 1.104 | 28 → 16 |
| Help | 1.350 → 1.221 | 1.186 → 1.083 | 27 → 15 |
| Stock syntax | 1.957 → 1.912 | 1.788 → 1.743 | 2,409 → 2,348 |
| Numeric | 2.795 → 2.794 | 2.586 → 2.587 | 1,802 → 1,772 |
| Basics | 3.572 → 3.509 | 3.399 → 3.336 | 8,249 → 8,038 |
| Stock Ledger | 9.676 → 9.637 | 9.349 → 9.298 | 65,279 → 64,940 |
| Event Replay | 10.456 → 10.504 | 10.026 → 10.065 | 67,756 → 67,453 |
| Guide | 14.692 → 14.214 | 14.224 → 13.690 | 100,899 → 99,407 |
| RGB Studio art | 15.553 → 15.270 | 15.111 → 14.853 | 76,246 → 76,062 |
| Gelgit V2 | 43.707 → 44.042 | 43.190 → 43.284 | 293,376 → 293,164 |

The [parser](../../../crates/memobits-syntax/README.md) probe used each
main module in memory in a single optimized process, 10 BAAB rounds.
Median lex/parse times in µs were 1.68/5.22 → 1.65/4.70 for Numeric,
35.32/101.63 → 35.17/98.09 for Stock Ledger, 32.25/81.56 → 30.23/69.79
for Event Replay and 35.31/94.44 → 34.23/84.46 for Gelgit V2. Parse
includes lexing. All four trees and diagnostics matched. Faster parsing
did not consistently improve whole builds. Guide check on four CPUs
used 2,408,787 → 2,373,600 requests and 72,904 → 69,516 KiB median peak
RSS over five memory samples. Wall times varied with load.

The [runtime](../../../crates/memobits-runtime/README.md) probe used
10 BAAB rounds in one optimized process. Resolving the last checked
location among 10,000 records took 663 → 75 µs, encoding them took
1,259 → 484 µs. The [console](../../../crates/memobits-host/README.md)
copied a complete buffered line in 18 → 5 ns for 16 bytes and 257 →
189 ns for 4 KiB. The initial byte-by-byte scan regressed on long lines
and was replaced with a standard buffered delimiter scan. These measure
in-memory operations only. Engine startup, guest execution, terminal
latency and fragmented reads are outside these timings.

## Adaptive planning

Release CLI, `321e8bcd` → `27f5e5da`, Linux x86-64, four available
CPUs, Rust 1.99.0. Median wall time in ms including process startup and
GNU time, three warmups per version and six BAAB plus six ABBA rounds
(24 samples per version). The last column is median peak RSS in KiB
for the default command. All 14 Core artifacts had identical SHA-256
digests across revisions within each mode.

| Workload | Default | With `--optimize` | RSS |
| --- | ---: | ---: | ---: |
| Guide check | 221.72 → 223.21 | — | 72,898 → 72,872 |
| Guide build | 15.44 → 15.32 | 18.49 → 18.83 | 18,300 → 18,296 |
| Reading Parser | 19.47 → 13.70 | 20.26 → 14.91 | 17,708 → 20,402 |
| Stock Ledger | 10.52 → 10.71 | 10.93 → 11.05 | 16,640 → 16,768 |
| Event Replay | 10.39 → 10.59 | 10.83 → 10.83 | 16,768 → 16,640 |
| Collection Report | 23.23 → 18.49 | 24.84 → 19.93 | 17,840 → 21,884 |
| RGB Studio art | 16.07 → 16.13 | 17.18 → 17.10 | 18,248 → 18,244 |
| Gelgit V2 game | 41.94 → 42.26 | 42.49 → 41.99 | 25,396 → 25,524 |

Use the commands below, adding `--lib --strip` for the local libraries.
The [loader](../../../crates/memobits-project/README.md) trades CPU and
memory for latency on uncached, broad selections. In a separate 40-sample
run without GNU time, Reading Parser used 19.33 → 21.99 ms of process CPU
and Collection Report 24.01 → 28.90 ms. Their wall times fell in both
runs. To isolate graph loading from resolution, `mb lock --check` on
Reading Parser without a lock reached the same expected missing-lock
diagnostic in 17.65 → 11.42 ms (15.27 → 18.57 ms CPU). Small independent
apps showed no consistent end-to-end gain. Machine load varied substantially,
including a 553 → 601 ms guide check in the separate run (524 → 528 ms
CPU). Keep large-program verification thresholds unchanged. Intercepted
allocation requests fell from 2,421,700 to 2,408,787 for the guide check
and from 171,698 to 162,294 for the Reading Parser build.

For the [compact planner](../optimization-planner.md#compact-input-planning),
both versions of `passes::optimize` ran on identical lowered IR in one
optimized process pinned to one CPU. Median time per call over 12 ABBA
rounds, 1,000 calls per sample (100 for 32 getters), including verification,
was 2.77 → 2.57 µs for a constant and 29.74 → 26.01 µs for 32 constant
getters. Folding, fixed indexing and a loop differed by less than 2%.
All five probes matched decisions and rewritten IR. The 4,096-unit cutoff
bounds the extra scan and remains a tuning choice.

Linux checks pinned both dependent builds to one CPU, then separately
refused both extra thread spawns with `pthread_create` returning `EAGAIN`.
Optimized Wasm and explanations matched the unrestricted run. Chromium
161 matched all nine local artifact hashes across versions. Gelgit V2
completed 38,436 ticks and 768 checks at 17 pages. No guest speedup is
claimed for identical Wasm.

## Release comparison

Linux x86-64, four available CPUs, Rust 1.99.0. Release CLI at
`6412b876` → `2093cd05`. Each row includes process startup and GNU time.
Three warmups per version preceded four BAAB and four ABBA rounds (16
samples per version). RSS is median peak resident memory in KiB. A
same-binary control gave a 3.3% spread between Collection Report medians.

| Operation | Median ms before → after | RSS before → after |
| --- | ---: | ---: |
| Guide check | 231.20 → 216.22 | 71,900 → 72,048 |
| Guide Core build | 14.20 → 14.35 | 17,416 → 17,672 |
| Reading Parser | 18.05 → 18.57 | 16,812 → 17,068 |
| Stock Ledger | 9.69 → 9.62 | 15,872 → 16,000 |
| Event Replay | 10.51 → 10.12 | 15,744 → 16,000 |
| Collection Report | 22.37 → 22.56 | 17,072 → 17,326 |
| List shifts on Wasmi | 11.49 → 11.54 | 8,064 → 8,192 |
| List shifts on Wasmtime | 8.26 → 8.40 | 13,952 → 13,952 |
| Class reuse on Wasmi | 113.67 → 115.13 | 8,320 → 8,192 |
| Class reuse on Wasmtime | 57.20 → 56.62 | 14,080 → 14,080 |

Run `mb check --project examples/guide/project.toml` (includes test
bodies) and `mb build --core --project PATH/project.toml --output OUT.wasm`.
An untimed guide check with glibc counters recorded 2,477,683 → 2,421,700
allocation requests (including realloc), 290,261,934 → 285,448,144 requested
bytes and 155,192,548 → 152,599,433 bytes in intercepted memcpy calls.
These exclude inlined copies and do not measure live memory.
A second balanced run with 24 samples per side measured the guide
check at 261.26 → 241.06 ms. Separate release probes on resolved input
(40 samples per version) gave type checking at 41.69 → 42.96 ms and
lowering at 89.99 → 90.20 ms. The end-to-end gain does not imply
a speedup in every stage. Reading Parser took 19.62 → 20.72 ms in the repeat.
With 96 samples per version pinned to one CPU it took 19.23 → 19.34 ms,
produced identical bytes and used 171,803 → 171,698 allocation requests.

**Parallelism and determinism.** [Ownership checks](../../../crates/memobits-ownership/README.md)
split immutable functions into at most three ranges. [IR validation](../../../crates/memobits-ir/README.md)
uses at most two. The caller participates and each stage has a separate
nonblocking process-wide permit. A failed thread launch runs its range
locally. A panic still propagates. Each stage merges in the original
order. A 389-function test compares move errors, loan conflicts and labels
with the two serial APIs. Another test crosses the split with a duplicate
path and reversed span. With CPU affinity set to one, two and four CPUs,
`mb build --tests --project examples/guide/project.toml --output threads.wasm`
produced identical Wasm and JSON digests for 441 tests. The two error tests
also passed with all three affinity masks. A Linux fault-injection run
allowed the CLI compiler thread and returned EAGAIN on all four subsequent
thread creation attempts. The two digests still matched. The CLI still
requires its initial compiler thread to start.

During development, 20 guide trials after five warmups took 20.93 /
12.46 / 9.93 ms for validated ownership with one, two and three workers.
On four CPUs the IR partition changed validation from 9.77 to 7.15 ms
(40 samples per side). Two simultaneous ownership clients also completed
without diagnostics. These stage measurements precede the final work
threshold. Thread budgets are per stage and process, without a global
limit across processes.

**Serial dependencies.** Specialization requests still assign function IDs
in traversal order. The checker shares each declaration's method signatures
within a revision, keeping visibility and generic substitutions local.
The guide IR probe matched byte for byte. Wasm body emission retains
ordered trap offsets, profile counters, debug sites and cache replay.
It reuses the computed struct layouts and borrows indirect call signatures.

**Editor.** A count-only split increased the 1,000-function final edit
from 2.90 to 3.63 ms in a generated workload with many trivial getters.
Both stages now require at least 128 eligible functions with five or more
combined values, blocks and locals. Relocation compares symbol fields
without cloning names. In the [edit matrix](../../../benchmarks/optimizer/edit_matrix.py)
live-only repeat (six alternating process pairs, 40 samples after three
warmups, CPUs 1–3), means of process medians in ms were 3.79 → 3.80 for
shifts, 2.92 → 2.93 for final edits, 1.84 → 1.83 for exact reuse and
3.13 → 3.05 for signatures. No general editor speedup is established.

**Guest execution.** Both workloads used the baseline runner with
`--no-fuel-limit` and a fixed two-page heap. For List shifts, start with
u32 values 0–31, insert and remove at `i % 33` for 160,000 iterations,
verify each original element and sum the removed values (2,559,864).
The [reuse workload](../../../crates/memobits-cli/tests/fixtures/bk1_allocator/cross_class_reuse.mb)
cycles through owned strings of three sizes (780,000 items). Chromium
161 page and Worker returned both expected results. Warm List calls
took 1.25 → 1.20 ms (24 fresh instances per side, excluding instantiation).
List code shrank from 2,425 to 2,414 bytes and reuse from 4,091 to 4,084.
No consistent engine speedup was measured. At that revision the shorter bitmap and slot
operations preserved whole-block reuse, class rounding and fragmentation
behavior. Tests exercise all 65,537 small requests and mixed free lists
including a failed oversized request.

**Build dependencies.** For standalone
`cargo build --locked --offline -j3 -p memobits-core --features wasm-encoder`,
only the std encoder feature is needed. With fresh target directories,
dev debug info and incremental compilation disabled, two pairs in opposite
orders took 1.04 / 0.91 → 0.98 / 0.83 s. The encoder rlib shrank from
3,215,172 to 2,501,876 bytes. The Wasm backend still requires Component
types for its ABI and enables them in full builds.

**Equivalence.** The [example comparison](../tools/equivalence.sh)
covered 68 projects. Builds, checks, source and standalone runs and tests
passed. Single-file ownership and analysis each rejected the same 63
entry files without project resolution. Only hashes and byte counts
changed. Of 136 artifacts, 91 changed. Application bytes went from
2,166,255 to 2,165,886 and test bytes from 3,644,316 to 3,643,859.
Repeated test builds matched. The [parity driver](ownership_parity.py)
matched output and exit status on 181 accepted and 366 rejected ownership
inputs and 199 accepted and 348 rejected analysis inputs.

**[Local applications](../../../benchmarks/development/guest-pairs/run.py).**
Two Chromium 161 runs used eight pairs each, reversing compiler order in
the second. RGB Studio art built in 15.97 → 16.22 and 22.98 → 22.43 ms.
Gelgit V2 built in 43.17 → 40.62 and 111.79 → 89.54 ms. All nine artifacts
shrank by seven bytes each. RGB guest pages matched across seven patterns.
Mirror tiles Worker time changed from 281 → 357 and 443 → 273 ms.
Gelgit replayed 38,436 ticks with 768 checks and 17 pages. Single-step
delivery took 3.91 → 3.40 and 3.38 → 3.56 ms per 100 ticks. Runtime
differences were sensitive to run order.

## Package transfers

[Wasmi](../../../crates/memobits-runtime/src/lib.rs) and
[Wasmtime](../../../crates/memobits-runtime/src/wasmtime_engine.rs) share
one immutable pair of record and enum tables across the memory bridges
of each linked package. Scalar-only dependencies need no shared layout
allocation. The [transfer helper](../../../crates/memobits-runtime/src/transfer.rs)
classifies parameters in one pass while keeping original indices and
group order. Each bridge invocation copies up to four engine argument slots
(including hidden result pointers) into a private inline array. Longer
argument lists use a vector. Each call still copies guest-owned data between isolated
memories. Each adapter owns its handles, error type, memory checks,
copy and view translation. Parameter types stay alive through cleanup.
The string release list reserves one pair per string input and allocates
nothing for zero strings. There is no global state or cross-call reuse.

| Path | Order and ownership |
| --- | --- |
| Rollback before entry | For each pending aggregate, attempt nested cleanup when owned, then release the block. Release string cells before their data. Ignore nested errors here and stop on a block failure. |
| After entry | Release string cells. Transferred payloads now belong to the callee. Release input blocks and, for borrowed aggregates, their copied contents first. Attempt the block even after a contents error, reporting the contents error first. |
| Trap | After inputs, release the result block and then its optional view. A cleanup failure takes precedence over the trap. |
| Ordinary aggregate result | Copy, attempt contents cleanup, then release the result block. Report a block failure first, then a copy failure, then a contents failure. |
| Borrowed result | Defer input cleanup. Attempt to redirect the view to caller storage. When applicable, attempt aggregate contents cleanup. Release result block, view block, then inputs. A failure in this last sequence precedes copy, redirection and contents errors. |

Validate every reservation against current memory after possible growth.
Check alignment, header and payload extents, and owned storage capacity.
Enroll a complete copy before releasing its source. Only enter the callee
after preparation succeeds. The [failure tests](../../../crates/memobits-cli/tests/fixed_memory_packages.rs)
cover refusal and cleanup. See the [package contract](../../language/package-dependencies.md).

## Host transfers

The [native probe](host-measure.py) streams 1,120,000 bytes into the CSV
guest. Against `7a3921a6`, fixed arguments, typed callbacks and a cached
length reduced median time from 532 to 446 ms on Wasmi and 149 to 65 ms
on Wasmtime. [Packed wire checks](packed-wire.cjs) compare one-, two- and three-byte host writes.
The [browser probe](browser-turns.cjs) measures payload storage separately
from latency. A 64 KiB event and forward dropped from five nonempty
buffers to two. Transfer only exact private snapshots across Workers.

## Storage

A 20,000-item Queue retained nine pages under the fixed policy and two
under growable memory in the earlier append comparison. Faster append
did not change the linear dequeue cost. The [queue trials](../queue-measurements.md)
compare alternative layouts and the [storage study](../segmented-storage.md)
covers refusal and cleanup. Retain FIFO order and failure ownership.

## Acceptance for future changes

1. Record the candidate commit, baseline, toolchain, workloads, flags and
   memory/fuel settings. Alternate matched runs in a quiet environment.
   Retain raw samples, median and spread. Use at least three warmups and
   ten trials for stable timings. Repeat single setup and suite observations
   before treating differences as actionable.
2. Run the [equivalence procedure](../verification.md#behavioral-equivalence)
   on both revisions. Compare status, diagnostics including spans and order,
   WIT, exports, traps, refusal, locks, hashes and output. Check identical
   Wasm for pure refactors. Explain and validate intentional codegen changes.
3. Run [generated comparisons](../differential-generation.md), negative
   ownership cases, boundary sizes and repeated calls with cleanup checks.
   Include fixed and growable memory and the separately ignored workload.
   Use independent oracles because both engines consume the same compiler output.
4. Run workspace, feature-reduced CLI/runner, guide, example and Component
   checks. Run [platform parity](../../../crates/memobits-runner/platform/README.md)
   with the same artifact on both engines, Chromium page and Worker, and
   the [browser suites](../../../crates/memobits-runner/web/platform/README.md).
5. Apply the [measurement contract](../verification.md#benchmarks-and-quantitative-gates).
   Investigate repeatable median regressions above 5% and review smaller
   changes against noise. Accept performance work only for demonstrated
   gains in a named metric. Reject any unauthorized behavior or safety
   change regardless of speed. Keep each change independently reversible.
