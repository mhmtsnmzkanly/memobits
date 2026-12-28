# Release measurements for the cost model

The [cost model](../../docs/compiler/optimization-planner.md#cost-model)
is opt-in. The first comparison isolates it. The second measures the
entire optimization pipeline. Timings are medians. Each pair reads
before → after.

## Old planner versus cost scoring

Both release compilers used `--optimize`. The baseline is `04057bc0`, the candidate is `f53475c9`.
The sparse workload has a single removable scalar return copy after
256 checked additions. Declining it avoids a whole-program clone and
extra verification. The median build took 53% less time at a cost of
six additional bytes in both Core and Component. Median peak compiler RSS
fell by 256 KiB on this workload. Other probes showed increases of up
to 384 KiB. The other nine pairs had identical
Core SHA-256 values, so their execution differences are measurement noise.

Build ranges show the minimum and maximum over 11 samples. RSS is
per-process peak resident memory. The last column counts 64 KiB linear
memory pages on both sides. No measured instance grew.

| Workload | Core bytes | Build ms [range] | RSS KiB | Pages |
| --- | ---: | ---: | ---: | ---: |
| async | 82077 | 77.05 [73.99–80.45] → 77.82 [74.22–98.15] | 20352 → 20608 | 18 |
| call | 684 | 4.84 [4.18–5.32] → 4.83 [4.38–6.38] | 13696 → 14080 | 17 |
| collection | 2408 | 5.64 [4.58–8.44] → 5.22 [4.91–6.93] | 13696 → 13824 | 18 |
| dense | 1836 | 5.05 [4.86–5.69] → 5.22 [4.87–5.94] | 13824 → 13952 | 17 |
| dispatch | 1563 | 5.19 [4.56–6.58] → 5.14 [4.65–6.17] | 13824 → 13952 | 17 |
| loop | 1251 | 4.45 [4.28–5.24] → 4.42 [4.29–4.77] | 13696 → 13952 | 17 |
| repeat | 1164 | 5.23 [4.46–5.86] → 5.20 [4.63–6.67] | 13696 → 13824 | 17 |
| scalar | 988 | 4.95 [4.42–5.70] → 4.95 [4.62–5.89] | 13696 → 13952 | 17 |
| sparse | 22190 → 22196 | 34.12 [33.49–37.16] → 16.08 [15.44–19.90] | 15104 → 14848 | 17 |
| text | 2156 | 4.77 [4.60–5.13] → 4.73 [4.56–5.12] | 13696 → 13952 | 18 |

Sparse warm calls in microseconds follow. The Wasmtime median differed by
10 ns. Both browser measurements also agreed at 65,536 calls per batch.
Treat small deltas with caution. Even identical bytes produced variation across runs.

| Case | Wasmi | Wasmtime | Page | Worker |
| --- | ---: | ---: | ---: | ---: |
| sparse | 1.323 → 1.333 | 0.120 → 0.130 | 0.146 → 0.146 | 0.171 → 0.171 |

Three application builds used the same CLI flags. Source, Wasmi,
Wasmtime and Component agreed on output. Both binary formats matched
byte for byte between planners for each app.

| Application | Core bytes | Component bytes | Build ms [range] | RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| reading-parser | 7070 | 7126 | 49.24 [48.64–51.16] → 49.61 [48.59–50.77] | 15104 → 15360 |
| event-replay | 10207 | 10263 | 20.42 [19.40–22.72] → 20.04 [18.84–21.21] | 15744 → 15872 |
| stock-ledger | 9984 | 10040 | 19.20 [18.35–21.14] → 19.28 [18.29–19.77] | 15744 → 15872 |

## Example corpus with both planners enabled

Of 66 examples built with each planner, 51 produced identical Core bytes.
The table covers **only the 15 changed projects**. Their median per-project
build-time reduction was 47.3% (range 19.2–68.7%). Median peak RSS delta
was −512 KiB (range −4,360 to +96). Median Core size rose 0.20%, with a
maximum of 2.08%. Declined rules include folding, pruning, fixed indices
and final return copies. Skipping even a few changes can avoid validating
a large revision again.

Each changed pair matched source stdout under both engines. CLI timings
include process and engine startup, instantiation, output and default fuel
metering. The median per-project changes were +0.63% and +0.17% for Wasmi
and Wasmtime respectively. These observations do not isolate guest speed.
Two differences above 5% disappeared on a 51-sample follow-up. Hashing
on Wasmi measured 3.69 → 3.66 ms and cron on Wasmtime 18.82 → 18.76 ms.

| Project | Core bytes | Build ms | RSS KiB | Wasmi CLI ms | Wasmtime CLI ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| enums | 4762 → 4861 | 26.49 → 16.82 | 16000 → 15488 | 2.64 → 2.60 | 7.73 → 7.69 |
| bigint | 71479 → 71642 | 154.95 → 57.26 | 22156 → 20872 | 5.80 → 5.55 | 54.45 → 54.78 |
| boids | 17256 → 17260 | 30.68 → 16.94 | 15360 → 15104 | 3.41 → 3.46 | 16.28 → 16.26 |
| crc-base64 | 18264 → 18267 | 45.12 → 19.13 | 16512 → 16128 | 3.35 → 3.37 | 13.12 → 13.17 |
| cron | 24467 → 24479 | 69.14 → 55.84 | 16768 → 16768 | 3.77 → 3.77 | 20.23 → 19.02 |
| genetic-vm | 16553 → 16653 | 19.94 → 13.10 | 14976 → 14720 | 19.11 → 18.20 | 19.78 → 20.63 |
| hashing | 19470 → 19482 | 63.96 → 40.30 | 16612 → 16584 | 4.78 → 5.20 | 15.25 → 15.54 |
| heat-wave | 70271 → 70409 | 91.08 → 43.73 | 18960 → 17928 | 7.21 → 7.22 | 49.73 → 50.52 |
| ini-config | 82904 → 83414 | 180.99 → 76.42 | 22524 → 21244 | 5.29 → 5.37 | 61.78 → 61.38 |
| lru-cache | 45923 → 45927 | 114.18 → 54.87 | 20700 → 19672 | 3.43 → 3.46 | 32.20 → 32.44 |
| mini-games | 228000 → 230169 | 787.70 → 246.92 | 33592 → 29232 | 4.64 → 4.66 | 121.00 → 121.20 |
| nbody | 56927 → 57171 | 118.94 → 44.27 | 18736 → 17792 | 37.88 → 38.30 | 45.22 → 44.77 |
| neuro-arena | 26938 → 27217 | 61.93 → 36.83 | 16384 → 16480 | 2.76 → 2.75 | 19.48 → 19.74 |
| pid-robot | 34798 → 34810 | 55.66 → 29.34 | 18388 → 17500 | 19.45 → 19.81 | 32.71 → 32.55 |
| xor-mlp | 12994 → 13006 | 16.91 → 12.03 | 15232 → 14976 | 65.84 → 66.71 | 39.88 → 39.28 |

## Current compiler with optimization off versus on

These warm call times in microseconds include all optimization rules.
They cannot be attributed to the cost model alone.

| Case | Core bytes | Wasmi | Wasmtime | Page | Worker |
| --- | ---: | ---: | ---: | ---: | ---: |
| async | 83846 → 82077 | 7200.208 → 7061.886 | 3028.019 → 3008.341 | 943.750 → 993.750 | 1025.000 → 1125.000 |
| call | 828 → 684 | 16.431 → 9.518 | 1.313 → 0.902 | 0.659 → 0.684 | 0.708 → 0.659 |
| collection | 2431 → 2408 | 28.955 → 26.611 | 2.565 → 2.305 | 1.733 → 1.538 | 1.807 → 1.562 |
| dense | 1886 → 1836 | 45.937 → 48.713 | 25.438 → 26.300 | 4.370 → 4.810 | 4.346 → 4.834 |
| dispatch | 1571 → 1563 | 30.437 → 30.658 | 17.463 → 17.142 | 2.979 → 2.954 | 2.979 → 2.954 |
| loop | 1255 → 1251 | 21.000 → 16.641 | 1.863 → 1.864 | 1.270 → 1.245 | 1.294 → 1.294 |
| repeat | 1234 → 1164 | 31.410 → 26.931 | 1.924 → 1.903 | 1.099 → 1.123 | 1.099 → 1.123 |
| scalar | 1103 → 988 | 23.034 → 20.800 | 1.733 → 1.793 | 1.367 → 1.367 | 1.465 → 1.465 |
| sparse | 22196 | 1.593 → 1.603 | 0.160 → 0.160 | 0.146 → 0.146 | 0.195 → 0.171 |
| text | 2292 → 2156 | 202.464 → 107.384 | 8.466 → 5.130 | 7.324 → 3.979 | 7.397 → 4.028 |

String scans and direct calls show the largest native improvements.
The six-arm switch is slower in this Chromium run. The same dispatch
policy was already present in the baseline. Async is also slower on
the page. The probes do not establish a universal speedup. The automatic
policy stays off by default.

## Reproduction

Use the [benchmark prerequisites](README.md#reproduce) with Rust 1.99.0,
Linux x86-64, Ryzen 9 9950X, default Cargo features, Wasmi 2.0.0,
Wasmtime 38.0.4 and Chromium 161.0.8219.4. Save the release CLI from
`04057bc0` as `$old` outside the build tree. Use an available logical
CPU in place of 2. Run sequentially from the repository root.

```sh
cargo build --release --locked -p memobits-cli
current="$PWD/target/release/mb"
policy=$(mktemp -d)
total=$(mktemp -d)
taskset -c 2 python3 benchmarks/optimizer/projects.py "$old" "$current" >"$policy/projects.jsonl"
taskset -c 2 python3 benchmarks/optimizer/build.py "$old" "$policy" --baseline-optimized --current "$current"
taskset -c 2 python3 benchmarks/optimizer/build.py "$current" "$total" --current "$current"
for probes in "$policy" "$total"
do
  MB_OPT_PROBES="$probes" taskset -c 2 cargo test --release --locked -p memobits-cli --test optimization_measure -- --nocapture
  node benchmarks/optimizer/browser.cjs "$probes"
done
```

The builder verifies source, both Core engines and Component, repeated
builds and unchanged default Core bytes. It saves build time and RSS
samples beside each Core pair. For the application rows use the original
manifests in `examples/apps` with `build --project PATH --core --optimize`
and the same timing procedure. No artifact cache or guest fuel metering
was enabled for the timed probes. Each process build includes GNU time,
startup and file I/O. Alternate order after three warm-ups per side.
Measure 11 fresh builds, 21 warm native calls and 11 browser batches per
side. Browser batches use 4,096 calls or 16 for task-flow and include
result checks. Native calls exclude result checks. Native engine setup
is reported separately as a single observation. Browser and native
harnesses read the same bytes. The page passes compiled modules to a
Worker. All calls check the result and stable memory size. Page counts
do not measure peak live heap, allocator traffic or host engine memory.

The [R8 verification](../../docs/compiler/remediation.md#r8--guest-policy-and-capacity-decisions) isolates dispatch and repeats the browser controls on a later compiler.
