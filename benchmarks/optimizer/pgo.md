# Profile-guided and incremental release measurements

The [profile guide](../../docs/compiler/profile-guided-optimization.md)
explains training restrictions and the decision model. The baseline CLI
comes from `3eff1232` and the candidate from `9df6ebc2`. For profile measurements, the two sides are the
same candidate release CLI, first with `--optimize`, then with
`--optimize --profile-use PATH`. Training time is separate.

## Profile effects

The hot probe calls the repeated arithmetic helper 513 times. A second
function adds 256 checked operations so the static model declines a single
reuse. The profile changes estimated saved operations from 2 to 128 against
15 units of compilation work. Reuse wins and removes 70 Core bytes.
Building that optimized revision costs more because it requires cloning
and rechecking the program. Eight other probes retained the same size. In XOR-MLP a hot pruning
candidate reduced the artifact by 12 bytes. Median CLI time including
startup and execution was 64.08 → 63.48 ms on Wasmi and 39.12 → 39.02 ms
on Wasmtime. Training took 74 ms. Neither CLI result shows a clear speedup.

| Workload | Training ms | Training RSS KiB | Build ms | Build RSS KiB | Core bytes | Profile bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| async | 80.563 | 21632 | 71.589 → 71.695 | 20736 → 20736 | 82077 → 82077 | 232 |
| collection | 4.427 | 14848 | 4.21 → 4.212 | 14080 → 14080 | 2408 → 2408 | 80 |
| event-replay | 19.788 | 17152 | 19.256 → 19.048 | 16128 → 16128 | 10207 → 10207 | 560 |
| hot | 16.724 | 16384 | 16.603 → 35.66 | 15232 → 15488 | 23070 → 23000 | 96 |
| loop | 4.177 | 14720 | 4.018 → 4.008 | 14080 → 14080 | 1251 → 1251 | 88 |
| reading-parser | 49.137 | 16512 | 49.434 → 48.705 | 15488 → 15488 | 7070 → 7070 | 184 |
| stock-ledger | 17.949 | 17152 | 17.185 → 17.988 | 16128 → 16128 | 9984 → 9984 | 552 |
| text | 5.059 | 14976 | 4.779 → 4.719 | 14208 → 14080 | 2156 → 2156 | 80 |
| tree | 6.935 | 15488 | 6.794 → 6.807 | 14464 → 14464 | 7057 → 7057 | 136 |
| xor-mlp | 74.008 | 16384 | 11.122 → 15.686 | 15360 → 15744 | 13006 → 12994 | 304 |

### Warm guest microseconds per call

| Case | Wasmi | Wasmtime | Page | Worker | Pages on both |
| --- | ---: | ---: | ---: | ---: | ---: |
| async | 7210.007 → 7050.905 | 2839.903 → 2861.634 | 968.750 → 968.750 | 975.000 → 968.750 | 18 |
| collection | 20.269 → 20.318 | 1.363 → 1.343 | 1.440 → 1.416 | 1.465 → 1.489 | 18 |
| hot | 24.797 → 21.330 | 1.162 → 1.162 | 1.514 → 1.514 | 1.465 → 1.465 | 17 |
| loop | 14.497 → 14.517 | 1.082 → 1.082 | 1.221 → 1.245 | 1.245 → 1.245 | 17 |
| text | 71.325 → 71.736 | 3.747 → 5.390 | 3.931 → 3.979 | 3.955 → 3.955 | 18 |

The hot probe took 14.0% less time on Wasmi. Wasmtime and Chromium did
not show a corresponding gain. Only the hot pair had different bytes
among the five browser probes. Other timing differences occurred even
on identical modules. The page and Worker used the same compiled modules.
All repeated calls returned `Ok(42)` and retained their initial linear
memory sizes. Page counts do not establish peak live heap usage.

## Edited builds with no profile

Only a same-width literal in main changes. Each helper does three checked
additions and returns a local. Compare the old and new release compilers
using `--core --optimize --cache-dir DIR`. The clean column uses the new
compiler without a cache and the exact column repeats the just-built input.
Each iteration checks byte equality across old, new and clean builds.

| Helpers | Old → new ms | Old → new RSS KiB | Clean ms | Exact ms | Cache file bytes | Rule hits / misses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 5.665 → 5.343 | 13696 → 14080 | 4.825 | 3.769 | 13463 → 14353 | 80 / 8 |
| 100 | 15.197 → 14.83 | 15688 → 16072 | 14.021 | 5.948 | 131637 → 139187 | 800 / 8 |
| 400 | 76.994 → 78.374 | 22872 → 23260 | 76.016 | 11.686 | 544542 → 574292 | 3200 / 8 |

The cache reuses facts across eight local rules per unchanged function.
The edited application still needs lowering, hashing, validation,
whole-program decisions, packaging and disk I/O. The 10 and 100 helper edits took about 5.7% and 2.4% less time than
the previous cached builds. The 400 helper edit took 1.8% longer.
Small functions are cheap to rescan. The extra storage and lookup work
can outweigh the savings. Exact artifact hits already existed before
this change. Neither the cache nor PGO is enabled by default.

### Application edits

The [project replay](edit_projects.py) copies each application to a private
directory and adds a small unused scalar function. Only its return literal
changes between builds. The experiment measures an isolated edit, with
no changes to the application entry or its dependencies. Each compiler
uses its own persistent cache. Each reported median and range covers
31 alternating trials after three warm-ups, with GNU time peak RSS.
Every pair produced identical Core bytes. One further edit checked the
new cached build against clean output and recorded reuse.

| Project | Previous ms [range] | Current ms [range] | RSS KiB | Rule hits / misses |
| --- | ---: | ---: | ---: | ---: |
| stock-ledger | 18.91 [17.04–25.44] | 18.83 [17.55–25.54] | 15488 → 15872 | 480 / 8 |
| event-replay | 21.60 [20.54–27.23] | 21.87 [20.72–24.82] | 15616 → 15872 | 488 / 8 |
| nbody | 45.71 [43.79–51.47] | 46.87 [44.76–55.24] | 17792 → 18048 | 552 / 8 |
| bigint | 56.40 [55.08–67.07] | 57.12 [55.18–67.34] | 21128 → 21260 | 592 / 8 |
| mini-games | 243.29 [239.23–273.66] | 246.20 [240.54–265.98] | 29612 → 29752 | 1968 / 8 |

The new medians ranged from 0.4% faster to 2.5% slower. Peak RSS rose by
132–384 KiB. The results show reuse without an overall latency improvement
on these edits. The same measurements cannot predict edits that invalidate
signatures, change generated helper order or shift many source spans.

## Example coverage

Training ran against 66 projects using release binaries. The 23 import-free
cases completed and matched source output on both native Core engines.
Profiled builds with and without the optimization cache matched byte for
byte. Only XOR-MLP produced different bytes from the static planner. The
other 43 projects requested imports and were rejected by the training
host. The existing CLI still runs them with the usual permissions. A
separate default-build replay matched the baseline across all 132 hashes
for test and application artifacts.

## Reproduce

Use the [release prerequisites](release.md#reproduction) with the old
binary saved as `$old`. Use an empty directory and run from the repository
root. The harness requires GNU time, Node, Playwright and Chromium.

```sh
cargo build --release --locked -p memobits-cli
probes=$(mktemp -d)
taskset -c 2 python3 benchmarks/optimizer/pgo.py "$old" target/release/mb "$probes"
taskset -c 2 python3 benchmarks/optimizer/edit_projects.py "$old" target/release/mb >"$probes/edits.jsonl"
MB_OPT_PROBES="$probes" taskset -c 2 cargo test --release --locked -p memobits-cli --test optimization_measure -- --nocapture
node benchmarks/optimizer/browser.cjs "$probes"
```

The Linux x86-64 run used rustc 1.99.0, default features, Wasmi 2.0.0,
Wasmtime 38.0.4 and Chromium 161.0.8219.4. Median wall time and peak
process RSS use 11 trials after three warm-ups. Builds include startup,
reading inputs, writing outputs and the timing wrapper. Side order
alternates. All training cases check source, both Core engines and
Component results. Native warm execution excludes startup and result
checks, using 21 trials after three warm-ups. Browser measurements include
result checks and use 11 batches after three warm-ups, each with 4,096
calls or 16 for task-flow. The Python script retains individual build
samples and decision traces beside the probes. The other harnesses emit
individual timing samples and the browser reports SHA-256 digests.
