# Incremental function verification

Release CLI and in-memory compiler measurements on Linux, comparing
`f3825593` → `113ca8f6`. The candidate shares one address-taken target
list per validation and reuses [function checks](../../docs/compiler/optimization-planner.md#verification-between-passes).
These measurements include both changes. They do not isolate their relative cost.

## Editor revisions and manual passes

The [editor probe](../../crates/memobits-compiler/examples/verify_edits.rs)
appends a private helper to an in-memory override, changes its two-digit
literal and times `Session::check`. Two revisions per process are compared
with fresh analysis outside the timer. The reused column counts ownership
hits on both sides. Structural reuse is tracked separately in the new
session API. The manual CLI run requests all five passes even when there
is little to rewrite. It exercises verification after every pass.

Medians from 11 processes per side, alternating order after three warm-ups.
Each editor process contributes 31 timed edits after three initial checks.
RSS is peak resident memory for the entire process in KiB, including fresh
checks in the editor probe. It does not measure the guest heap.

| Project | Reused | Editor µs | Editor RSS | Five passes ms | CLI RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock Ledger | 60/61 | 1499 → 1180 | 11008 → 11136 | 39.22 → 21.67 | 15616 → 16000 |
| Event Replay | 61/62 | 1532 → 1191 | 11264 → 11392 | 22.47 → 20.92 | 15616 → 16000 |
| N-body | 69/70 | 3398 → 2649 | 15176 → 15176 | 167.87 → 70.53 | 18776 → 19072 |
| Bigint | 74/75 | 4260 → 3118 | 18816 → 18844 | 181.52 → 93.76 | 22284 → 22540 |
| Mini Games | 246/247 | 23128 → 13541 | 37084 → 37096 | 801.18 → 367.14 | 33596 → 33856 |
| XOR-MLP | 29/30 | 995 → 838 | 10240 → 10496 | 21.93 → 15.50 | 15360 → 15616 |
| Guide | 99/100 | 3102 → 2680 | 17396 → 17524 | 29.62 → 23.77 | 17288 → 17544 |

The editor holds global summaries alongside one checked program. In the
optimizer the immutable input is borrowed and a separate candidate is still
needed for rewrites. The full backend gate remains independent. The measured
gains apply to same-width local edits and repeated passes. Edits that shift
spans or change global dependencies can invalidate most or all proofs.

## Automatic planner

The initial 11-sample run had large wall-time outliers. For example,
Mini Games rose from 267.23 to 323.52 ms and XOR-MLP fell from 36.91 to
14.03 ms. Both sides selected identical rules. Only the guide applied an
IR rewrite in this set. These workloads primarily exercise the shared
target scan on the automatic path.

A separate 31-sample comparison per side included child CPU time. The
initial Mini Games regression did not repeat. XOR-MLP was slightly slower
in this run. Small differences close to one percent are inconclusive.

| Project | Wall ms | CPU ms | Peak RSS KiB |
| --- | ---: | ---: | ---: |
| Stock Ledger | 19.14 → 18.84 | 18.00 → 17.70 | 15744 → 15872 |
| Event Replay | 21.36 → 21.06 | 20.23 → 20.13 | 15872 → 15872 |
| N-body | 46.53 → 45.68 | 44.89 → 43.95 | 17920 → 18048 |
| Bigint | 56.42 → 55.76 | 54.77 → 53.89 | 21004 → 21132 |
| Mini Games | 252.17 → 238.77 | 245.73 → 234.85 | 29244 → 29244 |
| XOR-MLP | 12.62 → 12.73 | 11.61 → 11.70 | 15232 → 15360 |
| Guide | 29.32 → 26.78 | 28.17 → 24.69 | 17416 → 17416 |

Across the [equivalence corpus](../../docs/compiler/tools/equivalence.sh),
all captured outputs and 132 application and test Wasm hashes matched.
[Optimized Core comparison](projects.py) also found byte-identical output
for all 66 projects. No guest execution speedup is expected from these
compiler-only changes.

## Reproduction

Build each revision separately with the same toolchain. Copy the editor
probe source into the baseline checkout at the same example path for
measurement. Save each pair of binaries outside the build directory before
switching revisions. From the repository root, with the four shell variables
set to the respective executable paths, run the [driver](verification.py).

```sh
cargo build --locked --release -p memobits-cli
cargo build --locked --release -p memobits-compiler --example verify_edits
python3 benchmarks/optimizer/verification.py "$old_mb" "$new_mb" "$old_editor" "$new_editor"
python3 benchmarks/optimizer/verification.py "$old_mb" "$new_mb"
python3 benchmarks/optimizer/verification.py "$old_mb" "$new_mb" --repeat
```

The first command pair produces `target/release/mb` and
`target/release/examples/verify_edits`. For the recorded run the editor
source was linked with `rustc -O` against the release CLI's existing
compiler, project and resolver libraries on each side. The driver asserts
byte equality for every paired Core build and compares automatic decision
traces in the first run. The final run measures child CPU time including
the GNU time wrapper, in addition to wall time and peak RSS.
