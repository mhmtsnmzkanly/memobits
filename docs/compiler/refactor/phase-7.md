# Phase 7 editor and compiler

Baseline `3488484b`, compiler `f416eb60`, editor `67a74f80`. No language,
host, Wasm ABI or pass selection changes.

## Scope and correctness

* [Document revisions](../../language/lsp.md#revision-lifetime) share
  immutable text, lazily computed syntax, tokens and local indexes with
  in-flight requests. Bulk publication retains only syntax diagnostics for
  unopened files. Navigation can populate more state on demand. Live requests
  can keep old revisions alive. A cache miss can still parse an entire file.
* Each publication reloads root projects and compares closed files by bytes.
  Root discovery and semantic checks share the loaded project. Open edits win
  over disk, including unsaved repairs to dependency exports. Rebuild the
  graph, external artifacts, source IDs, resource checks and semantic facts
  for the current inputs. No result is reused across target or feature
  configurations. Application diagnostics and test-aware navigation keep
  their separate resolution paths. Large workspaces still pay for disk reads
  and discovery, and disk changes need an editor event.
* [ValidatedProgram](../typed-ir.md#verification-boundaries) lets the Wasm
  gate hand structural evidence directly to ownership for the same borrow.
  A compile-fail test prevents mutation while the view is in use. Raw callers
  retain their original diagnostics. Transformations still revalidate.
* The emitter borrows a program if no function representation needs erasure.
  It still scans type positions and constructs empty call tables. Nested
  function payloads take the private copy path. Both paths run the debug
  verifier. The compiler timings measure both changes together.
* Independent review identified stale closed sources, accepted edits being
  overwritten without a preceding open and missing sibling modules after
  unsaved export repair. Regression tests compare two-root publications to
  fresh servers through resource removal, helper signature change and
  recovery. They also check clearing removed files, same-version saves,
  retained concurrent snapshots and stale edits. See the [unit tests](../../../crates/memobits-cli/src/lsp.rs)
  and [stdio tests](../../../crates/memobits-cli/tests/lsp.rs).

## Editor measurements

Release binaries on Linux x86-64, Ryzen 9 9950X, CPU 2, Cargo 1.99.0.
[Samples](phase-7-samples.jsonl) label baseline and candidate as
`old` and `new`. Suffix 2 marks the second run. The default build ran
in old, new, new, old order. Cells give median / p95 in milliseconds.

| Request | Baseline | Candidate |
| --- | ---: | ---: |
| Local definition, 100 functions | 0.592 / 0.773 | 0.068 / 0.084 |
| Local definition, 300 functions | 1.697 / 2.500 | 0.067 / 0.106 |
| Open, 100 functions | 2.305 / 2.504 | 2.144 / 2.293 |
| Full edit, 100 functions | 1.332 / 1.729 | 1.336 / 1.540 |
| Ranged edit, 100 functions | 1.366 / 1.513 | 1.324 / 1.441 |
| Open, 10 ownership blocks | 2.028 / 2.387 | 1.850 / 1.945 |
| Full edit, 10 ownership blocks | 1.219 / 1.307 | 1.163 / 2.182 |
| Full edit, 100 ownership blocks | 73.169 / 76.227 | 73.250 / 76.409 |

Definitions check the returned location on every request, 200 samples
per version after three warmups per session. Opens use 20 fresh sessions,
edits use 60 updates after opening. These include initial edit costs.
The small ownership case has a worse full-edit tail. Repeated lookup
improved most. Ownership-heavy edits still spend time in fresh analysis.

The separate `editor-timings` build measures handler time, excluding queue
wait. It replays 100 edits after ten warmups per cell, checks stale edits,
syntax, type and ownership recovery and cancellation. The additional twelve
files each contain twenty functions.

| Files and burst size | Baseline | Candidate | Parses per publication |
| --- | ---: | ---: | ---: |
| 1, serial | 1.267 / 1.348 | 1.270 / 1.334 | 2 → 2 |
| 1, ten | 1.289 / 1.494 | 1.293 / 1.487 | 2 → 2 |
| 13, serial | 1.830 / 2.678 | 1.540 / 1.596 | 14 → 2 |
| 13, ten | 2.036 / 2.352 | 1.577 / 1.879 | 14 → 2 |

GNU time reported 14,848 KiB peak RSS for all four Python-driven
profiles. This includes harness overhead and cannot isolate retained
server memory.

The ten-function open regressed from 0.789 to 1.005 ms. A reversed-order
control (`control`, 80 opens each) confirmed 0.680 / 0.851 → 0.787 / 1.003 ms.
The corresponding control edit median rose from 0.371 to 0.396 ms. The
first implementation repeated project loading on every publication.
Sharing root loads and skipping dependency discovery for roots without
dependencies reduced that work. The remaining inventory refresh checks
disk changes even on tiny projects. These measurements do not isolate
every source of the cold-start difference. Retain the correctness check.

## Compilation

The initial `cost` series and reverse-order `recheck` each use ten
measured builds after three warmups per invocation. Both show scheduling
outliers, including a Guide check above two seconds. Basics Core medians
changed direction between series (6.772 → 6.106 and 5.987 → 6.406 ms).
For short builds the following control alternates the two CLIs on each
pair and reverses the order on alternate trials. It measures 40 pairs per
project after four warmup pairs, checks identical Core bytes, and records
child CPU time separately. Heap totals are glibc memusage cumulative bytes
from separate runs, median of three. They do not measure peak live storage.

| Core build | Wall median / p95 ms before | After | CPU median ms | Heap bytes |
| --- | ---: | ---: | ---: | ---: |
| Basics | 5.564 / 6.129 | 5.414 / 5.952 | 4.034 → 3.904 | 2,107,498 → 2,019,570 |
| CSV | 12.365 / 13.076 | 12.158 / 13.512 | 10.760 → 10.568 | 22,959,703 → 22,750,607 |
| Guide | 20.773 / 24.321 | 19.835 / 27.218 | 18.721 → 17.919 | 23,217,581 → 22,631,927 |

The allocation reduction is consistent. Wall-clock gains are modest and
CSV and Guide have worse p95. No general Component speedup is established.

## Reproduction

Build the CLI at each revision with
`cargo build --release --locked -p memobits-cli --bin mb`. Save both
absolute paths as `old` and `new`. Repeat with `--features editor-timings`
to produce `old_profile` and `new_profile`. Use the same checkout for all
measurements and an empty scratch directory in `work`. The equivalence
script reserves `target/equivalence-work`. Choose an available CPU.

```bash
p=docs/compiler/refactor
for tool in "$old_profile" "$new_profile"; do
  for count in 0 12; do
    /usr/bin/time -f '%M' taskset -c 2 python3 docs/compiler/tools/editor_profile.py "$tool" "$count"
  done
done
for tool in "$old" "$new" "$new" "$old"; do
  taskset -c 2 python3 "$p/semantic-latency.py" "$tool" --sizes 100 300 --definitions 100
  taskset -c 2 python3 "$p/semantic-latency.py" "$tool" --sizes 10 100 300 --opens 10 --edits 30
  taskset -c 2 python3 "$p/semantic-latency.py" "$tool" --sizes 10 100 --opens 3 --edits 30 --ranged
  taskset -c 2 python3 "$p/compiler_cost.py" "$tool"
done
for tool in "$new" "$old" "$old" "$new"; do
  taskset -c 2 python3 "$p/semantic-latency.py" "$tool" --sizes 10 --opens 40 --edits 15
  taskset -c 2 python3 "$p/compiler_cost.py" "$tool"
done
taskset -c 2 python3 "$p/paired-build.py" "$old" "$new"
python3 "$p/semantic-latency.py" "$old" --compare-diagnostics "$new"
python3 "$p/ownership_parity.py" "$old" "$new"
python3 "$p/ownership_parity.py" "$old" "$new" --command analyze
MBBIN="$old" bash docs/compiler/tools/equivalence.sh "$work/before"
MBBIN="$new" bash docs/compiler/tools/equivalence.sh "$work/after"
diff -rq "$work/before" "$work/after"
```

## Verification

All 66 example projects matched across 726 commands and 132 normal and
test Wasm hashes. Repeated test builds matched. The 122 nonzero exits are
61 standalone analysis and 61 standalone ownership checks on project
files, identical on both versions. All project commands succeeded.
For 547 CLI fixtures the ownership split was 181 accepted and 366 rejected.
Analysis accepted 199 and rejected 348. Output and status matched for all.
Seven LSP snapshots including three repairs had identical diagnostics.

Linux local verification passed formatting, locked workspace check,
all-target Clippy and 2,812 workspace tests in 546.137 seconds including
build time. CLI and runner without default features passed 1,576 tests.
Each configuration also passed the separately selected extended fixed-memory
case and CLI smoke with 412 guide tests. Existing warnings remain for the
loan checker argument count and an unused mutable test binding in the
reduced configuration.

Cross-host verification, five Node command-buffer tests, four builder tests,
Chromium page and isolated Worker checks, Firefox and WebKit smoke, web
services, platform regressions, notification cleanup, 100 MiB streams,
GPU, media and hardware diagnostics passed. These checks used browser
test environments. Physical device behavior was not tested.
