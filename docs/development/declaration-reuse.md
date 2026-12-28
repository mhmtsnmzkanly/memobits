# Declaration edits and CLI build costs

The reference checkout was `66c81f5c`. Its CLI was built at `77b9fb89`.
The candidate compiler was `099f8cdc`. This comparison continues the
[revision reuse measurements](revision-reuse.md). Both compilers already
reuse syntax across source ID moves. There is no language, ownership rule,
guest ABI, artifact format or host permission change.

## Later compiler sessions

The results below describe the original candidate at `099f8cdc`.
[V4 snapshot regressions](../../crates/memobits-compiler/tests/snapshot/declarations.rs)
also cover public scalar declarations, plain aliases, imports and reexports.
The resolver marks declarations with nonliteral defaults and each actual
expansion site. Both are rechecked, including unreachable uses. Changes
involving generic users or methods, name collisions between type aliases,
module prefixes and built-ins, and ambiguous generated declarations can
require ordinary checking.

[Source relocation](../../crates/memobits-compiler/src/incremental/relocate.rs)
matches ordered module items, resolved declarations, nested syntax and
references. A comment between declarations can move later functions.
One self-contained scalar body may change length at its original start.
The compiler lowers it again and translates only spans contained in proven
unchanged items. Generated helpers, unsafe origin matches and moved
extensions cannot authorize this shortcut. Emission rebuilds trap locations.
See the [repair tests](../../crates/memobits-compiler/tests/snapshot/relocation.rs)
for the one successful revision held during invalid edits. Failed checks
publish fresh errors and discard the compiled artifact.

## What could be reused at 099f8cdc

A [compiler session](../../crates/memobits-compiler/src/incremental.rs)
resolves the current source, including unsaved text. An in-place edit must
preserve the project, target, module inventory, source IDs and paths, imports,
diagnostics, symbol and reference tables, item order and source anchors.
The [declaration plan](../../crates/memobits-analysis/src/lower/reuse/declarations.rs)
recognizes changes to a private scalar computation's parameter or return
types and to scalar fields in a private non-generic record. It requires
stable names, parameter modes, field order, visibility and type spans.
For example, replacing `i32` with `u32` can qualify. An offset shift,
a public API edit or a field reorder takes a broader path.

| Edit | Required work |
| --- | --- |
| Private computation without users | Lower the new definition, check the canonical slot and verify the assembled program. |
| Private record used only by an identity function | Replace the definition in the same slot. The body just moves the entire record. Its type dependency still reaches the verifier. |
| A call or field read depends on the edit | Follow resolved references through functions that can expose the changed type. Recheck producers and consumers, including inferred record construction. A closed scalar signature stops further propagation. |
| A user involves a method, alias, generic parameter or unsupported default | Decline the declaration plan. Run the ordinary checked path. Other independent checks can still hit. |
| A loaded top-level function has a nonliteral parameter default | Decline the plan across this resolution, even for an unrelated default. A negative literal represented as a unary expression counts. |
| The new program fails | Return fresh diagnostics. A failed program supplies no successful revision for the next edit. |

A retained body and a successful verification hit are distinct. The dependent
path rebuilds the declaration environment and rechecks producers of generated
functions and first-use types. It compares ordered paths, slots, types and
signatures, permitting differences only at the authorized declarations.
Structural and ownership verification still check changed dependencies.
An ambiguous anchor, mismatched table or unavailable proof triggers ordinary
checking. `reuse.declaration_edit` marks an accepted plan. Whole-revision,
local body, ordinary body and declaration hits have separate flags.

### Why source references matter

[Regression tests](../../crates/memobits-compiler/tests/snapshot/declarations.rs)
compare warm results against fresh resolution, typed IR or errors, editor
diagnostics and successful emission. Two development builds showed why an
IR call list alone cannot authorize reuse.

* In `fn main()->i32 { return 1; f(-1) as i32 }`, changing the parameter of
  `f` from `i32` to `u32` must fail. The call is checked even though lowering
  omits it. The first prototype accepted the edit. The
  [resolver](../../crates/memobits-resolve/src/names.rs) now visits casts
  and tuple elements for source uses without requesting new modules or
  adding resolver diagnostics. Tests also check shadowing and recovery.
* In `fn take(changed:i32, x:i32 = changed())->i32 { x }`, the default
  can use a top-level `changed` even though the resolver has seen a parameter
  of that name. Changing the function result to `u32` exposed a stale
  success. The type checker evaluates parameter defaults before binding
  parameters. [Call expansion](../../crates/memobits-resolve/src/calls.rs)
  can also copy these expressions after reference collection. Only closed
  literals qualify for the parameter-default exception.

## Costs shared with the CLI

The disk cache continues to check its own compiler fingerprint, graph,
resources, headers, checksums and ordered tables. It does not deserialize a
live declaration plan. Exact hits still resolve current inputs and publish
the requested output and companions.

* [Loan propagation](../../crates/memobits-ownership/src/loans/provenance.rs)
  keeps nonempty facts indexed by the original IR slot. Blocks share
  immutable facts within one function. A growing join detaches the updated
  value. First delivery schedules a block even when the input is empty.
  Subsequent sweeps revisit only pending blocks. All edge arguments read
  the same predecessor, including swaps on self-edges. Transfer collects
  metadata but never reads it. Diagnostic replay uses the converged table.
  Dense liveness boundaries and ordered map operations still cost time.
* [Trap locations](../../crates/memobits-cli/src/compiler.rs) count line
  breaks in source order, then store the result at the original site ID.
  Columns and widths count Unicode scalars. Each location still contains
  its source line, so one long line with many sites can remain expensive.
  Stripped builds skip constructing that section.
* [Cache encoding](../../crates/memobits-cli/src/build_cache/syntax.rs)
  appends the syntax frame directly to the final generation within its
  existing budget. Resolved trees, decoded bodies and staging buffers
  are dropped as their last consumers finish. External artifact publication
  borrows dependency bytes and retains ordering and destination checks.

## How to reproduce

We used Rust 1.99.0 on Ubuntu 24.04 x86-64, a four-vCPU Ryzen 9 9950X
VM, default release features, one build or measurement job at a time.
Use the [release build instructions](revision-reuse.md#reproduction) with
the revisions above and separate output directories `before` and `after`.
For each checkout also run the following with the corresponding `dest`.

```sh
cargo build --locked --release -p memobits-analysis --example ownership_cost
cp target/release/examples/ownership_cost "$dest/"
```

Run the scripts from the candidate checkout. Use Bash, Python 3, GNU time
and a permitted CPU (2 here). The reference already rebinds source IDs.

```sh
out=$(mktemp -d)
taskset -c 2 python3 -B benchmarks/optimizer/edit_matrix.py "$out/matrix" \
  --live "$after/edit_matrix" --reference "$before/edit_matrix" \
  --warmups 4 --repeat 24 --processes 2 --sizes 10 100 300
python3 -B benchmarks/optimizer/dependencies.py "$before/verify_edits" \
  "$after/verify_edits" --protocol replay
taskset -c 2 python3 -B benchmarks/optimizer/dependencies.py "$before/verify_edits" \
  "$after/verify_edits" --protocol timing > "$out/timing.jsonl"
for run in 1 2; do
  taskset -c 2 python3 -B docs/compiler/tools/revision_reuse.py --reference-rebinds \
    "$before/mb" "$after/mb" > "$out/disk$run.csv"
  sides=(before after)
  if [ "$run" = 2 ]; then sides=(after before); fi
  for side in "${sides[@]}"; do
    taskset -c 2 python3 -B docs/compiler/refactor/semantic-ownership.py \
      "${!side}/ownership_cost" --peak-rss > "$out/own-$side-$run"
  done
done
taskset -c 2 python3 -B docs/compiler/tools/revision_reuse.py --reference-rebinds \
  --modes hit --trials 120 "$before/mb" "$after/mb" > "$out/long.csv"
for cmd in ownership analyze; do
  python3 -B docs/compiler/refactor/ownership_parity.py "$before/mb" "$after/mb" --command "$cmd"
done
bash docs/compiler/tools/syntax_matrix.sh "$before/mb" "$after/mb" --renumber
```

[All comparison rows](declaration-measurements.csv) give counts, medians,
nearest-rank p95, ranges, RSS and available counters. The table entries
below are medians before → after. Negative time changes indicate lower
latency. RSS is in KiB and includes the compiler process, not guest pages.
Empty cells indicate unavailable measurements. The 318 groups cover
14,740 observations including both compilers. The two ownership timings
share each child process's peak. The application timings share a peak
across the 31 checks of each child. These are local observations
on shared hardware. They are not latency guarantees.

## Live analysis

The [edit matrix](../../benchmarks/optimizer/edit_matrix.py) alternates
two inputs for each of 16 cases at 10, 100 and 300 named functions.
An untimed oracle compares the session to fresh results on every step.
Each pair of processes uses four warmups and 24 timed checks per side.
The second pair reverses order. Timing includes resolution. Fresh checks
have separate rows. RSS is sampled after each check. The invalid and
repaired halves of the recovery scenario have separate rows.

At 300 functions the final two columns give accepted bodies and structural
hits on the candidate. Whole-revision hits skip both.

| Edit | Check ms | Time change | RSS KiB | Bodies | Structural |
| --- | ---: | ---: | ---: | ---: | ---: |
| signature | 2.792 → 1.027 | -63.2% | 13,220 → 12,616 | 299 | 299 |
| field | 3.216 → 1.290 | -59.9% | 13,456 → 12,980 | 300 | 299 |
| caller | 3.055 → 1.782 | -41.7% | 13,624 → 13,904 | 298 | 298 |
| projection | 3.015 → 1.786 | -40.8% | 13,712 → 13,792 | 298 | 298 |
| fanout | 3.896 → 2.949 | -24.3% | 14,892 → 14,492 | 1 | 1 |
| early | 1.149 → 1.155 | +0.5% | 12,852 → 13,034 | 299 | 299 |
| all | 1.859 → 1.854 | -0.3% | 13,848 → 13,824 | 1 | 1 |
| shift | 4.666 → 4.131 | -11.5% | 14,912 → 14,832 | 0 | 0 |
| generic | 1.719 → 1.588 | -7.6% | 13,654 → 13,636 | 298 | 299 |
| closure | 1.623 → 1.746 | +7.6% | 13,458 → 13,632 | 299 | 300 |
| invalid | 4.813 → 4.578 | -4.9% | 14,640 → 14,466 | 0 | 0 |
| repaired | 4.220 → 3.798 | -10.0% | 14,640 → 14,532 | 0 | 0 |
| exact | 0.537 → 0.539 | +0.5% | 12,090 → 12,002 | 0 | 0 |

The signature and field cases edit a helper without consumers or a record
passed through intact. In `caller`, `h1` casts the result of the changed
`h0` and `main` calls `h1`. In `projection`, a reader projects the changed
field and a second function constructs the record. These two cases require
rechecking two bodies. In `fanout` all helpers consume the change, leaving
only `main` reusable.

### Loaded projects

The [application probe](../../crates/memobits-compiler/examples/verify_edits.rs)
appends one helper to each actual project. These edits isolate unrelated
work. They do not measure a change to a public API used throughout the app.
Six processes per side make three warmups and 31 timed checks each.
RSS is the median of whole-process peaks. Replay also breaks and repairs
the source. The last column gives the candidate's declaration flag.

| Project | Edit | Check ms | Time change | RSS KiB | Flag |
| --- | --- | ---: | ---: | ---: | ---: |
| stock-ledger | signature | 4.165 → 0.942 | -77.4% | 11,648 → 10,880 | 1 |
| stock-ledger | type | 4.184 → 1.000 | -76.1% | 11,584 → 10,880 | 1 |
| stock-ledger | body | 0.909 → 0.913 | +0.5% | 10,816 → 10,880 | 0 |
| event-replay | signature | 4.506 → 0.975 | -78.4% | 11,648 → 11,008 | 1 |
| event-replay | type | 4.452 → 1.020 | -77.1% | 11,648 → 11,008 | 1 |
| event-replay | body | 0.999 → 0.974 | -2.5% | 10,880 → 10,944 | 0 |
| guide | signature | 5.295 → 2.539 | -52.0% | 15,608 → 15,480 | 1 |
| guide | type | 5.066 → 2.439 | -51.9% | 15,604 → 15,476 | 1 |
| guide | body | 2.689 → 2.543 | -5.4% | 15,416 → 15,480 | 0 |

These times describe each scenario separately. The 300-function closure
control rose by 7.6% and the resource control by 4.4%. The Stock Ledger
body-only control rose by about 0.005 ms. At 300 functions the caller's
median RSS rose by 280 KiB even as time fell by 41.7%. Retaining code
still requires matching source dependencies and copying IR.

## Release CLI

The [disk comparison](../compiler/tools/revision_reuse.py) launches a
fresh process on each trial and checks the locator, expected artifact
hit or miss, and byte equality to the original uncached build for that
variant. Each of two runs alternates compilers for four warmups and ten
measured trials per side. Wall times include startup, GNU time and output
publication. RSS is the median of process peaks in the second run. The
`move` case changes the inventory to renumber sources. The `strip` case
alternates stripped and unstripped output. The `edit` case changes an
existing source expression. The `hit` case repeats an identical build.

| Project | Case | Wall ms | Repeat ms | Repeat CPU ms | Repeat RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| reading-parser | edit | 19.77 → 12.96 | 17.94 → 11.70 | 15.58 → 9.54 | 15,680 → 15,360 |
| reading-parser | move | 18.37 → 11.73 | 16.87 → 10.75 | 14.91 → 8.76 | 15,296 → 14,976 |
| reading-parser | strip | 19.68 → 13.67 | 19.17 → 13.10 | 16.58 → 9.92 | 15,232 → 14,656 |
| reading-parser | hit | 8.01 → 8.59 | 6.13 → 6.14 | 4.38 → 4.37 | 10,624 → 10,496 |
| stream-report | edit | 211.51 → 120.96 | 117.64 → 64.59 | 115.12 → 62.67 | 23,676 → 21,370 |
| stream-report | move | 229.97 → 149.67 | 119.61 → 67.24 | 116.99 → 64.74 | 23,860 → 21,630 |
| stream-report | strip | 266.37 → 89.05 | 119.02 → 63.58 | 116.11 → 60.76 | 23,288 → 20,604 |
| stream-report | hit | 10.74 → 10.61 | 13.65 → 13.54 | 9.66 → 9.60 | 12,724 → 12,730 |
| semver-resolver | edit | 163.14 → 39.28 | 170.92 → 40.41 | 168.58 → 38.06 | 41,062 → 20,736 |
| semver-resolver | move | 244.21 → 46.85 | 227.25 → 45.77 | 178.60 → 43.22 | 41,360 → 21,248 |
| semver-resolver | strip | 250.78 → 45.82 | 163.36 → 37.75 | 160.95 → 35.38 | 40,960 → 20,480 |
| semver-resolver | hit | 8.65 → 8.79 | 9.71 → 9.88 | 7.69 → 7.81 | 12,160 → 12,224 |
| batch-summary | edit | 10.62 → 8.72 | 11.12 → 9.24 | 9.24 → 7.28 | 14,912 → 14,848 |
| batch-summary | move | 11.45 → 9.38 | 12.65 → 9.06 | 9.60 → 7.18 | 14,848 → 14,720 |
| batch-summary | strip | 11.15 → 8.88 | 10.88 → 8.79 | 8.82 → 6.91 | 14,720 → 14,528 |
| batch-summary | hit | 5.52 → 5.32 | 5.20 → 5.21 | 3.57 → 3.57 | 10,560 → 10,624 |

The repeat lowered source-edit times by 16.9% to 76.4%. The Semver
Resolver repeat also reduced median peak RSS by about 19.8 MiB. Exact
hits bypass the loan pass and trap emitter. On Reading Parser the first
short run rose by 0.58 ms, the repeat by 0.01 ms.

A separate balanced run measured 120 exact hits per compiler and project.

| Project | Wall ms | CPU ms | Peak RSS KiB |
| --- | ---: | ---: | ---: |
| reading-parser | 6.372 → 6.271 | 4.497 → 4.440 | 10,496 → 10,496 |
| stream-report | 12.262 → 11.663 | 9.767 → 9.581 | 12,664 → 12,668 |
| semver-resolver | 8.521 → 8.472 | 6.815 → 6.798 | 12,160 → 12,288 |
| batch-summary | 5.162 → 5.146 | 3.493 → 3.515 | 10,496 → 10,496 |

Exact-hit median wall time fell by 0.3% to 4.9% across these four long
runs. Reading Parser p95 rose from 19.84 to 22.00 ms and Batch Summary
median CPU time rose from 3.493 to 3.515 ms. Semver Resolver needed 128 KiB
more median peak RSS on exact hits. Small hits still pay for loading,
resolution and file publication. The reproducible gains in this comparison
are on edits, moves and output switches. The short and long runs do not
justify a universal exact-hit speedup claim.

## Ownership cost in isolation

The [ownership probe](../../crates/memobits-analysis/examples/ownership_cost.rs)
times loan checking and combined ownership checking on an already lowered
program. The branch fixture creates owned strings, moves them and reads
them conditionally. The control uses independent scalar helpers. Each side
uses two processes per size with reversed order on the second pass, three
warmups and 12 measurements per process. The process peak includes loading,
lowering and both checks. The two timing columns are separate calls.

| Shape | Count | Loan ms | Combined ms | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| ownership | 10 | 0.377 → 0.065 | 0.382 → 0.069 | 7,296 → 6,912 |
| ownership | 30 | 2.820 → 0.306 | 2.890 → 0.320 | 11,008 → 7,296 |
| ownership | 100 | 38.442 → 2.258 | 38.942 → 2.342 | 50,106 → 9,768 |
| functions | 10 | 0.013 → 0.010 | 0.014 → 0.011 | 6,720 → 6,720 |
| functions | 30 | 0.037 → 0.029 | 0.039 → 0.031 | 6,912 → 6,912 |
| functions | 100 | 0.122 → 0.093 | 0.133 → 0.099 | 7,360 → 7,360 |

A separate Linux CPU sampling run over 18 Semver Resolver builds
(initial fill and alternating edits) attributed about 15% of the old
samples to cloning vectors of provenance and 14% to propagation itself.
After the change, allocation, availability and liveness still showed up.
These are sampling observations. The CLI timings measure all changes
together. The isolated ownership timings exclude CLI work.

## Verification

* The 28 snapshot tests passed in debug with a symlinked temporary path
  and in release. The matrix compared both tools with fresh results for
  28 revisions per case and size. The project replay covered 36 revisions
  per case per tool, including failure and recovery.
* [Example equivalence](../compiler/tools/equivalence.sh) matched all
  outputs and 748 status files across 68 projects. All project commands
  succeeded, including repeated test builds. Both compilers rejected the
  same 63 standalone analysis inputs and 63 standalone ownership inputs
  when the harness ran single files outside their project context. All 136 normal and test Wasm hashes
  agreed.
* [CLI fixture parity](../compiler/refactor/ownership_parity.py) compared
  status and both streams on 547 inputs per command. Ownership accepted
  181 and rejected 366. Analysis accepted 199 and rejected 348.
* Reference CLI SHA-256
  `becf8555695b29a703469d23c3ee59960fac047fb0bd63ace5b4bb57b6476207`.
  Candidate CLI SHA-256
  `df7909e1237ea421bda38601b1d3817a72c90d0b69d7115a1504389bc0a1534c`.
* On Linux, `cargo test --locked --workspace --no-fail-fast` passed
  3,028 tests. The CLI and runner with `--no-default-features` passed
  1,667 tests. These suites overlap. In each profile the one ignored
  extended fixed-memory workload passed separately with one test thread.
  See the [verification commands](../compiler/verification.md#local-and-ci-checks).
  Formatting, workspace check, strict all-target Clippy and the editor
  timing Clippy build passed. All 432 guide checks passed. Two independent
  guide test builds matched the reference digest.
* Seven diagnostic snapshots matched, including three repairs.
  The [cache matrix](../compiler/tools/syntax_matrix.sh) matched 408 Wasm
  files and JSON locators and 136 WIT companions against uncached output.
  Rebuilding a Component with moved source IDs reused checked bodies in
  66 of 68 projects. `generics-operators` and `markdown` rebuilt without
  that hit.
* The [portable matrix](../compiler/tools/v3-matrix.sh) exercised five
  programs from source, in Wasmi, Wasmtime, Component and Chromium page
  and Worker contexts. All five Core digests matched between debug and
  release. The [host matrix](../compiler/tools/host-matrix.sh) completed
  57 commands. The [compatibility checks](../../benchmarks/development/verify/README.md)
  passed with Chromium 161.0.8219.4 on the default and light builds
  (28 and 21 checks respectively). Debug and release smoke tests
  passed in both profiles. These are local results. No remote CI,
  other operating systems or physical devices were tested.
