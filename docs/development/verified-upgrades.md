# Incremental edits, record defaults and upgrade fixtures

For the subsequent compiler changes and the repeat with both starting
orders, see [signature edits](signature-edits.md). The timings below
describe the earlier pair of releases.

The reference checkout is `09076378`. Its release executables identify
themselves as `6103c267`. The intervening change recorded measurements.
The candidate is `1294751a`. Both have version 0.1.0. Compare the
[previous review](v4-v12.md) and [beta checklist](beta.md) for scope.
The compiler still uses the existing package, entry and artifact formats.

## Two edits in one revision

An editor can apply multiple replacements before requesting diagnostics.
For example, changing 41 to 100 in one helper and 41 to 1000 in another
moves both the second helper and later declarations. The previous proof
could reconstruct only one changed body starting at its original offset.

The [session](../../crates/memobits-compiler/README.md#function-body-reuse)
now lowers each eligible replacement independently. It checks the header
relative to the item's start, including the start of the body. The old
body ranges are excluded from the translation table. An unrelated span
pointing into a replaced body makes this shortcut ineligible.
A single replacement only needs a linear search for one unique span.
A second replacement triggers indexing of all function spans, with
ambiguous entries marked unusable. The compiler checks resolved references,
moves the rest of the program and reruns
structural and ownership verification. The [IR walk](../../crates/memobits-ir/src/program.rs)
uses the enclosing function's verified translation for its locals,
instructions, terminators and operands. Foreign positions require their
own proof. A change to trap locations invalidates the previous emission.

A signature edit may change the declaration environment. The broader path
checks declarations and dependent callers again. It can retain a closed
scalar body even when that body's offset or function index changes. It
requires unique anchors, the same package, module and path, the same
signature, matching source bytes for a moved item and matching resolved
syntax after translation. A moved independent copy cannot contain a
foreign operand. Empty extents, offsets outside the original function and
unresolved
moves disqualify that copy. A speculative failure never supplies a user
diagnostic. An eligible isolated edit that fails lowering goes straight to
ordinary error recovery.

The [snapshot tests](../../crates/memobits-compiler/tests/snapshot/relocation.rs)
cover displacements that cancel, a removed trap, a changed signature, an
inserted declaration, foreign operands, failed edits, recovery and comparison
of emitted data against fresh results. A hit means a body avoided type
checking and lowering. It does not imply a raw parse hit, an ownership hit
or reuse of a prior Wasm artifact.

## Omitted record arguments

The direct call below used to fail with TE017 at the default expression.

```text
type Size { n: i32 }
fn width(size: Size = Size { n: 42 }) -> i32 { size.n }
fn main() -> i32 { width() }
```

The declaration checker treated the literal as a temporary without an
owned destination. Copying the raw expression to another module could
also resolve names against the caller. A [private initializer](../../crates/memobits-resolve/src/field_defaults.rs)
constructs a fresh value of the parameter type in the declaring module.
Only a missing argument calls it. Passing `width(size: Size { n: 7 })`
skips the initializer and returns 7. Invalid defaults still fail checking,
even when a caller supplies a value. The helper has no source-spellable
name or public export. The change covers owned non-generic record literals
on non-generic direct functions. Use explicit values for generic cases,
borrows and shares. Calls through a function value remain positional.

The [guide](../../examples/guide/src/functions.mb) demonstrates an omitted
argument with a defaulted field. The [CLI checks](../../crates/memobits-cli/tests/record_parameter_defaults.rs)
exercise aliases, re-exports, conflicting helper names, fresh owned Lists,
skipped initialization and invalid access. The [revision check](../../crates/memobits-compiler/tests/snapshot/record_defaults.rs)
edits a private expression, breaks its type and compares repaired programs
and trap spans with a fresh compiler.

The [packet application](../../benchmarks/development/record-defaults/README.md)
consumes two batches per round for 2,048 rounds. A 30-byte budget accepts
24 bytes from the declaration's batch and 18 from the explicit override.
Both payload lists must be released to keep running on one fixed heap page.

## Upgrade checks

The [frozen examples](../../benchmarks/development/contracts/README.md)
check a small set of proposed stable operations independently of generated
starter projects. They run on the two binaries extracted from each ZIP,
including a check that the tools report matching build identities. Keep the
same fixture directory when comparing installations. The suite also checks
refusal, including an unknown engine, a missing console grant and a light
installation asked to run a Component.

The [compatibility rehearsal](../../benchmarks/development/verify/README.md#rehearsing-an-older-guide)
accepts an explicit archived guide for a previous compiler. This matters
when a new example exercises an operation that used to fail. With the
earlier writer, use its original 432 tests for the upgrade direction.
The candidate tests the current 433-test guide in the ordinary and rollback
runs. Each writer runs its own source tests, checks its README and reports
its staged guide digest. Other sources stay the same. The opposite runtime
executes the built application or checks the expected Component refusal on
light. This does not imply the old compiler accepts the new source.

## Release measurements on Linux x86-64

The host ran Ubuntu 24.04.5 and Rust 1.99.0. Timings use a shared machine
with one pinned logical CPU for compiler probes. The reference and
candidate default CLI SHA-256 values were
`e4e7659179b122c3dd1877be33014475351150ceacdd21ce5d3d11b378f6a7da`
and `25ddfe8ab8f1fce0674890d77ea6095e61f0b30319b582d2bdc9cb98f2ea172c`.
The corresponding release `edit_matrix` digests were
`c32b450ec262cd58901b326e2e93fc54b2a59f100acc5a762c7aad041a4278cf`
and `4de8b851328eef7ad70d0eca9fd75e33ea274c2485d995db95ff39552d839049`.

### Editing a live project

Each tool ran four processes per case with five warm-ups and 64 measured
edits each. The order reversed between processes. The table shows pooled
median wall time per edit, excluding project generation and the independent
comparison with a fresh compiler. The [full table](upgrade-edits.csv)
includes nearest-rank p95, medians for resident memory sampled after each
check and reuse counters. Invalid edits and repairs alternate, giving 128
observations of each. RSS includes the entire process.

| Edit | Functions | Earlier ms | Candidate ms | Change | Earlier → candidate bodies reused |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two changed widths | 10 | 0.131 | 0.096 | −26.6% | 0 → 8 |
| Two changed widths | 100 | 1.070 | 0.664 | −37.9% | 0 → 98 |
| Two changed widths | 300 | 4.020 | 2.352 | −41.5% | 0 → 298 |
| One changed width | 300 | 2.397 | 2.313 | −3.5% | 299 → 299 |
| Public edit | 300 | 1.698 | 1.693 | −0.3% | 298 → 298 |
| Invalid edit | 300 | 4.505 | 3.716 | −17.5% | 0 → 0 |
| Repair | 300 | 0.931 | 0.892 | −4.2% | 0 → 0 |

The two-edit case at 300 functions reduced median RSS from 14,064 to
12,930 KiB. Smaller sessions can cost more. At ten functions the same
case grew from 8,228 to 8,290 KiB. An intermediate implementation built
a hash table even for one changed function. Single-edit regressions in
that run prompted the lazy lookup above. With the change, the ten-function
single edit took 82.72 µs against 82.21 µs.

### Large pricing modules

The synthetic 100,000-line module contains 10,000 functions with arithmetic
and branches. The two processes for each side ran in candidate, reference,
reference, candidate order. The initial check was excluded, leaving
24 edits per tool or 12 of each kind for the alternating error and repair.
The signature case widens the first pricing rule's result and updates its
caller. The two-width edit changes two separate rules.

| Edit | Earlier → candidate median ms | Earlier → candidate p95 ms | Earlier → candidate median RSS KiB |
| --- | ---: | ---: | ---: |
| Two widths | 558.58 → 290.97 | 883.95 → 388.21 | 389,132 → 304,224 |
| Signature and caller | 442.62 → 504.41 | 529.71 → 551.09 | 388,984 → 341,864 |
| Invalid | 438.36 → 461.82 | 550.41 → 657.91 | 423,080 → 423,296 |
| Repair | 181.13 → 173.57 | 200.32 → 260.61 | 423,080 → 423,296 |

Both successful change scenarios went from zero retained bodies to 9,998.
The two-width edit saved 47.9% of median time. The signature edit saved
46 MiB of resident memory but took 14.0% longer. The independent path
compares two resolved trees, translates the copied syntax and IR and
checks the new declaration environment. Reuse counts alone give no time
guarantee. Invalid edits cost 5.4% more in this series. Repairs improved
at the median but their slowest samples also took longer.

### Sensitivity to run order

A [longer repeat](upgrade-repeats.csv) used six processes of 96 edits
per tool after eight warm-ups for the single-width and public cases.
Across the three sizes their time changes ranged from −2.9% to +3.1%.
The 100,000-line repeat kept the previous tool order with 17 checks per
process. It recorded time increases of 29.2% for the signature, 49.0%
for invalid input and 39.9% for repair.

The [interleaved run](upgrade-interleaved.csv) placed the two binaries
next to one another within each scenario. It used four pairs of seven
checks, dropping the first check in each process. The signature result
went from 438 to 428 ms, invalid input from 492 to 489 ms and repair from
172 to 171 ms. Two changed widths still improved from 466 to 280 ms
(−39.8%). The signature edit used 342,622 KiB against 389,052 KiB.
This supports a consistent reduction in live memory for the signature
case. Elapsed time for that case and recovery depends heavily on the run.
The longer run's regressions are unresolved. The two-edit gain held across
both timing orders.

### Half a million lines

The [individual checks](upgrade-scale.csv) include the first check and one
edit and undo per tool. They are scale probes. Each case ran a separate
comparison with a fresh compiler under the same 2,500 MiB address-space
limit. The sampled RSS is the compiler's current resident set after a
check. The peak column records the maximum reported by GNU time across
the combined comparison and live run for that case.

For two changed widths the change took 2.823 → 1.697 seconds and the
undo 2.443 → 1.397 seconds. The change reduced post-check RSS from
1,796,768 to 1,544,476 KiB. For the signature and caller the change took
2.949 → 2.407 seconds and the undo 2.255 → 2.781 seconds. Its peak rose
from 1,893,384 to 1,966,456 KiB despite a smaller live set. In both cases
the candidate retained 49,998 of 50,000 bodies. The recovery case still recorded a
single error and accepted the repair. Its peak went from 2,461,984 to 2,428,336 KiB.
Recovery had the largest peak of the five cases in each tool. These figures do not establish a
general memory bound.

The prefix-only change looked slower at 1.832 → 2.961 seconds. Its first
check, before the edit, was already 2.700 → 5.232 seconds. This single
sample cannot separate host variability from compiler cost. Both tools
moved all 50,000 functions. The in-place digit change kept 49,999 on each
side and took 1.525 → 1.457 seconds.

### Cost of the default argument

The unstripped packet application returned 42 from source, Wasmi,
Wasmtime, Component, Chromium 161.0.8219.4 and its Worker. The shared
Core SHA-256 was
`21327d7e59c4842d258c9b6ec4745bc4f4bcf37b8daf6110e32eb1ec78902204`.
The Component has separate packaging. All three guest tests passed.

For the cost comparison, both compilers produced identical stripped
Core bytes for an explicit equivalent argument. The second column below
uses that form. The last column lets the new compiler supply the default.
The measurement harness adds a memory export only to its own trusted
copies. Native measurements use three warm-ups and ten timed calls on
a single instance per variant with a separate metered instance for fuel.
The browser alternates both copies, discards three batches and reports the
median per call over eleven batches of four. One call runs 2,048 rounds.

| Measurement | Explicit | Omitted |
| --- | ---: | ---: |
| Stripped bytes | 2,676 | 2,796 |
| Static instructions | 1,264 | 1,317 |
| Initial and final linear memory, pages | 18 | 18 |
| Wasmi first-call fuel | 6,256,763 | 6,362,002 |
| Wasmtime first-call fuel | 4,753,508 | 4,857,956 |
| Wasmi release median, µs | 1,669 | 1,738 |
| Wasmtime release median, µs | 525 | 558 |
| Chromium page median, µs | 175 | 175 |
| Chromium Worker median, µs | 175 | 175 |

The omitted form saves caller code and preserves private name resolution.
It adds 120 stripped bytes, 53 static instructions and about 4.1% and
6.3% to the two native medians in this probe. Browser timer resolution
limits the comparison. Only one of the 18 total pages is the fixed heap.
There is no memory growth instruction. Repeated successful calls under
this limit demonstrate storage reuse in this workload. They cannot rule
out every possible leak.

## Local acceptance

Formatting, workspace check, strict Clippy for all targets and the CLI
editor timing feature passed. The workspace run passed 3,061 tests.
The 48 snapshot tests passed in release and again with a symlink in the
debug temporary path. Two independent guide test builds produced the same
bytes and output with 433 passes each. The SHA-256 of the test artifact was
`aba8ac3f6058f9bb14707e91653fec2fbb836dbdb07051259410baa489e139a9`.

The [portable matrix](../compiler/tools/v3-matrix.sh) covered Cargo Index,
Stream Report, V3 cases, JSON and codec pressure, projection, ring reserve
and record defaults. The [ownership matrix](../compiler/tools/owner-matrix.sh)
passed. The stock UI used matching page and Worker bytes. The compiler
rejected invalid typed request calls. Browser checks
covered deadlines, abort, termination, invalid modules
and task groups. The extracted default ZIP passed 28 installation checks
including the Chromium page and Worker inventory cases.

The frozen behavior suite passed on the reference tools and the two
extracted candidate profiles. Changing the answer from 42 to 35 in a
disposable copy produced the expected failing comparison. Supplying an
archived guide without a previous tool pair failed option validation.

The light CLI and runtime passed 1,678 tests. In both profiles the two
ignored workloads, the extended fixed-memory workload and trusted scalar
comparison, passed when explicitly selected. The Rust measurement
harness can use both engines through development dependencies. An installed
light runtime still only executes Wasmi Core artifacts.

The default installation rehearsal passed 22 local checks plus 10 checks
in each cross-version direction. Light passed 15 plus 9 each way. In both
profiles the upgrade guide came from the earlier tree and passed 432
tests. The current and rollback guides had the same digest and passed
433 tests on the candidate writer. A mismatch in the expected test count
remains a failure.

On the same 68 archived project sources, the two releases produced
identical output, diagnostics, exit codes and all 136 application and
test Wasm hashes. All project checks and repeated test builds passed.
The separate single-file `analyze` and `ownership` commands each accepted
five entries and rejected 63 on both sides. These commands lack project
context, for example the imports in the guide entry require resolution.
The current guide was tested separately because the earlier compiler
rejects its new default-argument test.

The syntax cache checks passed 408 comparisons on the archived examples
and 408 on the current tree, including reassigned source IDs, actual
rebuilds and cache hits. On 547 fixtures, analysis agreed on 199 accepted
and 348 rejected inputs. Ownership agreed on 181 accepted and 366 rejected
inputs, including exact diagnostics. Replaying body, signature and type
edits in Stock Ledger, Event Replay and the earlier guide passed 648
revision checks across both tools. Debug and release smoke checks passed
in each profile. The guide also matched the documented output in source,
Wasmi and Wasmtime.

The [host matrix](../compiler/tools/host-matrix.sh) initially failed its
builder suite with PE003 because the copied executable was missing the
Web SDK. The [CLI lookup](../../crates/memobits-cli/src/web_project.rs)
only permits the checkout SDK for a binary in its original Cargo target
directory. After
checking the default ZIP digest, we extracted it, compared both binaries
byte for byte with the measured tools and added the matching test-only
`examples/web_descriptor` helper. All 57 commands passed in that installation,
including the seven builder tests, isolated Workers, embedded files, streams,
GPU, media and virtual hardware diagnostics. The SDK lookup and isolation
rules stayed in force.

### Remaining limits

These are local Linux checks on an untagged compiler. Cross-version runs
covered the two named revisions. The frozen examples sample proposed
stable operations. They do not grant 1.x compatibility, fix a public ABI
or certify other tool pairs. Windows, macOS, other browsers and physical
peripherals require target-specific checks. No publication, CI run or
deployment is part of this comparison. The default optimizer, host grants,
artifact formats and collection choices are unchanged.

## Reproducing the comparison

Use the [release build commands](v4-v12.md#reproducing-the-measurements)
to build the tools at `6103c267` and `1294751a`. This reproduces the
recorded build identities. The source fixtures for the reference come
from `09076378`, a successor with the same compiler code as `6103c267`.
Keep the binaries in separate absolute directories `before` and `after`
and save the executables before running Cargo tests. Use the scripts from the candidate
for both sides. Run the following commands one at a time on Linux with a
free CPU for the timing probes. This run used CPU 2.

### Editor checks

The [matrix](../../benchmarks/optimizer/edit_matrix.py) keeps its historical
defaults. Select `multi` explicitly for the new case. The
[source probe](../../benchmarks/optimizer/source_scale.py) limits each
compiler process to 2,500 MiB of virtual address space. The equality check
uses a separate process. Keep that check before using `--live-only` to
measure a longer series.

```sh
out=$(mktemp -d)
ulimit -c 0
taskset -c 2 python3 -B benchmarks/optimizer/edit_matrix.py "$out/edits" \
  --live "$after/edit_matrix" --reference "$before/edit_matrix" \
  --sizes 10 100 300 --cases shift multi public recovery \
  --warmups 5 --repeat 64 --processes 4
taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py \
  "$before/edit_matrix" "$after/edit_matrix" --lines 100000 \
  --rounds 3 --cases multi dependency recovery
for side in after before before after
do
  taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py \
    "$before/edit_matrix" "$after/edit_matrix" --lines 100000 \
    --sides "$side" --rounds 13 --live-only --cases multi dependency recovery
done
taskset -c 2 python3 -B benchmarks/optimizer/edit_matrix.py "$out/control" \
  --live "$after/edit_matrix" --reference "$before/edit_matrix" \
  --sizes 10 100 300 --cases shift public --warmups 8 --repeat 96 --processes 6
for side in after before before after
do
  taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py \
    "$before/edit_matrix" "$after/edit_matrix" --lines 100000 \
    --sides "$side" --rounds 17 --live-only --cases recovery dependency
done
for order in "before after" "after before" "after before" "before after"
do
  taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py \
    "$before/edit_matrix" "$after/edit_matrix" --lines 100000 \
    --sides $order --rounds 7 --live-only --cases dependency recovery multi
done
for side in before after
do
  for edit in dependency multi recovery digit prefix
  do
    /usr/bin/time -f 'Oracle + live peak %M' taskset -c 2 \
      python3 -B benchmarks/optimizer/source_scale.py \
      "$before/edit_matrix" "$after/edit_matrix" --lines 500000 \
      --sides "$side" --rounds 3 --cases "$edit"
  done
done
```

### Common sources and different guides

For exact output comparisons use one tree with the older examples and
their dependencies. Changing only the guide for a comparison of all
projects would change the expected artifact hashes. The two installation
rehearsals deliberately use the matching guide for each compiler.

```sh
mkdir "$out/previous"
git archive 09076378 examples crates/memobits-core/portable crates/memobits-core/unicode \
  docs/compiler/tools/syntax_matrix.sh | tar -x -C "$out/previous"
for side in before after
do
  if [ "$side" = before ]
  then
    bin=$before
  else
    bin=$after
  fi
  ROOT="$out/previous" MBBIN="$bin/mb" bash docs/compiler/tools/equivalence.sh "$out/$side"
  test ! -s "$out/$side/test-build-failures.txt"
done
diff -r "$out/before" "$out/after"
bash "$out/previous/docs/compiler/tools/syntax_matrix.sh" "$before/mb" "$after/mb" --renumber
bash docs/compiler/tools/syntax_matrix.sh "$after/mb" "$after/mb" --renumber
python3 -B benchmarks/development/verify/run.py --mode default --compat \
  --bin "$after" --previous-bin "$before" --previous-guide "$out/previous/examples/guide"
```

Repeat the last command with `--mode light` and two light installations.
The [installation instructions](../../benchmarks/development/verify/README.md)
cover the paired tools and the independent browser check.

### Packet workload

Both browser checks require Node, Playwright and Chromium.

To run the old compiler, make the otherwise private builder callable
and supply the equivalent argument at the call site in a temporary copy.
Drop tests from this copy because they also exercise omitted arguments.
The regular application build excludes tests. Check that the two
compilers produce identical stripped bytes for the explicit form before
comparing that form with the candidate's omitted argument.

```sh
app=benchmarks/development/record-defaults
cp -r "$app" "$out/manual"
sed -i 's/batch: Batch = Batch { sizes: payloads() }/batch: Batch/;s/^fn payloads()/pub fn payloads()/' "$out/manual/src/packets.mb"
sed -i 's/pack(30);/pack(30, batch: Batch { sizes: packets::payloads() });/;/^test fn /,$d' "$out/manual/src/main.mb"
mkdir "$out/pair"
"$before/mb" build --project "$out/manual/project.toml" --core --strip --output "$out/pair/before.wasm"
"$after/mb" build --project "$out/manual/project.toml" --core --strip --output "$out/manual.wasm"
cmp "$out/pair/before.wasm" "$out/manual.wasm"
"$after/mb" build --project "$app/project.toml" --core --strip --output "$out/pair/after.wasm"
MEMOBITS_SCALAR_PAIR="$out/pair" MEMOBITS_REVIEW=1 cargo test --locked --release \
  -p memobits-cli --test alloc_layer measurement::fixed_scalar_pair -- --ignored --exact --nocapture
node benchmarks/optimizer/browser.cjs "$out/pair"
MBBIN="$after/mb" bash docs/compiler/tools/v3-matrix.sh
```
