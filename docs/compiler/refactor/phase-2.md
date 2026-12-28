# Phase 2 results

The baseline is `a287c3ec`. The two independently reviewed implementation
commits are `066fbfce` (ownership) and `dbb9126c` (Wasmi test runner).
The original Phase 0 release binaries predate the macOS test fixture fix.
The only intervening crate change was that test command. We retained the
binaries before rebuilding and measured them again on this machine.
No language, guest ABI, default fuel or host permission rules changed.

For the later switch to sparse loan facts and scheduled propagation, see
[declaration edits and CLI costs](../../development/declaration-reuse.md).
The ownership measurements here describe the Phase 2 implementation.

## Ownership

The [loan checker](../../../crates/memobits-ownership/README.md#loan-dataflow)
now keeps instruction snapshots for the block it is replaying. Adjacent
instructions share a liveness boundary and its active loans. Replaying
two instructions over three slots in the unit fixture scans 12 slots
including the terminator, down from 15 by inspection. Test-only counters
record live bits, copied state entries, scan slots and convergence rounds.

The boundary change alone measured 89.84 ms on the largest pre-lowered
loan probe, close to the 88.23 ms baseline. The next change removed
full snapshots of block inputs and delivery flags on each pass, along with
the full predecessor copy per outgoing edge. All edge arguments read
the same predecessor, including self-edges with reversed block parameters.
Joins only add elements, so growth in any of the three sets is sufficient
to detect a change. First delivery counts even if the input is empty.
The checker still compares loan metadata and runs the same traversal.

Release medians on moved strings and branches follow. The first two
columns include IR validation of already lowered code. Project timing
also includes CLI startup, source processing and lowering.

| Blocks | Loans before / after (ms) | Full ownership before / after (ms) | Ownership project before / after (ms) |
| ---: | ---: | ---: | ---: |
| 10 | 0.948 / 0.704 | 0.956 / 0.702 | 4.77 / 4.96 |
| 30 | 6.89 / 5.83 | 6.94 / 5.77 | 17.78 / 14.78 |
| 100 | 88.23 / 67.01 | 88.52 / 67.81 | 163.31 / 113.57 |

At 100 blocks the project process peaked at 98,320 / 54,352 KiB RSS
(median). One separate glibc observation per side reported 87,673,679 /
43,735,805 bytes of peak heap and 1,153,532 / 813,018 allocation requests.
These are host process totals. Editor serial edit p50 was 107.82 / 76.55 ms
and p95 was 113.62 / 81.96 ms. The guide's `check --tests` median changed
only from 1,361.93 to 1,345.61 ms with identical peak heap. The stress
case is synthetic. Its improvement does not predict every project's cost.

Remaining costs include dense block input states, cloning the state for
each instruction and scanning all slots at a boundary. Packed bits could
shrink the boolean rows further but require separate measurements of
access and union costs. No scheduling or representation change was needed
to obtain the measured reduction in peak memory.

## Independent test execution

The first prototype reused a Wasmi module with new stores. Independent
review identified a fuel issue, confirmed by a failing regression.
At 51 fuel units the second export sharing a helper returned 42 while
a cold call exhausted its fuel. Wasmi 2.0.0 charges lazy translation to
the executing store and caches translated functions on the engine.

[PreparedCore](../../../crates/memobits-runtime/README.md) now validates
the root once and consumes the discovery module for the first selected
export. Every subsequent export gets a fresh engine and module. The
private `ValidatedRoot` keeps the original immutable byte slice and
configuration together. One internal Rust `unsafe` call to Wasmi's
`Module::new_unchecked` only reparses the same binary after successful
full validation under the stored `LazyTranslation` configuration.
Changing Wasmi, this mode, or the input lifetime requires reviewing this
invariant. Text takes the checked constructor each time. Bundle metadata,
dependency validation and grant checks stay on the per-invocation path.

| Guide exports selected | Before median ms | After median ms |
| ---: | ---: | ---: |
| 0 | 9.98 | 8.80 |
| 1 | 13.63 | 10.01 |
| 13 | 67.55 | 15.79 |
| 412 | 1,714.42 | 197.38 |

Both versions used the same precompiled test artifact with SHA-256
`a1550cf3749eb89af9483abb4da93f44bddec4678acafaa3648efae4fb27b164`.
Times include process startup and reporting. The 412-export run was
8.69 times as fast. This ratio excludes compiling the guide from source.

## Repeatability

The [Phase 0 method](baseline.md) uses three warmups and ten timed
processes for project and test-export runs. The pre-lowered probe retains
twelve samples. The LSP probe uses ten opens and thirty serial edits.
The [samples](phase-2-samples.jsonl) include both original series and
the follow-up medians. All runs were serialized on Linux x86-64.

Several millisecond-scale commands initially slowed down, including the
unchanged type-only path. We repeated stage, loan, editor and small project
checks pinned to CPU 2 in candidate, baseline, baseline, candidate order.
Averaging the two medians per version, the 100-block project improved by
33.8% and loan analysis by 28.0%. The three scalar loan workloads took
12.6–13.8% less time. The 100-function serial edit changed by +0.4%.
On the ten-function edit, the first candidate median was 0.445 ms and
the last was 0.372 ms, spanning the baseline's 0.376–0.399 ms range.
A further three runs per version with 100 edits each on CPU 2 gave
median-of-medians of 0.367 / 0.366 ms for that workload. The initial
slowdown did not repeat. In the sample file, repeat 0 is the original
series, 1–4 are the pinned sequence and probe ten records the longer runs.

## Behavioral comparison

From the repository root, retain two release builds outside the checkout.
Use the [baseline build flags](baseline.md#build-and-measurement-recipe)
and also build `cargo build --locked --release -p memobits-analysis --example ownership_cost`.
Set `before` and `after` to the absolute paths of their release directories.
Use fresh output paths for the two equivalence snapshots.

```sh
p=docs/compiler/refactor
for dir in "$before" "$after"; do
    python3 -B "$p/stage_cost.py" "$dir/mb"
    python3 -B "$p/semantic-ownership.py" "$dir/examples/ownership_cost"
    python3 -B "$p/semantic-latency.py" "$dir/mb" --sizes 10 100 300 --opens 10 --edits 30
    python3 -B "$p/test_exports.py" "$dir/mb"
    python3 -B "$p/compiler_cost.py" "$dir/mb" --test-check
done
python3 -B "$p/ownership_parity.py" "$before/mb" "$after/mb"
out=$(mktemp -d)
MBBIN="$before/mb" bash docs/compiler/tools/equivalence.sh "$out/before"
MBBIN="$after/mb" bash docs/compiler/tools/equivalence.sh "$out/after"
diff -r -x build.log "$out/before" "$out/after"
test ! -s "$out/before/test-build-failures.txt"
test ! -s "$out/after/test-build-failures.txt"
```

The [fixture comparison](ownership_parity.py) matched exact stdout, stderr
and exit status for 181 accepted and 366 rejected single-file inputs.
Some are rejected before ownership analysis. All 66 example projects
matched across 726 command statuses, their output and 132 module hashes.
Both test builds matched byte for byte in every project. The 122 existing
nonzero statuses were single-file analyze and ownership invocations on
project entry files. All project checks, builds, tests and runs succeeded.

## Local acceptance

The [workspace checks](../verification.md#local-and-ci-checks) ran serially
on Linux x86-64. Format, check and Clippy completed. Clippy retained the
pre-existing argument-count warning in `loans/check.rs`. The workspace
passed 2,775 tests. The CLI and runner without default features passed
1,557 tests. Both configurations passed the separately selected ignored
`workloads::extended_fixed_workloads` and their CLI smoke checks. These
counts overlap. The workspace command took 560.15 seconds including
recompilation. Test executables reported 473.15 seconds in total.
This was a single run with different build cache state from Phase 0.

Regressions exercise simultaneous loop transfers, empty blocks, boundary
sharing, independent set changes, traps, startup, memory, global variables,
per-call grants, bundled modules, validation order, rejection of an invalid
unused function and checked text parsing. Shared helper calls at fuel
budgets 1 through 99 agree with independent executions, including retries
after exhaustion. The [runtime tests](../../../crates/memobits-runtime/src/tests.rs)
retain the reproducer. No remote CI was requested for these commits.

The [Web SDK](../../../crates/memobits-runner/web/README.md) smoke checks
passed on Chromium, Firefox and WebKit. Chromium also passed native parity,
20 host contract checks, 22 isolated checks, page and Worker services,
and the [platform verification](../../../crates/memobits-runner/web/platform/README.md#chromium-verification)
including a 100 MiB stream, GPU, media and automated hardware diagnostics.
Physical devices were not verified.
