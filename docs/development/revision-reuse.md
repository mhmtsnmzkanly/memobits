# Reusing syntax and checked functions after edits

Adding an unused `src/aaa.mb` can change the source IDs of both
`main.mb` and its dependencies. Previously this invalidated every affected
parse. Both the live compiler and `mb build --cache-dir DIR` can now
reuse those trees. The compiler still checks the current graph, target,
resources, declarations and locations before accepting later results.

The measurements below describe `77b9fb89`. The
[follow-up on declaration edits and CLI costs](declaration-reuse.md)
adds checks for changed scalar signatures and record field types, including
callers and field readers. It uses this report's final compiler as its baseline.

## Which evidence survives

| Change | Raw syntax | Checked program and output |
| --- | --- | --- |
| An earlier file moves a module's ID | Rebind every span on the unchanged tree before resolution. | Recompute resolution with current IDs. Old locations cannot authorize a checked body or an artifact hit. |
| Two files have identical bytes | The disk cache can share a single encoded tree including its original source ID. Each consumer gets a separate decoded tree. | Resolve paths, namespaces and embedded inputs separately for each file. |
| An open buffer changes a trailing comment | Parse the changed text. The live parser can retain an eligible declaration prefix. | The session can keep a successful check and matching emission only if all resolved fields except source text match, including spans. The editor receives the new text. |
| One or more eligible scalar bodies change in place | Reparse changed text. | Check replacements together per module and verify the assembled revision. |
| A call, closure or generic body changes | Use the current parse. | Recheck changed bodies and producers of generated functions. Check registration order, paths, signatures and types before reuse. |
| Only `--strip`, optimization or Core versus Component output changes | Reuse matching trees. | The CLI can reuse matching pre-pass bodies. The executable key still covers every output switch and the profile. |
| A declaration, resource, host policy, target or dependency changes | Reuse only unchanged eligible inputs. | Re-evaluate the affected evidence. Rebuild on a mismatch. |

### Raw trees

The [live cache](../../crates/memobits-resolve/src/lib.rs) keeps one
revision per logical module name. Its exact comparison uses the current
text, including unsaved overlays. A changed name causes a live miss.
When both ID and text change the parser also declines prefix reuse.
The [trusted disk cache](../../crates/memobits-resolve/src/module_cache.rs)
uses the compiler fingerprint and SHA-256 of the entire current text.
Only successful, warning-free file parses qualify. See
[storage and limits](syntax-reuse.md#storage-and-limits) for byte caps,
trust requirements and publication order.

The [span traversal](../../crates/memobits-syntax/src/rebase.rs) consumes
one raw parse. Exhaustive record and enum matches cover nested expressions,
type arguments, labels, warnings, errors and secondary locations. Each
span must come from the recorded origin. A mismatch discards the candidate.
Offsets remain UTF-8 byte offsets in identical text. The unchanged-ID
path skips traversal. A moved tree still costs a walk plus cloning or
decoding. The disk writer retains the original encoding across moves.

The CLI reports `Source IDs reassigned` for nonzero moves relative to the
encoded origin. The number is already included in `Syntax reused`. Even an
exact artifact hit can report rebinding. Returning to the original ID
can report a tree hit without rebinding. Live `reuse.rebased_modules`
compares with the previous live revision.

### Checked bodies

The [session](../../crates/memobits-compiler/src/incremental.rs) now
hands eligible edited programs to `CheckedRevision::check` for incremental
structural and ownership verification in a single acceptance step. Previously
the edit path validated the full IR before incremental verification.
Standalone lowering still validates the full IR. Failed verification
retries the regular diagnostic path. A failed revision supplies no successful
snapshot for the next edit.

[Body matching](../../crates/memobits-analysis/src/lower/reuse.rs) compares
borrowed headers. Scalar batches use unambiguous slots and replace changed
functions while copying retained functions. Ordinary edits select unchanged
items by identity within the current immutable resolution. No item address
survives the check. Two generated items can share a source span. In a
[constructed regression](../../crates/memobits-compiler/tests/snapshot.rs)
the old span set incorrectly certified a changed neighbor. The test failed
against `deca5e22` and passed after the fix. This reproducer constructs
the shared span directly in a resolution. The old warm IR kept the integer
`1` where fresh analysis emitted `2`.

Two other cases appeared during measurement. In the first implementation
(`1f5b6ebb`), alternating `--strip` on Stream Report took a median 156.14 ms
against 119.45 ms on the baseline. All 49 candidate bodies matched, yet
validation rejected a missing `TypeId(44)` and forced a second analysis.
In the [two-function reproducer](../../crates/memobits-cli/tests/cache_tests.rs),
`byte_at` first instantiates `u8?`. Reusing both functions skipped that
registration. `TypeOrigins` now indexes the prior type positions, sorted
by source ID and byte offset. Recheck bodies that first register a type,
including lazy default results. For functions with a default result
the CLI conservatively checks the entire item extent and can also exclude
types registered in the signature. Consumers can still match. The ordered
layout and validation gates remain in place.

In Semver Resolver, two lowered host functions used a single declaration
anchor. The disk reader correctly rejected duplicate records for slot 4
and lost every other hit. The [writer](../../crates/memobits-cli/src/build_cache/semantic.rs)
now counts lowered functions per candidate and omits ambiguous records.
The CLI still rejects duplicate records when reading a generation.

[Lowering](../../crates/memobits-analysis/src/lower.rs) advances a cursor
through ordered declarations, checks the name and full span and falls back
to the original lookup on a mismatch. Specializations and generated items
can still require repeated searches. Graph resolution, comparisons, copying
retained IR and validating dependencies still cost time. A moved source ID
never licenses rewriting arbitrary resolved IR. Generated names and trap
metadata can depend on source locations.

## Reproduction

The reference checkout was `deca5e22` with CLI built at `6abd4313`.
The candidate compiler was `77b9fb89`. The `disk-pilot` rows instead use
the intermediate `1f5b6ebb` build against the same baseline. The two tool sets used default
features and Rust 1.99.0 on Ubuntu 24.04 x86-64 with four virtual CPUs
on a Ryzen 9 9950X. Build one revision at a time. Set `dest` to a separate
empty directory for each and `revision` to the corresponding CLI commit.

```sh
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=3
MEMOBITS_REVISION=$(git rev-parse "$revision") cargo build --locked --release \
    -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
cargo build --locked --release -p memobits-compiler --example edit_matrix --example verify_edits
cp target/release/mb target/release/examples/{edit_matrix,verify_edits} "$dest/"
```

Use Bash, Python 3, GNU time and the current harnesses. Set `before`
and `after` to the two directories. CPU 2 was used for timings. Choose
an available CPU on a different machine.

```sh
out=$(mktemp -d)
taskset -c 2 python3 -B benchmarks/optimizer/edit_matrix.py "$out/matrix" \
    --live "$after/edit_matrix" --reference "$before/edit_matrix" \
    --warmups 4 --repeat 24 --processes 2 --sizes 10 100 300
python3 -B benchmarks/optimizer/dependencies.py "$before/verify_edits" \
    "$after/verify_edits" --protocol replay
taskset -c 2 python3 -B benchmarks/optimizer/dependencies.py "$before/verify_edits" \
    "$after/verify_edits" --protocol timing > "$out/timing.jsonl"
taskset -c 2 python3 -B docs/compiler/tools/revision_reuse.py \
    "$before/mb" "$after/mb" > "$out/disk.csv"
taskset -c 2 python3 -B docs/compiler/tools/revision_reuse.py \
    "$before/mb" "$after/mb" > "$out/disk2.csv"
bash docs/compiler/tools/syntax_matrix.sh "$before/mb" "$after/mb" --renumber
```

## Editor measurements

[Measurements by scenario](revision-reuse-measurements.csv) include
medians, nearest-rank p95, ranges, RSS and available reuse counters.
Times below are medians in milliseconds. Negative percentages mean
less time. RSS is in KiB. These are local observations on a shared VM.

The [edit matrix](../../benchmarks/optimizer/edit_matrix.py) used 14
scenarios at 10, 100 and 300 named functions. Two processes per side
each made four warmups and 24 measured calls, with the tool order reversed
for the second process. Each compiler first checked both alternating
variants against fresh resolution, IR or errors and editor diagnostics
for 28 revisions. The timed region covers `Session::check`, including
resolution. The CSV separates 4,032 live and 4,032 fresh checks. Failed
and repaired revisions have separate rows. RSS here is sampled from
`/proc/self/status` after each check.

| Functions | Edit | Before ms | After ms | Change | Median RSS before → after |
| ---: | --- | ---: | ---: | ---: | ---: |
| 10 | Last helper | 0.0563 | 0.0500 | −11.1% | 8,196 → 8,232 |
| 100 | Last helper | 0.4252 | 0.3147 | −26.0% | 9,404 → 9,516 |
| 300 | First helper | 1.8823 | 1.1061 | −41.2% | 13,056 → 12,952 |
| 300 | Middle helper | 1.7989 | 1.0252 | −43.0% | 12,548 → 12,432 |
| 300 | Last helper | 1.7077 | 0.9195 | −46.2% | 12,396 → 12,472 |
| 300 | All 299 helpers | 3.0369 | 1.8646 | −38.6% | 13,776 → 13,788 |
| 300 | Closure | 2.4876 | 1.6742 | −32.7% | 13,300 → 13,444 |
| 300 | Generic call | 2.4524 | 1.6958 | −30.9% | 13,664 → 13,528 |
| 300 | Resource bytes | 2.1542 | 1.4504 | −32.7% | 13,044 → 13,032 |
| 300 | Trailing comment | 2.4955 | 0.5594 | −77.6% | 13,012 → 11,872 |
| 300 | Identical input | 0.5310 | 0.5428 | +2.2% | 12,036 → 12,124 |
| 300 | Offset shift | 4.6898 | 4.6853 | −0.1% | 14,694 → 14,706 |
| 300 | Signature | 2.6633 | 2.6763 | +0.5% | 13,228 → 13,444 |

A single in-place scalar edit retained 299 checked functions at the
largest size. A length-changing edit to the first function shifted the
later source spans and retained none. A comment-only hit still pays for
parsing and resolution. The data show no general reduction in RSS.

The [application replay](../../benchmarks/optimizer/dependencies.py)
appends a small probe to each real application's main module in memory.
The three variants change a helper body, its signature or a record field
type. Both compilers matched fresh checks across 36 revisions per variant,
including failure and repair. Timings cover six alternating processes
per side with three warmups and 31 measured edits each. RSS in this table
is the median process high-water mark from GNU time.

| Application | Body before → after ms | Change | Body RSS | Signature ms | Field ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock Ledger | 1.2085 → 0.9230 | −23.6% | 10,752 → 10,752 | 4.1085 → 4.0765 | 3.8840 → 3.9290 |
| Event Replay | 1.1475 → 0.8640 | −24.7% | 10,752 → 10,880 | 3.5365 → 3.5480 | 3.5710 → 3.5635 |
| Guide | 2.5605 → 2.2545 | −12.0% | 15,344 → 15,480 | 4.5645 → 4.5160 | 4.5625 → 4.6065 |

## CLI measurements

The [process comparison](../compiler/tools/revision_reuse.py) uses private
copies with separate caches for each side. It alternates the tools in
ABBA order, with four warmups and ten measured builds per side and case.
It checks Wasm bytes against the uncached original compiler for each input,
validates the locator digest, checks the expected artifact hit or miss
and records syntax and checked-body counts. The timed region includes
process startup, GNU time and publication. The move case alternates
between one and two extra files before the original modules, so every
measured build changes IDs relative to the original encoded trees.
The other cases toggle `--strip`, change an equal-width part of the main
module, or exercise an exact hit.

In the CSV, `disk` and `disk-repeat` are independent runs of the final
compiler against the same reference. `disk-pilot` records the development
run before the type-origin and duplicate-slot fixes. The CLI rows give
the process peak RSS from GNU time. The table shows the median of those
peaks in the repeat. Both timing columns give median wall times in ms.
The last column counts relocated trees for moves and reused checked bodies
for edits and output switches. Dashes denote exact artifact hits.

| Application | Case | Before → after | Repeat before → after | Repeat RSS KiB | Reuse before → after |
| --- | --- | ---: | ---: | ---: | ---: |
| Reading Parser | move | 20.02 → 30.29 | 18.29 → 17.42 | 15,872 → 15,360 | 0 → 2 |
| Reading Parser | strip | 18.42 → 16.03 | 17.77 → 17.50 | 15,360 → 15,296 | 0 → 12 |
| Reading Parser | edit | 18.80 → 19.46 | 17.70 → 17.58 | 15,744 → 15,616 | 0 → 11 |
| Reading Parser | hit | 6.01 → 5.97 | 5.85 → 5.98 | 10,240 → 10,560 | — |
| Stream Report | move | 182.55 → 176.03 | 126.54 → 123.76 | 25,264 → 23,854 | 0 → 6 |
| Stream Report | strip | 168.14 → 162.83 | 118.01 → 117.58 | 23,676 → 23,276 | 0 → 47 |
| Stream Report | edit | 217.71 → 134.30 | 153.30 → 116.88 | 24,478 → 23,724 | 0 → 46 |
| Stream Report | hit | 11.79 → 12.51 | 12.16 → 12.36 | 12,594 → 12,596 | — |
| Semver Resolver | move | 170.47 → 166.02 | 178.76 → 181.72 | 41,940 → 41,328 | 0 → 5 |
| Semver Resolver | strip | 168.54 → 164.13 | 183.64 → 185.17 | 41,412 → 40,938 | 0 → 35 |
| Semver Resolver | edit | 163.77 → 165.13 | 273.04 → 288.33 | 41,456 → 41,086 | 0 → 35 |
| Semver Resolver | hit | 8.39 → 8.61 | 11.84 → 12.25 | 12,288 → 12,160 | — |
| Batch Summary | move | 10.74 → 11.01 | 12.52 → 12.06 | 14,848 → 14,720 | 0 → 1 |
| Batch Summary | strip | 10.88 → 11.08 | 13.81 → 14.67 | 14,724 → 14,540 | 0 → 3 |
| Batch Summary | edit | 11.14 → 11.11 | 15.12 → 15.45 | 14,976 → 14,912 | 2 → 2 |
| Batch Summary | hit | 4.98 → 4.91 | 5.94 → 6.35 | 10,624 → 10,368 | — |

All four applications moved every retained tree. Their median peak RSS
for this case decreased in both runs. Wall times varied. For instance,
Reading Parser moved from 20.02 to 30.29 ms in the first run, with a
candidate range of 16.08–118.99 ms. The repeat moved from 18.29 to
17.42 ms. Median CPU time for the same case fell from 16.36 to 15.68 ms
and from 16.03 to 15.17 ms. The samples do not establish a reliable
end-to-end speedup from changing source IDs alone.

Stream Report retained 46 checked bodies after a real source edit.
Median wall time fell 38.3% and 23.8% in the two runs. The previous
penalty for switching `--strip` did not recur. Other cases were mixed.
The Semver Resolver edit took 0.8% and 5.6% longer. Small exact builds
can also cost more. For example, the Batch Summary repeat took 0.41 ms
longer on an exact hit. Replaying syntax still requires file reads,
decoding and resolution. Reusing bodies leaves the cost of checking the
type layout, validating the program and publishing output.

CSV counters are medians. A blank means unavailable. For application
timings the process peak is shared by all 31 edits in that process.
The editor's `semantic` column denotes a whole-revision hit. The disk
`checked` count uses the CLI's reported accepted bodies, or zero when
the line is absent. The executable digests for the final comparison are
`220ff39c0fa9c0bf17ecef349ca582b706e177fdac22a0779148c2038093a90e`
and `becf8555695b29a703469d23c3ee59960fac047fb0bd63ace5b4bb57b6476207`.

## Verification

The [snapshot regressions](../../crates/memobits-compiler/tests/snapshot.rs)
compare current IR, editor diagnostics and trap locations with fresh results.
The [resolver checks](../../crates/memobits-resolve/tests/roots.rs) include
moved overlays with syntax errors. [Cache checks](../../crates/memobits-resolve/src/module_cache.rs)
cover duplicate texts, repeated renumbering, different sizes of encoded
IDs, malformed frames and capacity. [CLI checks](../../crates/memobits-cli/tests/cache_tests.rs)
also verify that a failed rebuild preserves the last successful generation.

| Local Linux gate | Evidence |
| --- | --- |
| Rust | Formatting, workspace check, strict all-target Clippy and editor timing Clippy passed. Resolver tests passed with and without persistent syntax. |
| Workspace | 3,016 passed with no failures. The ignored extended fixed-memory case passed separately. |
| CLI and runner without default features | 1,665 passed with no failures plus the separate extended case. These suites overlap with the workspace. |
| Guide | All 432 tests passed. Two standalone test builds matched the baseline SHA-256. |
| Editor | All 29 LSP tests passed. Seven diagnostics snapshots matched, including three repairs. The compiler snapshot suite also passed with a symlinked temporary root and in release mode. |
| [Examples](../compiler/tools/equivalence.sh) | 68 projects, 136 Wasm hashes and 748 command statuses and streams matched. Project commands passed. The standalone file probes had the same 63 nonzero exits each for `analyze` and `ownership` without project context. |
| [Cache matrix](../compiler/tools/syntax_matrix.sh) | For all 68 projects compare a Core build, Core with shifted IDs and a Component with the new IDs, each followed by an exact hit. Every move rebound syntax. All 408 Wasm and JSON pairs and 136 WIT files matched uncached reference outputs. |
| [Portable workloads](../compiler/tools/v3-matrix.sh) | Five returned 42 from source, Wasmi, Wasmtime, Component and Chromium page and Worker. The same Core hashes matched across debug and release, page and Worker. |
| [Host matrix](../compiler/tools/host-matrix.sh) | 57 commands passed. Chromium 161.0.8219.4 used a virtual display, software graphics and simulated inputs. |
| Linux tools | Debug and release smoke checks passed under both feature sets. The default tools passed 28 groups and ten groups each for upgrade and rollback against the previous tools. Extracted ZIPs passed 28 default and 21 light groups and produced the same Inventory digest. |

After moving source IDs, switching to Component reused checked bodies
on 66 of the 68 projects. `generics-operators` and `markdown` reported no
checked hits and rebuilt correctly. This run establishes no universal
reuse rate or speedup. It covers local Linux checks only. No physical
device or remote CI run is included.
