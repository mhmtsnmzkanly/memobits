# Phase 4 semantic analysis

Baseline `8bb7ac2b`, integrated compiler `98b24e6d`, Linux x86-64,
rustc 1.99.0 (b940084d7), locked release builds, default features.
The language, diagnostics contract, ownership rules and host ABI are unchanged.
The [experiment summary](README.md#completed-experiments) records the scope and rollback criteria.

## Decisions

* In [lowering](../../../crates/memobits-analysis/src/lower.rs), one pass
  groups borrowed function facts by source module. Constant checking buckets
  declarations by span and source name. The original module, item and bucket
  order determines diagnostics, including multiple specializations per item.
  The per-function binding index keeps the first ID for duplicate addresses.
  Its lifetime ends with the builder. No address is reused across editor revisions.
* In the [checker](../../../crates/memobits-analysis/src/types.rs), a check
  shares immutable qualified signatures, IDs and generic templates. Local
  bindings take precedence. A specialization request builds its declaring
  module's environment on first use. Further functions and methods in that
  module share imports, lookup tables and extension candidates. Mutating
  signatures uses copy on write. Substitutions, evidence, scopes and diagnostics
  stay private. The cache ends with the pass. This trades a possible second
  environment construction for retaining only requested module environments.
* In the [type table](../../../crates/memobits-analysis/src/types/typetable.rs),
  borrowed lookup keys cover templates, generic declarations and tuples.
  The ordered instance vector assigns IDs. An index points to the first
  candidate for a fingerprint. Checking the original key and arguments
  preserves identity. On collision the ordered scan remains available.
  Aliases on tuple uses stay local. Closure identity and specialization
  limits are unchanged. The index costs space proportional to distinct
  fingerprints and worst-case lookup remains linear.

Regressions cover duplicate addresses, shadowing and actual lowered operands,
tuple labels and forced collisions, aliases and payload distinctions,
isolation of signature writes, declaring-module helpers and rejection of
caller-only names. Independent review covered the three changes together.

## Measurements

[Samples](phase-4-samples.jsonl) include initial runs and repeats. The
[probe](../../../crates/memobits-analysis/examples/semantic_cost.rs) resolves
the test target once, then alternates type checking and complete lowering
(including another type check). The two columns overlap. Each lowering is
compared with a reference after timing. CPU 2, baseline / candidate /
candidate / baseline, three warmups and ten timed trials per process.
Medians in ms across 20 samples per version.

| Project or generated input | Types before | Types after | Lower before | Lower after |
| --- | ---: | ---: | ---: | ---: |
| Guide | 488.859 | 88.798 | 626.453 | 221.109 |
| Generic scheduler | 6.660 | 3.411 | 9.279 | 5.791 |
| Mini games | 77.901 | 75.444 | 100.834 | 98.207 |
| Generics and operators | 0.400 | 0.311 | 0.632 | 0.527 |
| Basics | 0.109 | 0.086 | 0.335 | 0.299 |
| 30 imported modules | 1.059 | 0.326 | 1.325 | 0.555 |
| 600 signatures over 200 const instances | 20.927 | 5.082 | 23.693 | 7.730 |
| 2,000 chained locals | 0.716 | 0.663 | 16.319 | 15.686 |

A separate experiment held the early shared environment and borrowed
module facts constant. Adding the type index alone reduced median type
checking on the signatures from 20.468 to 5.252 ms (ten trials, sample
labels `env` and `index`). These intermediate builds retained all module
environments. The final build uses lazy retention and declaration buckets.
Initial mini games lowering rose from 119.34 to 149.78 ms and local-only
type checking from 0.599 to 0.765 ms. Neither increase repeated in the
alternating series. The small differences for those two cases provide
limited evidence of speedup. No guest runtime speedup was measured.

### CLI and editor

The same CPU order with [compiler_cost.py](compiler_cost.py) gave these
medians for `check --tests`, including process start, loading and ownership.
Bracketed values are observed min and max across 20 trials.

| Project | Before ms | After ms | Peak RSS KiB before / after |
| --- | ---: | ---: | ---: |
| Guide | 1319.84 [1274.80, 1358.93] | 874.08 [828.68, 1301.28] | 64162 / 64548 |
| CSV | 14.54 [13.86, 17.90] | 14.52 [13.91, 15.99] | 14208 / 14464 |
| Basics | 6.44 [6.16, 7.74] | 6.45 [6.20, 7.44] | 12672 / 12928 |

Guide requested 2,237,847,597 → 1,310,292,643 cumulative heap bytes
under memusage. The malloc count fell from 19,854,517 to 10,910,515.
Peak live heap stayed at 51,442,654 bytes. These savings affect allocation
traffic. Peak RSS increased slightly. The first CSV series was 11% slower
but the alternating comparison above was essentially flat.

[Serial LSP](semantic-latency.py) edits on 300 helpers took 4.031 and
4.022 ms before, 3.829 and 3.987 ms after (two medians of 30 edits).
On 100 ownership blocks the medians were 75.731 and 75.521 ms before,
75.786 and 74.492 ms after. Ownership-heavy editing still dominates.
A cold-open repeat used three alternating blocks with `--sizes 10 100
--opens 30 --edits 2`. Across six batch medians per version, 100 helpers
went from 2.398 to 2.489 ms, 100 ownership blocks from 100.401 to
98.884 ms, and ten ownership blocks from 2.047 to 2.182 ms.

The small ownership cold-open regression repeated. Five candidate / baseline /
baseline / candidate blocks with `--sizes 10 --opens 60 --edits 30` gave
a median of ten batch medians of 1.997 → 2.219 ms (+11%). The same
sessions' edits took 1.223 → 1.209 ms. Ten scalar helpers opened in
0.806 → 0.800 ms. A separate Linux probe sampled the server's minor fault
counter before sending a snapshot and after diagnostics. Both versions
had a median 237 minor faults on first open and zero on edits. Raising
glibc's mmap threshold to 1 MiB did not remove the gap. The cause remains
open. The large-project gains justify retaining the changes while tracking
cold startup separately. The measurements do not establish a general
editor latency improvement.

## Equivalence

All 726 observations on 66 projects matched by status, stdout and stderr.
This includes the same 61 standalone analysis and 61 standalone ownership
rejections for individual entry files. All test builds repeated identically.
All 132 application and test Wasm hashes matched. Guide passed 412 tests and
returned `Ok(i32(42))`. On 547 tracked fixtures, analysis accepted 199 and
rejected 348. Ownership accepted 181 and rejected 366. Both commands
preserved exact output. LSP diagnostics matched on seven successive
snapshots including name, type and syntax errors followed by repairs.

Seven probe IR dumps matched byte for byte. Guide contains seven synthetic
tuple bindings named using syntax pointers. Two baseline processes already
differed. After replacing only the numeric suffixes of `__tuple_discard_`
and `__tuple_pattern_` names with first-occurrence ordinals, retaining
prefixes and repeated references, the Guide dumps matched too. No compiler
outputs or diagnostics were normalized for artifact or CLI comparisons.

## Local validation

* Formatting, workspace check and all-target Clippy passed. The pre-existing
  loan-check argument-count warning remains. The feature-reduced suite also
  reports an existing unused `mut` in the custom host test.
* Locked workspace suite passed 2,785 tests in 496.94 seconds including
  build time. CLI and runner without default features passed 1,561 tests.
  Each suite skipped one extended fixed-memory case, which passed separately
  in each configuration. Both CLI smoke runs passed.
* [Cross-host verification](../../../crates/memobits-runner/platform/README.md)
  and [browser checks](../../../crates/memobits-runner/web/platform/README.md)
  passed. These included Chromium page and Worker, Firefox and WebKit smoke,
  builder, isolated execution, platform regressions, notifications, a 100 MiB
  stream, GPU, media and hardware diagnostics. Browser diagnostics do not
  constitute a physical device test.

## Reproduction

Use two clean source trees with separate build directories. Copy the
probe into the same examples directory on the baseline before building.
Run from the same working directory for artifact comparisons. Use a
fresh temporary directory in `work` and set `old` and `new` to absolute
release CLI paths. The CLI cost tools use Linux GNU time and glibc
memusage. Choose an available CPU if CPU 2 is unavailable.

```bash
cargo build --locked --release -p memobits-cli --bin mb
cargo build --locked --release -p memobits-analysis --example semantic_cost
p=docs/compiler/refactor
python3 "$p/semantic_shapes.py" "$work/shapes"
taskset -c 2 target/release/examples/semantic_cost time \
  "$work"/shapes/{locals,types,modules} examples/topics/{basics,generics-operators} \
  examples/apps/{generic-scheduler,mini-games} examples/guide
target/release/examples/semantic_cost ir examples/guide > "$work/guide.dump"
for tool in "$old" "$new" "$new" "$old"; do
  taskset -c 2 python3 "$p/semantic-latency.py" "$tool" --sizes 10 100 300 --opens 10 --edits 30
  taskset -c 2 python3 "$p/compiler_cost.py" "$tool" --test-check
done
for tool in "$old" "$new"; do
  python3 "$p/stage_cost.py" "$tool"
done
python3 "$p/ownership_parity.py" "$old" "$new"
python3 "$p/ownership_parity.py" "$old" "$new" --command analyze
python3 "$p/semantic-latency.py" "$old" --compare-diagnostics "$new"
MBBIN="$old" bash docs/compiler/tools/equivalence.sh "$work/before"
MBBIN="$new" bash docs/compiler/tools/equivalence.sh "$work/after"
diff -rq "$work/before" "$work/after"
```
