# Dependency-based validation measurements

Compare release builds from `15e3d599` and `f5761c92`. The previous
[function checks](verification.md) could lose every structural hit after
a single signature edit. The new [IR validator](../../crates/memobits-ir/README.md#incremental-validation)
compares only the dependencies relevant to each unchanged function when
global inputs change.

## What the measurements cover

The [probe](../../crates/memobits-compiler/examples/verify_edits.rs) appends
one private helper in memory to each real project. The body control changes
only a two-digit literal. The signature case alternates a helper result
between `i32` and `u32`. The field case alternates the same types inside
a record passed through the helper. This keeps original source offsets
stable and exercises a change with many independent functions. It does
not measure edits to a widely shared definition. The historical runs checked indices 1 and 33 against fresh analysis
outside the timer. Both were `u32` for alternating edits. The table below
therefore supplies no fresh comparison for the `i32` direction.

The [driver](dependencies.py) alternates process order over six pairs.
Each process discards three initial edits and times 31 more. The time
column is the median of 186 calls to `Session::check`, including resolution
and lowering. Memory is the median whole-process peak RSS reported by
GNU time, including fresh checks. Counts refer to verified functions,
independent of the body cache used by lowering.

## Results

Baseline → candidate. The matched probes used the same source linked
with `rustc -O` against each revision's release compiler, resolver and
project libraries. An initial run using the Cargo-built candidate probe
also reduced all six signature and field medians. The median body-only
changes in that initial run ranged from −1.6% to +0.7%.

| Project | Edit | Check µs | Time change | Peak RSS KiB | Ownership hits / functions |
| --- | --- | ---: | ---: | ---: | ---: |
| stock-ledger | body | 1178.5 → 1196.5 | +1.5% | 11072 → 11136 | 60/61 → 60/61 |
| stock-ledger | signature | 9055 → 3963 | -56.2% | 11520 → 11520 | 0/61 → 60/61 |
| stock-ledger | type | 8615.5 → 3893 | -54.8% | 11520 → 11520 | 0/61 → 60/61 |
| event-replay | body | 1157.5 → 1171 | +1.2% | 11328 → 11328 | 61/62 → 61/62 |
| event-replay | signature | 10690 → 3718.5 | -65.2% | 11584 → 11648 | 0/62 → 61/62 |
| event-replay | type | 10872 → 3672.5 | -66.2% | 11648 → 11520 | 0/62 → 61/62 |
| guide | body | 2639 → 2729 | +3.4% | 17458 → 17524 | 99/100 → 99/100 |
| guide | signature | 7682.5 → 4971 | -35.3% | 16948 → 17010 | 0/100 → 99/100 |
| guide | type | 7447 → 5038 | -32.3% | 16944 → 17136 | 0/100 → 99/100 |

Structural and ownership counts agreed for each signature and field edit.
Body edits already retained independent functions on the baseline and
showed a small slowdown in the matched run. The probe exercises one
isolated helper. A high fan-out change can require much more work.

### Fresh optimized CLI builds

Each column uses 31 measured processes per side after three warm-ups.
The repeat pinned the process to one logical CPU, put both executables
in the same directory and reversed their order. It reproduced the wall
time increase, even on programs that did not select any IR pass.
The source of this difference remains unresolved. A fresh CLI build
cannot reuse a previous editor revision. No general build speedup or
reduction in peak compiler memory is established.

| Project | Initial ms | Repeat ms | Repeat CPU ms | Repeat RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| stock-ledger | 17.40 → 17.93 | 18.71 → 19.02 | 17.58 → 18.01 | 16000 → 15872 |
| event-replay | 19.71 → 19.94 | 20.29 → 20.53 | 19.30 → 19.60 | 16000 → 15744 |
| nbody | 44.80 → 46.99 | 44.43 → 46.66 | 43.38 → 45.47 | 18176 → 17908 |
| bigint | 55.11 → 58.13 | 54.37 → 57.44 | 53.17 → 56.40 | 21256 → 21004 |
| mini-games | 234.09 → 245.36 | 230.61 → 241.19 | 229.37 → 239.98 | 29368 → 29244 |
| xor-mlp | 11.88 → 12.51 | 11.24 → 11.42 | 10.47 → 10.73 | 15360 → 15232 |
| guide | 31.32 → 32.75 | 23.94 → 24.18 | 22.84 → 23.06 | 17544 → 17416 |

The [equivalence corpus](../../docs/compiler/tools/equivalence.sh)
matched all captured outputs and 132 application and test Wasm hashes.
The [optimized comparison](projects.py) matched 66 Core binaries byte
for byte. These results concern compiler cost. Guest code did not change.

## Limits and validation

A changed call signature invalidates direct references. An indirect call
depends on both sets of matching targets, including captured parameters.
String ownership can propagate through several unchanged callers.
Global String propagation and target discovery still run. On a type edit
the verifier builds reverse edges over the previous definitions, marks
changed slots including additions and removals, and propagates through
containing definitions and error ancestry. The graph is transient. At
unchanged declarations and summaries, exact function equality suffices.
Shifted slots or spans can reduce reuse. Final Wasm emission continues to
check structure and ownership independently.

[Structural tests](../../crates/memobits-ir/tests/validation/main.rs)
cover removed callees, capture mappings and duplicate paths.
[Nominal tests](../../crates/memobits-ir/tests/validation/structs.rs)
exercise nested references and a previously unresolved type ID that gains
a definition. [Pipeline tests](../../crates/memobits-compiler/tests/pipeline.rs)
check heap results across two call edges. [Ownership tests](../../crates/memobits-ownership/tests/moves.rs)
exercise mixed structural and loan reuse.

### Dependency audit

| Consumer | Inputs compared before reuse |
| --- | --- |
| Structural checks | Exact function equality including spans, local nominal dependencies, canonical callee paths, full signatures and parameter-local mappings, own and target heap summaries, matching indirect target slots on both sides |
| Move checks | Local instructions, operand modes, control flow, locals and spans from the equal function |
| Loan checks | Local IR plus direct signatures and nominal types for borrow options and projected places. Indirect calls use the local function signature. |
| Global checks | Every revision validates the type table, function span ordering and duplicate paths before accepting reuse. |

[Dependency comparison](../../crates/memobits-ir/src/program/dependencies.rs)
visits direct operands including terminators, constants and closure
constructors. [Nominal dependencies](../../crates/memobits-ir/src/type_dependencies.rs)
include signatures, locals, values, aggregate constructors, closure enum
IDs and switches. An unknown slot on a changed table prevents a hit.
[CheckedRevision](../../crates/memobits-ownership/src/lib.rs) permits
ownership hits after a heap or indirect target change only if local IR,
declarations and referenced types remain equal. A failed revision supplies
no checked baseline. [Loan tests](../../crates/memobits-ownership/tests/loans.rs)
compare secondary locations after a conflict moves.

## Current protocols

The driver defaults to untimed replay. Each side checks all 34 edits in
one session against independent fresh requests, then introduces a type
error and restores the last good source. It compares IR or ordered errors,
editor diagnostics including spans and secondary labels, and resolution
warnings. The current parser has no production warning sites. The replay
also requires the expected success or failure at each step and zero
structural and ownership hits immediately after failure. Fresh checks
share compiler logic, so [snapshot tests](../../crates/memobits-compiler/tests/snapshot.rs)
also require independent outcomes.

Run timing separately after both sides pass replay. Each timing process
performs three warmups and 31 samples without fresh checks. Historical
mode restores the two original fresh checks for comparison with old RSS
and timings. Legacy positional probe calls still select historical mode.
Use matching protocols for both sides and retain JSON lines with the raw
samples. The timing rows record ownership hits and function count, plus
structural hits for signature and field edits. They measure no emission.

## Reproduce on Linux

Use the same probe source on both revisions. For the baseline copy the
updated example into a separate checkout. Save the binaries for each
side outside the build directory. The following commands assume paths
to those binaries in the indicated shell variables.

```sh
cargo build --locked --release -p memobits-cli
cargo build --locked --release -p memobits-compiler --example verify_edits
python3 benchmarks/optimizer/dependencies.py "$old_editor" "$new_editor" --protocol replay
python3 benchmarks/optimizer/dependencies.py "$old_editor" "$new_editor" --protocol timing
python3 benchmarks/optimizer/dependencies.py "$old_editor" "$new_editor" --protocol historical
python3 benchmarks/optimizer/verification.py "$old_mb" "$new_mb" --repeat
# Use an available logical CPU. The labels for this run are reversed.
taskset -c 2 python3 benchmarks/optimizer/verification.py "$new_mb" "$old_mb" --repeat
```

The binaries are `target/release/mb` and `target/release/examples/verify_edits`.
