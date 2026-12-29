# Checking signature edits that move other functions

The [preceding review](verified-upgrades.md#sensitivity-to-run-order)
reported a slowdown in one run and a small speedup in another. The test
widens the first pricing rule from `i32` to `i64`, changes both return
expressions and converts its result in `main`. This shifts thousands of
unrelated functions between those declarations. The reference already
retained their typed bodies. It still copied syntax for comparison and
repeated structural and ownership checks after a change in byte positions.

The new compiler removed both sources of repeated work. Both starting
orders improved median and p95 latency at 100,000 lines. Individual
processes can still lose time. Small applications and memory pressure
have different results.

## What can be reused

1. [Analysis](../../crates/memobits-analysis/src/lower/reuse.rs) looks up
   items by position in a single module with strictly increasing starts.
   An insertion or a non-function item can invalidate the hint. A binary
   search finds the new index. Both lookups require the entire span and
   consume an entry at most once. Other layouts retain the map with
   ambiguous spans excluded. Eligible functions share scratch space for
   local names.
2. [Syntax](../../crates/memobits-syntax/src/rebase.rs) compares borrowed
   nodes using the same exhaustive field lists as relocation. Each
   translated span must match with checked arithmetic. A moved independent
   scalar body still needs identical source bytes, resolved syntax,
   symbol identity and signature. Only selected IR bodies are copied.
3. [Owned verification](../../crates/memobits-ir/src/program.rs) can
   establish local equality independently of how a function was lowered.
   The candidate must occupy the same slot and have the same path, source
   ID and positive byte length. All present sites, including operands on
   outgoing edges, must be nonempty and inside the function. The compiler
   preflights them, shifts the owned candidate to the old coordinates,
   compares the complete function and restores current coordinates even
   on a mismatch. The previous verified program stays immutable. This
   costs linear walks of the affected IR and a vector of matching slots.
4. [Dependency checks](../../crates/memobits-ir/src/program/dependencies.rs)
   still consider nominal definitions, direct declarations, heap facts
   and indirect targets. [Ownership](../../crates/memobits-ownership/README.md)
   uses its own inputs. Changed signatures can invalidate otherwise
   identical callers. A failed check supplies no new proof. The borrowed
   pass cache still requires exact spans.

A moved function can keep its lowered body even if its slot changes.
The additional verification shortcut requires a stable slot. A hit grants
no permission to reuse old trap sites or emitted Wasm. There is no change
to source rules, ABI, host capabilities or persistent cache formats.

## Release results

The baseline checkout was `36521733` with the unchanged compiler binaries
from `1294751a`. The candidate CLI was built at `7134e76a` with compiler
changes through `d54b4839`. The subsequent harness and test formatting
changes do not affect release code. Both sets ran on one logical CPU
of a shared Linux x86-64 machine with Rust 1.99.0. The host reported
an AMD Ryzen 9 9950X with four logical CPUs available, 3.8 GiB of RAM
and swap. The default CLI uses Wasmi 2.0.0 and Wasmtime 38.0.4. The release
`edit_matrix` SHA-256 digests were
`4de8b851328eef7ad70d0eca9fd75e33ea274c2485d995db95ff39552d839049`
and `57b8881a972bf7ce07638a38d6d1c2e07c637fac3c6a8098842857752dba35c9`.

The [pooled measurements](signature-edits.csv) exclude the initial load
from per-edit wall time and live RSS. They include a nearest-rank p95
and the unscaled median absolute deviation (MAD). RSS is sampled after
each check. CPU is the median user plus system time per complete process,
including startup, the initial check and teardown. Compare CPU within
one row only. Each process alternates the edit and its undo. A separate
session for each binary first compares the initial, edited and restored
programs, resolution and diagnostics with fresh checks.

| Lines and starting tool | Pairs × warm checks per side | Median ms | p95 ms | MAD ms | Process CPU ms | Median RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 reference | 6 × 12 | 31.57 → 24.79 | 110.27 → 79.27 | 4.08 → 2.86 | 590 → 434 | 50,856 → 51,008 |
| 100,000 reference | 6 × 8 | 549.11 → 484.44 | 785.31 → 653.33 | 71.89 → 63.16 | 4,949 → 4,463 | 341,768 → 344,192 |
| 100,000 candidate | 6 × 8 | 562.95 → 423.94 | 872.66 → 710.86 | 55.86 → 48.42 | 5,105 → 4,084 | 341,924 → 344,212 |

Within a series the two tools trade places after every pair.
Across the twelve [100,000-line process pairs](signature-pairs.csv)
the candidate had a lower warm median in ten and lower whole-process CPU
in eleven. For each pair divide the new process median by the old one
and subtract one. The median change was −21.8% for warm checks, −18.5%
for edits alone and −19.3% for undos alone. Warm pair changes ranged
from −35.0% to +5.4%. The two differences between pooled RSS medians
were +2,424 KiB and +2,288 KiB. The median of the twelve within-pair
RSS differences was +162 KiB.

The last two columns of the pairs file give raw nanoseconds and KiB in
iteration order, including the first load. Keeping the first edit and
undo captures the first use of the previous snapshot. Excluding those
two checks as additional warm-ups gives 36 checks per side per series.
The medians were 573.56 → 496.76 ms and 574.88 → 439.20 ms.

On every warm 100,000-line check both compilers retained and moved 9,998
of 10,000 bodies. Structural and ownership hits each grew from zero to
9,998. The in-place declaration counter stayed zero. In a separate
comparison against the syntax and lookup changes alone (`4cea8303`),
adding the verification proof took the median from 424.74 to 387.00 ms
over four pairs of six warm checks. This comparison isolates the second
change. Percentages from different series cannot be added together.

### Scale and controls

At 500,000 lines the first two pairs had only one edit and one undo per
process. Median latency rose from 3.603 to 3.769 seconds. Process CPU
fell from 12.142 to 11.722 seconds. The reference's initial load alone
ranged from 3.03 to 6.40 seconds. The host was under memory pressure.
Starting with the candidate and using four pairs of four warm checks,
the median fell from 2.343 to 2.104 seconds. Process CPU fell from
13.074 to 11.421 seconds and median RSS from 1,589,532 to 1,587,176 KiB.
Three of the four process pairs improved. The slowest undo took 5.115
seconds in the candidate and 3.512 in the reference. With only 16 warm
samples those maxima also determine p95. All 49,998 unaffected bodies
retained both proofs in every candidate edit and undo. Both series
fit the per-process limit. Tail latency at this size remains uncertain.

At 10,000 lines two separate body changes took 24.37 → 18.66 ms and
a prefix change 26.10 → 20.22 ms. A single digit took 19.32 → 19.47 ms.
Invalid input took 37.84 → 40.89 ms and repair 15.66 → 16.33 ms.
These controls do not establish any gain for error recovery.

### Real callers

The [application probe](../../benchmarks/optimizer/application_signatures.py)
stages private copies with the original relative dependencies. It adds a
parameter to an existing helper, uses it and updates its callers. The
table covers six pairs of 32 warm checks per tool. Body reuse and
verification are separate counters.

| Application and change | Median ms | p95 ms | Median RSS KiB | Structural and ownership hits each |
| --- | ---: | ---: | ---: | ---: |
| Reading Parser, byte sentinel | 2.906 → 2.921 | 3.840 → 3.808 | 11,370 → 11,368 | 7 → 7 of 17 |
| Event Replay, amount scale | 4.995 → 4.940 | 6.161 → 6.445 | 11,790 → 11,780 | 57 → 59 of 61 |
| Stock Ledger, initial stock | 4.645 → 4.630 | 6.215 → 6.617 | 11,720 → 11,732 | 58 → 58 of 60 |

These programs use calls, collections, borrowed parameters or aggregate
results. Neither compiler retained independent scalar bodies in this run.
The median differences are under 0.06 ms and two p95s increased.
Both revisions passed all 4, 3 and 6 source tests respectively. All six
programs returned 42 from source, Wasmi Core, Wasmtime Core, Component,
Chromium page and Worker. Each browser run checked the SHA-256 of that
revision's CLI-built Core file.

The [equal-width control](../../crates/memobits-compiler/examples/verify_edits.rs)
appends an isolated helper at the end and alternates its return type.
It uses the in-place declaration path. Over six batches of 31 checks
after three warm-ups the medians were 940.5 → 932 µs for Stock Ledger,
958 → 930 µs for Event Replay and 2,617 → 2,736.5 µs for the guide.
The separate replay compared 648 revisions across both compilers,
including invalid inputs and repairs.

An independent [editor matrix](../../benchmarks/optimizer/edit_matrix.py)
used four process pairs, five warm-ups and 48 measured edits per side
per process at 10, 100 and 300 functions. For an equal-width private
signature change the medians changed by −2.2%, +1.2% and +1.8%.
For a public signature with a caller the changes were −2.0%, +0.6%
and −0.5%. These paths already reused both kinds of verification.
At 300 functions a width change to one body took 2.377 → 1.247 ms.
Two changed widths took 2.399 → 1.255 ms.

## Regression coverage

Two [IR tests](../../crates/memobits-ir/tests/validation/main.rs) failed
before introducing the proof. The suite now checks uniform moves in
both directions, a changed constant, foreign, empty and partial sites,
a stale callee signature and changed address-taken targets.
[Snapshot tests](../../crates/memobits-compiler/tests/snapshot/relocation.rs)
compare a late signature edit, a broken caller, repair and undo with a
fresh compiler. They compare whole Core and Component outputs, raw trap
sites, availability errors and secondary loan labels. The syntax test
compares borrowed matching with cloning and rebasing the complete item.

The [CLI comparison](../compiler/tools/revision_reuse.py) ran 320
measured builds across four applications, both tools and four modes.
Every output matched the corresponding uncached reference variant.
The [example comparison](../compiler/tools/equivalence.sh) matched
exit codes, diagnostics, output and 136 Wasm hashes across 68 projects.
All project actions and repeated test builds passed. Standalone analysis
and ownership each rejected 63 entry files in both tools when checked
outside their projects. The two 433-test guide modules were byte-identical
with SHA-256 `aba8ac3f6058f9bb14707e91653fec2fbb836dbdb07051259410baa489e139a9`.

### Local verification

The [workspace and light commands](../compiler/verification.md#local-and-ci-checks)
passed 3,066 and 1,678 tests respectively. The two suites overlap.
Each skipped two explicit workloads. Both `extended_fixed_workloads` and
`measurement::fixed_scalar_pair` passed separately under each profile.
The latter used identical stripped packet applications. Each file had
2,796 bytes and 1,317 instructions. The instrumented copies retained 18
pages and returned 42. Default-engine fuel stayed at 6,362,002 in Wasmi
and 4,857,956 in Wasmtime on the first call.

Formatting, workspace check, Clippy with warnings denied, editor timing
features and syntax-cache tests passed. The 50 snapshot cases passed in
debug and release and with a symlinked temporary directory. The
[syntax matrix](../compiler/tools/syntax_matrix.sh) covered 408 checks.
Across 547 [standalone inputs](../compiler/refactor/ownership_parity.py)
analysis accepted 199 and rejected 348. Ownership accepted 181 and
rejected 366. Both comparisons matched the baseline exactly.

The [portable workloads](../compiler/tools/v3-matrix.sh) and
[ownership workloads](../compiler/tools/owner-matrix.sh) covered eight
and seven cases respectively. Extracted default and light Linux packages
passed the frozen contracts. The [release browser check](../../.github/scripts/release-browser.sh)
used Chromium 161.0.8219.4, including page and Worker sessions, the
installed notebook and persisted UTF-8 data after reload.
All 57 [host matrix commands](../compiler/tools/host-matrix.sh) passed
with the extracted default tools and the corresponding descriptor helper.
The 100 MiB guest stream used chunks of at most 65,536 bytes. Browser
GPU and media checks used SwiftShader and simulated devices. Physical
hardware and cross-platform CI were outside this local run.

## Reproduce

Use Linux, GNU time, Node with Playwright and Chromium. Build one
revision at a time. In the respective checkouts run the following with
`dest` set to a separate absolute directory for each side. Set
`MEMOBITS_REVISION` to the corresponding build revision if the checkout
has no Git metadata.

```sh
mkdir -p "$dest"
cargo build --locked --release -p memobits-compiler --example edit_matrix --example verify_edits
cargo build --locked --release -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime
cp target/release/examples/{edit_matrix,verify_edits} target/release/{mb,mb-runtime} "$dest/"
```

Run the following in Bash from the current repository. Point `before`
and `after` at those directories. Set `intermediate` to a third directory
with the probe built at `4cea8303` for the verification-only comparison.
Replace logical CPU 2 if necessary.
The probe caps each child at 2,500 MiB of virtual address space. Keep
the equality runs separate from the measured sessions.

```sh
set -e
out=$(mktemp -d)
tools=("$before/edit_matrix" "$after/edit_matrix")
probe=(taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py "${tools[@]}")
"${probe[@]}" --lines 10000 --pairs 6 --rounds 13 --cases dependency multi recovery digit prefix > "$out/paired-10k.csv"
"${probe[@]}" --lines 100000 --pairs 6 --rounds 9 --cases dependency > "$out/paired-standard.csv"
"${probe[@]}" --sides after before --lines 100000 --pairs 6 --rounds 9 --cases dependency > "$out/paired-repeat.csv"
taskset -c 2 python3 -B benchmarks/optimizer/source_scale.py "$intermediate/edit_matrix" "$after/edit_matrix" \
  --lines 100000 --pairs 4 --rounds 7 --cases dependency > "$out/paired-structural.csv"
"${probe[@]}" --lines 500000 --pairs 2 --rounds 3 --cases dependency > "$out/large.csv"
"${probe[@]}" --sides after before --lines 500000 --pairs 4 --rounds 5 --cases dependency > "$out/large-repeat.csv"
apps=(taskset -c 2 python3 -B benchmarks/optimizer/application_signatures.py "${tools[@]}")
"${apps[@]}" --pairs 6 --rounds 33 > "$out/app-edits.csv"
"${apps[@]}" --pairs 2 --rounds 3 --verify-with "$after/mb" > "$out/apps-check.csv"
python3 -B benchmarks/optimizer/signature_summary.py "$out"/{paired-10k,paired-standard,paired-repeat,paired-structural,large,large-repeat,app-edits}.csv
python3 -B benchmarks/optimizer/signature_summary.py --by-pair "$out"/{paired-standard,paired-repeat,large,large-repeat}.csv
taskset -c 2 python3 -B benchmarks/optimizer/edit_matrix.py "$out/live" \
  --live "$after/edit_matrix" --reference "$before/edit_matrix" \
  --sizes 10 100 300 --cases shift multi public signature recovery --warmups 5 --repeat 48 --processes 4
taskset -c 2 python3 -B docs/compiler/tools/revision_reuse.py --reference-rebinds "$before/mb" "$after/mb" --trials 10
for side in before after; do
  MBBIN="${!side}/mb" bash docs/compiler/tools/equivalence.sh "$out/$side"
  test ! -s "$out/$side/test-build-failures.txt"
done
diff -r "$out/before" "$out/after"
for protocol in replay timing; do
  taskset -c 2 python3 -B benchmarks/optimizer/dependencies.py "$before/verify_edits" "$after/verify_edits" --protocol "$protocol"
done
cargo test --locked -p memobits-syntax
cargo test --locked -p memobits-ir --test validation
cargo test --locked -p memobits-compiler --test snapshot
cargo test --locked --release -p memobits-compiler --test snapshot
```

The [summary script](../../benchmarks/optimizer/signature_summary.py)
rejects incomplete pairs, missing iterations and inconsistent CPU samples.
For the pricing signature case it requires all four candidate counters
to equal the number of functions minus two on every edit and undo.
There is no elapsed-time threshold in the correctness tests.
