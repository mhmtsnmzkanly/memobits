# Compiler, toolchain and test baseline

Source revision `fb71d178aae27cb99a86d72d9e15fe4d2a572e2a`, Cargo.lock
as committed. Local x86-64 Linux 6.8.0-163-generic, Ubuntu 24.04, glibc
2.39, Rust 1.99.0, four virtual CPUs reporting Ryzen 9 9950X and about
3.8 GiB RAM. Three build jobs, one build or benchmark command at a
time, default features including Wasmtime. Wall times reflect this
machine and normal scheduler noise. They are a reference for paired
reruns, not portable targets. No product optimization was enabled.

## Build and measurement recipe

From the repository root, with Cargo, Python 3.11+, GNU time, glibc
memusage and dependencies already fetched, use a clean output directory
for release binaries. Keep the scripts in this checkout when testing
the earlier source revision and pass absolute binary paths as needed.
For exact source reproduction use a disposable copy of the baseline.

```sh
export CARGO_BUILD_JOBS=3 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
/usr/bin/time -v cargo build --locked --release -p memobits-cli -p memobits-runner --bins --example web_descriptor
audit=docs/compiler/refactor
python3 -B "$audit/compiler_cost.py" target/release/mb
python3 -B "$audit/compiler_cost.py" target/release/mb --test-check
python3 -B "$audit/stage_cost.py" target/release/mb
python3 -B docs/compiler/tools/compiler_baseline.py target/release/mb
python3 -B "$audit/suite_cost.py"
```

For the two debug build observations only, extract `git archive fb71d178`
into a fresh directory, change into it, point `CARGO_TARGET_DIR` at its
empty `target` directory and set `CARGO_INCREMENTAL=1`. Time
`cargo build --offline --locked -p memobits-cli` with `/usr/bin/time -v`.
Touch only `crates/memobits-cli/src/main.rs` in that disposable copy and
time the same command again. A timestamp-triggered rebuild is a narrow
case. It does not measure the effect of changing a shared type.

| Build (one observation each) | Wall seconds | Largest process RSS KiB |
| --- | ---: | ---: |
| Clean release CLI, runner and descriptor | 353.55 | 1,289,404 |
| Clean debug CLI in isolated archive | 129.06 | 1,269,652 |
| Same debug CLI after touching entry file | 1.47 | 792,048 |

## Compiler measurements

[Compiler probe](compiler_cost.py) uses [the existing measurement helper](../tools/compiler_baseline.py).
Each row has three warmups and ten fresh CLI processes timed including
GNU time and startup. Exit, stdout, stderr and any generated Wasm bytes
must agree within the row. RSS is the median process peak. Separate
instrumented runs count glibc malloc, calloc and realloc requests, including
startup and library calls. The table sums their individual medians over
three runs. Heap peak is the median reported by memusage. These are
host process counts, not live objects, direct mmap traffic or guest allocations.
The [stage probe](stage_cost.py) takes one separate allocation observation
per shape. The [sample file](compiler-samples.jsonl) contains individual
timings and RSS, allocation summaries and build hashes. Compare hashes
only at identical paths. Rerun paired measurements before attributing
a change to any particular function.

| Fixture | Mode | Median ms | Min–max ms | RSS KiB | Allocation requests | Heap peak B | Wasm B |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| topics/basics | check | 7.60 | 7.27–8.83 | 13,312 | 36,422 | 749,019 | — |
| topics/basics | core | 5.84 | 5.34–8.33 | 13,568 | 13,863 | 308,118 | 6233 |
| topics/basics | component | 6.44 | 5.96–6.89 | 15,360 | 15,815 | 308,099 | 6599 |
| apps/csv | check | 29.54 | 28.26–35.66 | 16,436 | 195,791 | 4,198,694 | — |
| apps/csv | core | 17.24 | 16.41–18.97 | 16,312 | 84,228 | 3,381,820 | 8279 |
| apps/csv | component | 18.56 | 17.51–21.65 | 18,146 | 86,037 | 3,381,801 | 8643 |
| guide | check | 1,388.63 | 1,365.91–1,465.99 | 66,596 | 21,007,601 | 53,314,891 | — |
| guide | core | 21.72 | 20.26–24.54 | 16,760 | 181,388 | 3,454,371 | 3837 |
| guide | component | 22.80 | 21.72–24.49 | 18,548 | 183,344 | 3,454,352 | 4203 |
| topics/basics | check-tests | 5.54 | 5.34–6.14 | 12,800 | 22,913 | 533,012 | — |
| apps/csv | check-tests | 18.11 | 17.18–20.86 | 15,040 | 111,869 | 3,690,921 | — |
| guide | check-tests | 1,373.37 | 1,350.07–1,388.18 | 64,120 | 20,827,051 | 51,442,654 | — |
| functions 10 | analyze-project | 2.80 | 2.57–2.97 | 10,304 | 1,379 | 65,273 | — |
| functions 10 | ownership-project | 3.41 | 2.93–3.63 | 11,008 | 2,540 | 87,517 | — |
| functions 30 | analyze-project | 3.18 | 2.89–3.56 | 10,432 | 3,111 | 167,700 | — |
| functions 30 | ownership-project | 3.35 | 3.12–3.64 | 11,136 | 6,358 | 225,909 | — |
| functions 100 | analyze-project | 3.91 | 3.31–4.27 | 10,688 | 9,126 | 507,019 | — |
| functions 100 | ownership-project | 4.63 | 4.51–4.99 | 11,520 | 19,657 | 732,443 | — |
| ownership 10 | analyze-project | 3.05 | 2.83–3.52 | 10,368 | 1,073 | 95,699 | — |
| ownership 10 | ownership-project | 4.95 | 4.65–5.61 | 11,968 | 16,063 | 1,113,925 | — |
| ownership 30 | analyze-project | 2.96 | 2.85–3.21 | 10,368 | 2,233 | 287,059 | — |
| ownership 30 | ownership-project | 18.58 | 17.89–22.14 | 18,944 | 113,460 | 8,448,321 | — |
| ownership 100 | analyze-project | 4.31 | 3.71–5.42 | 10,960 | 6,272 | 981,779 | — |
| ownership 100 | ownership-project | 158.67 | 154.72–167.48 | 98,192 | 1,153,532 | 87,673,679 | — |

The guide's [whole-project check](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/src/project_commands.rs#L341)
includes test compilation even for modules unreachable from main. Checking
only the test target reproduces most of the observed time and allocation
traffic. A normal build of the guide compiles a much smaller program.
Do not remove unreachable-module or test validation to make check faster.

In the [generated cases](semantic-latency.py), each ownership block moves a
concatenated string and inspects it in a branch. For 100 blocks,
`ownership-project` includes lowering, validation and ownership. Its
87.7 MB peak heap and 158.67 ms median contrast with 0.98 MB and 4.31 ms
on the type-only path. The difference cannot be assigned to loans alone.
See the [separate ownership and editor probes](semantics.md) to narrow the
investigation. Ten to 100 blocks produced about 79 times the peak heap on
the ownership path. This is an observed growth ratio on this shape, not a
proof of complexity on arbitrary inputs.

## Broader release probe

The existing compiler baseline completed 35 configurations with ten
measured trials each. Its second, separate run of the application matrix
gave these values. Each build column combines median milliseconds and
artifact bytes. Default flags retain custom sections.

| Project | Check ms | Core ms / bytes | Component ms / bytes |
| --- | ---: | ---: | ---: |
| basics | 7.41 | 5.75 / 6233 | 6.38 / 6599 |
| arrays | 10.69 | 6.91 / 6813 | 8.72 / 7177 |
| generics-operators | 7.21 | 6.25 / 2808 | 6.63 / 3172 |
| fixed-list | 26.09 | 14.51 / 2444 | 15.44 / 2500 |
| core-only | 8.45 | 6.15 / 3261 | 6.33 / 3625 |
| csv | 29.19 | 16.66 / 8279 | 18.76 / 8643 |
| regex-dfa | 777.66 | 408.53 / 50813 | 416.81 / 51340 |

The other 14 rows explore opt-in passes. Folding and pruning together
changed basics from 6233 to 6221 bytes and left CSV at 8279 bytes.
On stripped synthetic cases the comparison, return-copy and fixed-index
passes respectively changed 565 to 499 bytes, 465 to 453 and 662 to 620.
These workloads do not justify a default flag change. See [guest fuel
and time](guest.md) for why size alone is insufficient.

## Workspace wall time

One warm-target debug run of [the suite clock](suite_cost.py) took
562.20 s including a 29.50 s Cargo build. The summed libtest durations
were 530.26 s. The workspace reported 2,765 passes and one ignored test.
[Per-target results](suite-sample.json) are rounded by libtest. The slowest
three targets contributed 321.51 s (60.6% of summed durations). This is
a single local run with normal test parallelism inside each binary.
It cannot predict CI time or savings from any single change.

| Target | Seconds | First follow-up |
| --- | ---: | --- |
| [Documented examples](../../../crates/memobits-cli/tests/examples_documented.rs) | 116.32 | Separate compiler, test runner and subprocess costs. |
| [Scrambled formatting](../../../crates/memobits-cli/tests/s5_fmt.rs) | 113.96 | Time original and formatted programs separately. |
| [Syntax corpus](../../../crates/memobits-syntax/tests/format_corpus.rs) | 91.23 | Break down fixtures and formatting variants. Preserve round trips. |
| [Float tests](../../../crates/memobits-cli/tests/f3_floats.rs) | 39.47 | Separate large reference tables from compiler cost. Keep boundary checks. |

Do not sum time across concurrent tests within one binary. The suite clock
uses only the binary's summary. See [test architecture](architecture.md)
for the independent review of duplicated work and instance isolation.

### Test selection cost

[The filter probe](test_exports.py) builds the guide tests once, then
times ten release CLI invocations after three warmups for each filter.
Each run checks the exact pass, failure and filtered counts. The
[raw samples](test-export-samples.jsonl) include the common SHA-256.
Run `python3 -B docs/compiler/refactor/test_exports.py target/release/mb`.
This excludes source compilation but includes process startup, module
preparation, fresh instances, test bodies and reporting. Test bodies
vary, so this cannot predict the saving from preparing one module.

| Selected | Median ms | Min–max ms |
| ---: | ---: | ---: |
| 0 | 9.28 | 8.22–13.02 |
| 1 | 14.28 | 13.18–15.61 |
| 13 | 67.94 | 65.54–79.46 |
| 412 | 1768.32 | 1737.83–1820.05 |

The one ignored test also passed separately with
`cargo test --locked -p memobits-cli --test fixed_memory_packages workloads::extended_fixed_workloads -- --ignored --exact --test-threads=1`.
