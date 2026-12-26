# Phase 5 runtime and packaging

Compared local baseline `dbadc59a` with runtime `4d98f589` and packaging
`5d9b2da7`. The integrated regression suite includes `b10d34b2`.
The language, grant model, binary formats and guest ABI are unchanged.

## Package transfers

[Wasmi](../../../crates/memobits-runtime/src/lib.rs) and
[Wasmtime](../../../crates/memobits-runtime/src/wasmtime_engine.rs) used
separate release sequences at 15 rollback sites per engine, after guest
entry and after result copying. The private [transfer helper](../../../crates/memobits-runtime/src/transfer.rs)
now tracks strings and aggregate inputs in insertion order. It requests
block or nested contents release through a callback. Each adapter retains
its handles, engine error type, memory checks, copy and view translation.
There is no global state or cross-call reuse.

| Path | Order and ownership |
| --- | --- |
| Rollback before entry | For each pending aggregate, attempt nested cleanup when owned, then release the block. Release string cells before their data. Ignore nested errors here and stop on a block failure. |
| After entry | Release string cells. Transferred payloads now belong to the callee. Release input blocks and, for borrowed aggregates, their copied contents first. Attempt the block even after a contents error, reporting the contents error first. |
| Trap | After inputs, release the result block and then its optional view. A cleanup failure takes precedence over the trap. |
| Ordinary aggregate result | Copy, attempt contents cleanup, then release the result block. Report a block failure first, then a copy failure, then a contents failure. |
| Borrowed result | Defer input cleanup. Attempt to redirect the view to caller storage. When applicable, attempt aggregate contents cleanup. Release result block, view block, then inputs. A failure in this last sequence precedes copy, redirection and contents errors. |

Six trace tests use distinct block and descriptor IDs with injected failures.
The [integration fixture](../../../crates/memobits-cli/tests/fixed_memory_packages.rs)
runs malformed string results and a callee trap. Out-of-range data and invalid
UTF-8 fail on both Core engines and Component. The fixture's unwritten,
zero-filled Core descriptor represents an empty string. Its Component
equivalent traps. This observation is specific to a fresh zero-filled cell.
Other tests exercise nested owners, partial copies, refusal, early returns,
borrowed result families and repeated Component post-return.

**Remaining boundary.** A malformed allocator can return a nonzero block
whose header offset overflows. Existing record and borrowed input paths
can then exit before pending rollback. The corresponding view path can
release its own cells while leaving earlier inputs pending. Some layout
and source release errors also propagate directly. The extraction preserves
these paths. Calling a guest release function on an invalid block requires
a separate failure policy and tests. No claim of leak-free recovery from
arbitrary failing allocators is made.

## Core and Component shapes

The [ABI classifier](../../../crates/memobits-wasm/src/abi.rs) checks
ordered variants once per lookup. Core scalar classification previously
constructed and discarded case strings to check payload eligibility.
Only descriptor emission now needs those strings. The logical field
predicate and enum shape are exported by the Rust ABI module. Physical
tag width, offsets and canonical lifting remain encoder decisions.

The [shared table](../../../crates/memobits-cli/src/component/record_adapter.rs)
checks each of nine cases in a record and an array. It asserts exact
Component rejection text and also checks Core scalar and case metadata.

| Enum shape | Core error | Component error layout | Ordinary Component layout without resolution |
| --- | --- | --- | --- |
| Empty enum | Reject | Reject | Reject |
| Tags only | Accept | Accept | Reject |
| Explicit unit payload | Reject | Reject | Reject |
| Tag plus i32 case | Accept | Accept | Reject |
| Two i32 cases | Accept | Accept | Reject |
| i32 and u32 cases | Reject | Reject | Reject |
| Two fields in one case | Reject | Reject | Reject |
| Owned string payload | Reject | Reject | Reject |
| Recognized optional borrowed string | Reject | Accept | Accept |

A layout decision covers only that adapter stage. Resolved public exports
have additional encodings. Component package links still reject cross-memory
references. The table does not grant borrowed package imports.

## Measurements

Linux x86-64, rustc 1.99.0, locked default release CLIs, CPU 2. The
[probe](package_cost.py) alternates the two versions, with three warmups
and 20 timed trials each. All durations include process startup. Build
times include writing artifacts. Execution includes loading, compilation
and instantiation. No guest fuel or allocator settings were overridden.
[Raw samples and hashes](phase-5-samples.jsonl) retain nanoseconds.
Values below are median ms with observed ranges.

| Task | Before | After |
| --- | ---: | ---: |
| Core build, enum error | 4.357 (3.396–5.565) | 4.453 (3.954–10.260) |
| Component build, enum error | 5.976 (5.325–8.387) | 6.032 (5.334–8.958) |
| Binary package, Wasmi | 5.035 (4.775–5.558) | 4.959 (4.711–5.377) |
| Binary package, Wasmtime | 17.876 (16.845–22.384) | 18.151 (16.221–20.994) |
| Fixed strings, Wasmi | 5.934 (5.668–7.358) | 5.990 (5.635–6.945) |
| Fixed strings, Wasmtime | 12.086 (10.551–19.525) | 11.875 (10.199–18.675) |
| Fixed strings, Component | 11.759 (10.480–14.360) | 11.352 (10.397–12.795) |

The [binary package](../../../examples/apps/binary-package/README.md)
includes 100 prefix calls, nested optional views and owned records. The
fixed case echoes an owned UTF-8 string 1,000 times across isolated
memories. All timed runs returned 42. The enum regression returned the
expected derived error with code 17 and payload 42. Every compared Wasm,
WIT, lock and JSON file matched across versions.

The measured benefit is structural. The four runtime files shrank by 390
lines including the new tests. The [overlap probe](overlap.py) found 145
matching 12-line windows between the main engine files before and 118
after. Their longest match fell from 75 to 65 lines. The counts depend on
formatting. Engine access and most argument preparation still overlap.
The timing ranges overlap in every case. No general speedup or reduction
in peak memory is established.

## Reproduction

Build each revision separately. Save its release CLI under a distinct
path. From the candidate repository root set `old` and `new` to those
absolute paths and `work` to an empty temporary directory. Choose an
available CPU. The equivalence script uses `target/equivalence-work`
as its own scratch directory.

```bash
cargo build --locked --release -p memobits-cli -p memobits-runner --bins --example web_descriptor
taskset -c 2 python3 -B docs/compiler/refactor/package_cost.py "$old" "$new"
python3 -B docs/compiler/refactor/overlap.py dbadc59a
python3 -B docs/compiler/refactor/overlap.py 5d9b2da7
MBBIN="$old" bash docs/compiler/tools/equivalence.sh "$work/before"
MBBIN="$new" bash docs/compiler/tools/equivalence.sh "$work/after"
diff -rq "$work/before" "$work/after"
cargo test --locked -p memobits-runtime --features wasmtime -p memobits-package-abi -p memobits-wasm -p memobits-cli --lib --bins --no-fail-fast
cargo test --locked -p memobits-cli --test fixed_memory_packages -- --test-threads=1
```

## Local validation

* Across 66 projects, 726 captured observations matched by exit status,
  stdout and stderr, including 61 standalone analysis and 61 ownership
  rejections. All 132 application and test module hashes matched. Both
  repeated test builds succeeded for every project.
* In a temporary copy of the binary package example with `external = true`,
  both CLIs ran the locked project and the external artifact on Wasmi and
  Wasmtime. All returned 42. The lock, manifest, dependency, root and JSON
  sidecars compared identically.
* Formatting, workspace check and all-target Clippy passed. Existing
  warnings remain for the loan check argument count and a light-only
  unused mutable binding in the custom host test.
* The locked workspace suite passed 2,792 tests in 513.747 seconds with
  compilation. CLI and runner without default features passed 1,563.
  The single extended fixed-memory workload omitted from each suite passed
  separately in both configurations. Both smoke runs passed all 412 guide
  checks. The fixed package suite also passed its 33 regular cases serially.
* [Platform checks](../../../crates/memobits-runner/platform/README.md)
  and [browser suites](../../../crates/memobits-runner/web/platform/README.md)
  passed, including Chromium page and Worker, Firefox and WebKit smoke,
  isolation, generated apps, notifications, streams, GPU, media and hardware
  diagnostics. No physical peripherals or other operating systems were tested.
