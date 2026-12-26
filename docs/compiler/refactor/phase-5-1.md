# Phase 5.1 allocator failures during Core package calls

Baseline `b1b30188`, package transport `9b5d83af`, integrated runtime
`4e1591bf`. The change applies to isolated Core package calls on Wasmi and
Wasmtime. Guest code generation, language rules and the wire format are
unchanged. Malformed guest replies can now fail earlier.

## Reproduction and diagnosis

The [engine tests](../../../crates/memobits-cli/tests/package_rollback.rs)
bundle a small Wasm library with a caller. A checked custom host callback
records actual release arguments and callee entry. The baseline failed six
of the eleven new integration tests. Five controls passed. Each test checks
Wasmi first and stops on assertion failure, so a baseline failure need not
reach Wasmtime. Both engines must pass every assertion on the candidate.

| Event in the test | Baseline trace | Correct trace |
| --- | --- | --- |
| Second cell address overflows | No releases | 64 |
| Releasing a caller-owned array element traps | 512 | 512, 64, 192, 128 |
| Caller returns an overflowing block for the String result | −4, 128, 64 | 128, 64 |
| Nested String capacity is too small | Callee entered | 128, 64 without entry |

The traces use fixture addresses. The signed Wasm value −4 represents
4,294,967,292 as a byte offset. Passing it to the guest release function
was incorrect. Two additional [transport regressions](../../../crates/memobits-package-abi/src/tests.rs)
failed on the baseline. In one case, a rejected nested block reached release
before the two valid blocks. In the other, a null List allocation was accepted.

## Rules and implementation

1. [Validate the reservation](../../../crates/memobits-package-abi/src/transport.rs)
   before publishing it or scheduling release. Reject zero, non-four-byte
   alignment, overflow adding the eight-byte header or requested length,
   and a range beyond current memory. Read the size after reserve since
   the guest may grow memory. Owned String and List data also require a
   little-endian capacity at least as large as the requested byte count.
   Scratch cells only need a valid extent. A zeroed scratch header is allowed.
2. Enroll each complete copy before calling the source release function.
   Validate the borrowed result source and view size before reserving result
   storage. If the view allocation fails, release the valid result cell first.
   The [preparation boundary](../../../crates/memobits-runtime/src/transfer.rs)
   handles errors from sizing, copying, reservation or source cleanup. Only
   successful preparation may invoke the package entry.
3. Nested copies roll back valid allocations in reverse order. The bridge
   follows the [existing input release order](phase-5.md). A rollback block
   failure takes precedence over the preparation error and stops further
   pending releases. Source-side effects already performed cannot be undone.
   After entry a trap never transfers ownership back to the bridge.
4. When copying a standalone String result to the caller, a failed target
   reservation still triggers cleanup of validated callee data and its
   descriptor. Attempt descriptor cleanup even if data release fails.
   Data release errors take priority over cell release errors, then copy
   errors. For an invalid returned descriptor, release only the known cell.

These checks do not establish allocator provenance, freshness, disjointness
or truthful capacity. Those remain guest obligations. A malformed reply
may correspond to storage only the guest knows how to reclaim. The bridge
does not try to free a rejected address. A trapping allocator or release
function cannot guarantee complete recovery. Generated Component package
adapters have their own trap behavior and do not gain Core rollback.

## Verification

Run from the repository root. To reproduce the negative baseline, copy
the candidate's new CLI test and the package ABI test file into a disposable
baseline checkout and use the first two commands. The reservation filter
excludes unrelated tests with updated I/O accounting.

```bash
cargo test --locked -p memobits-package-abi --lib reservation
cargo test --locked -p memobits-cli --test package_rollback
cargo test --locked -p memobits-cli --no-default-features --test package_rollback
cargo test --locked -p memobits-package-abi -p memobits-runtime -p memobits-cli --features wasmtime --lib --test package_rollback --test fixed_memory_packages --no-fail-fast -- --test-threads=1
```

The [Phase 5 comparison procedure](phase-5.md#reproduction) ran on Linux
x86-64 with rustc 1.99.0, locked default release CLIs and CPU 2. All 726
observations across 66 projects and 132 application and test Wasm hashes
matched. Both suites produced identical repeated test builds. Guide passed
412 tests. The separate package probe checked the same Wasm, WIT, JSON and
lock bytes and verified the returned values.

### Successful call cost

[Samples](phase-5-1-samples.jsonl) report nanoseconds for 20 alternating
trials after three warmups per version. These end-to-end times include
startup and engine preparation. Medians below are in milliseconds.

| Task | Before | After |
| --- | ---: | ---: |
| Core enum error build | 4.602 | 4.549 |
| Component enum error build | 5.026 | 5.050 |
| Binary package on Wasmi | 5.108 | 5.052 |
| Binary package on Wasmtime | 15.624 | 15.932 |
| 1,000 fixed String calls on Wasmi | 5.981 | 5.856 |
| 1,000 fixed String calls on Wasmtime | 9.973 | 10.184 |
| 1,000 fixed String calls on Component | 9.921 | 10.025 |

Checking an owned destination adds one four-byte capacity read. The
primitive list test counts four reads instead of three, with unchanged
bulk chunk and write counts. The measured ranges overlap in every case.
No general speedup or memory savings are inferred.

### Local test results

* The locked workspace passed 2,807 tests in 511.758 seconds including
  compilation. CLI and runner without default features passed 1,574 tests.
  Both configurations passed their separately run extended fixed-memory
  workload and all 412 guide checks. The regular fixed package suite also
  passed serially. The 15 new tests cover the shared transport, transfer
  state and engine callbacks, including successful memory growth.
* Formatting, workspace check and Clippy passed. Existing warnings remain
  for the loan checker argument count and a light-only unused mutable
  binding in the custom host test.
* [Platform verification](../../../crates/memobits-runner/platform/README.md)
  and [browser suites](../../../crates/memobits-runner/web/platform/README.md)
  passed, including Chromium page and Worker, Firefox and WebKit smoke,
  streaming, GPU, media and hardware diagnostics. No physical device test
  or cross-OS CI run was performed.
