# Portable Core review

The comparison uses the Rust source on the master branch, consulted in
December 2026. Source links can change as Rust evolves.

- [core iteration](https://github.com/rust-lang/rust/blob/master/library/core/src/iter/mod.rs)
  distinguishes shared, mutable and consuming traversal.
  [core slices](https://github.com/rust-lang/rust/blob/master/library/core/src/slice/mod.rs)
  provide checked ranges and traversal.
- [alloc vectors](https://github.com/rust-lang/rust/blob/master/library/alloc/src/vec/mod.rs)
  own growable storage, and [alloc strings](https://github.com/rust-lang/rust/blob/master/library/alloc/src/string.rs)
  maintain UTF-8.
- [std](https://github.com/rust-lang/rust/blob/master/library/std/src/lib.rs)
  includes host services and threading. Its [hash map](https://github.com/rust-lang/rust/blob/master/library/std/src/collections/hash/map.rs)
  uses a randomly seeded default hasher with host entropy.

Memobits already supports indexed loops, string scalar traversal, byte
access, checked UTF-8, string splitting, scoped collection visits and checked
byte windows. ByteView.find adds bounded byte search without allocating.
The HTTP parser trial below retained its original byte loop after measurement.
General borrowed slices and mutable overlapping views need a separate lifetime
contract. A general iterator adapter hierarchy and additional text APIs need
workload evidence. Host facilities remain behind explicit capabilities.

## Bounded keys

Run `node benchmarks/bounded-keys.mjs /path/to/mb` to compare Core Wasm
in Node. The workloads model stock-ledger SKU values 101, 202, 303 and
event-replay account values 7, 8. These applications accept arbitrary u32
keys. The benchmark deliberately restricts its keys to the listed sample
domain. The alternatives are fixed arrays indexed by key, including an
i32 membership slot per key for sets. They are not packed bitsets.
The benchmark uses scalar values and repeated access to one key, with
initialization and verification included in the timed call.

The separate [verification program](../../benchmarks/bounded-keys-verify.mb)
checks visit order after replacement and duplicate insertion, and checks
ascending slot traversal. Run it as `src/main.mb` in a fixed-memory project.
Both implementations use scalar values in this comparison. Ownership of
noncopyable values remains outside the measured scope.

A Linux x86-64 Node 20 run using the baseline compiler gave these fixed
memory medians in milliseconds. A low-priority Cargo build ran in the background.
Results depend on the machine and engine.

| Workload | IntMap | Slots | IntSet | Membership slots |
| --- | ---: | ---: | ---: | ---: |
| Stock | 6.461 | 1.585 | 5.151 | 1.381 |
| Replay | 4.749 | 1.303 | 5.790 | 1.478 |

The stock and replay arrays occupy 1216 and 36 bytes respectively per
array. Instrumented guest reservation helpers reported 3 calls / 48 bytes
and 2 calls / 24 bytes for the maps, and 2 calls / 32 bytes and 1 call /
8 bytes for the sets. Slot reservation counts are unavailable because the
benchmark does not instrument a reservation helper for these arrays.
These are requested bytes, excluding allocator overhead. All cases also
ran with growable memory and checked their results.

Direct indexing is useful only with a known small key domain. Scanning slots
in index order gives ascending keys, whereas collection visits follow stored
entry order. Slots need separate presence information when zero is a valid
value. They cannot replace general maps for sparse arbitrary keys or owned
values without additional design. Keep the prototype in the benchmark.

## HTTP byte search

Run `node benchmarks/http-byte-search.mjs target/debug/mb` from the repository
root. The harness builds the parser at `738b9f32` and `25d06fda` with the
same compiler and types. Each timed call loads five requests from the
[HTTP parser tests](../../examples/apps/http11-parser/src/parser.mb) and
checks 10,000 parses, including valid requests, missing hosts and invalid
content lengths. It also checks oversized input. Loading and checking are
included in the timed call. Each variant has three warmups and nine samples.

| Memory | Before ms | After ms | Before bytes | After bytes | Pages |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed | 14.698 | 17.662 | 16342 | 17773 | 17 |
| Growable | 14.407 | 17.325 | 16340 | 17771 | 17 |

These historical medians used the compiler at `25d06fda`, Node 20.20.2 on
an AMD Ryzen 9 9950X, pinned to CPU 3.
A low-priority Cargo build ran in the background. The new parser was about
20% slower and 1,431 bytes larger in this harness. Reservation helper
instrumentation could not identify the helper in these artifacts, so
reservation counts are unavailable. Equal page counts do not establish equal
peak stack use. The results include the full parser and harness, and do not
isolate individual searches. They support retaining the original byte loop
for this parser pending improvements to the generated search code.

### Absolute-index search

The final run used compiler
`75ebb375c05624c681fcce4392fb97da0dbaab62d5e61d295d7fcdcf6234d9cc`.
The command was `nice -n 8 taskset -c 3 node benchmarks/http-byte-search.mjs /path/to/mb`.
The updated harness checks the exact oversized-input error (MalformedHeaders,
code 3) and measures memory after execution. The historical run above only
checked that oversized input failed and measured initial memory.

| Memory | Before ms | After ms | Before bytes | After bytes | Final pages |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed | 14.816 | 17.014 | 16351 | 17702 | 17 |
| Growable | 14.522 | 17.340 | 16349 | 17700 | 17 |

The absolute-index variant remained about 15% slower under fixed memory and
19% slower under growable memory in this workload. Reservation counts remained
unavailable. Eight byte-I/O tests and seven HTTP parser tests passed. The guide
passed 405 tests at the preceding revision.

The generic API remains useful for searching checked ranges with relative
offsets and no allocation. The HTTP parser retains its original loop given
the measured runtime and artifact costs of the trial.
