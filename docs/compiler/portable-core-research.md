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
The HTTP parser uses it for delimiter searches within its fixed request buffer.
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
