# Guest execution and ABI audit

See [Phase 5](phase-5.md) for package transfer and ABI work and
[Phase 8](phase-8.md) for the updated storage and emission results.

Baseline is `fb71d178aae27cb99a86d72d9e15fe4d2a572e2a`. This is a read-only audit of the shipped implementation. Measurements below distinguish production behavior from private experiments. No product changes are proposed as already implemented.

## Source evidence

| Area | Evidence and consequence |
| --- | --- |
| Core | [Module declarations](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/library/mod.rs#L1-L41) generate ordinary checked source items. [Collection storage](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/library/collections.rs#L140-L155) uses List slots. [Queue](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/library/collections.rs#L258-L285) removes index zero. [Search and replacement](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/library/collections.rs#L339-L376) and [put](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/library/collections.rs#L439-L460) scan in order and reserve before moving new owners. Queue dequeue and map lookup therefore have size-dependent costs. |
| Memory | [Descriptor](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/descriptor.rs#L5-L10) is three Wasm32 words, address, length and allocation header, aligned to four. [List growth](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-core/src/list_descriptor.rs#L46-L56) clears moved owners and copies storage on relocation. [Allocator](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/string_heap.rs#L6-L26) has 52 size classes and a bitmap, plus a first-fit list for large blocks. [Release](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/string_heap.rs#L518-L565) returns blocks to lists. [Growth](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/string_heap.rs#L450-L491) checks limits before publishing the cursor; fixed mode fails instead of growing. No coalescing is shown in this release path. |
| Sizing | [Estimator](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L149-L189) follows direct calls and closure targets; [sizing](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L260-L323) includes block headers and class rounding. It sums recognized requests, including mutually exclusive paths, and omits unknown requests. Its page count is a heuristic. [Static layout](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/memory.rs#L5-L45) checks address overflow and page bounds. |
| Wasm | [Backend contract](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L90-L107) describes direct call and exported ABI limits and checked arithmetic. [Frame planner](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/frame_layout.rs#L19-L35) stores address-taken owners and inline aggregate cells, closure environments and borrowed views. [Frame entry](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/lib.rs#L1330-L1355) checks before updating the stack pointer and restores it on normal exit. Traps do not unwind active guest frames. [Encoder](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/src/module_encode.rs#L4-L39) computes frame sizes before emitting sections. |
| Engines | [Wasmi](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L354-L396) and [Wasmtime](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmtime_engine.rs#L33-L71) create engines and compile modules per drive, then check imports against host policy or bundled exports. [Default fuel](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L161-L184) is ten billion units; disabling it disables metering. [Turn contract](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmtime_engine.rs#L16-L19) refreshes fuel on subsequent turns, leaving overall cancellation and wall time to the host. Engine fuel is implementation-specific. |
| Package ABI | [GuestMemory](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/transport.rs#L7-L42) abstracts checked engine memory and allocator calls, with optional stable direct access. [UTF-8 validation](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/transport.rs#L102-L135) precedes allocation; [owned copy](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/transport.rs#L51-L74) specifies rollback. [Wasmi bridge](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmi_bridge.rs#L29-L60) checks descriptor ranges and allocation metadata; [argument cleanup](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmi_bridge.rs#L140-L171) releases partial allocations. Wasmtime separately [classifies owned and borrowed arguments](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/wasmtime_engine.rs#L519-L570). |
| Entry and components | [Entry constants](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-entry-abi/src/lib.rs#L7-L18) version the private outcome format and bound nested options. [Component runner](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/component_engine.rs#L315-L339) validates imports and zero-argument entry; [call](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/component_engine.rs#L490-L555) supplies fuel, invokes and runs post-return. [Artifact header](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/artifact.rs#L41-L52) records policy and dependencies; [validation](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/artifact.rs#L184-L220) checks consistency and [outer-only scan](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-package-abi/src/artifact.rs#L246-L272) rejects duplicate headers. |

## Counterevidence and risks

* Linear scans preserve insertion order and simple ownership. Small maps can be competitive, and identity collisions have defined semantics. An indexed representation needs explicit collision, order, refusal and ownership contracts. [Existing index probe](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/alloc_layer/measurement.rs#L719-L748) includes a collision case.
* A bounded fixed pool supports reuse and refusal. [Repeated replacement fixture](../../../crates/memobits-cli/tests/fixtures/alloc_layer/map_reuse.mb) exercises owned strings and refusal after replacement. Page retention is a high-water measure and cannot establish live allocation count or absence of leaks by itself.
* The [private ring experiment](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-wasm/tests/dense_ring.rs#L204-L243) demonstrates one allocation for 10,000 rotations, and relocation under fragmentation. Its host allocator excludes production headers and size classes. It is evidence for investigation, not a production replacement.
* Shared transport rules reduce drift but engine bridges remain separate. Error paths, invalid descriptors, nested owners and release ordering are compatibility risks. The [artifact policy check](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/lib.rs#L704-L752) checks linked provider requests before package start.
* Reusing an instance after a trap is unsafe to assume because frame restoration is normal-return only. Fuel cannot constrain time spent in host callbacks. Engine setup includes compilation and is sensitive to system load and engine configuration.

## Gates and priorities

1. Preserve artifact bytes, import names, capability checks, entry metadata, trap spans and source behavior. Run the existing fixed-memory and package refusal tests on both engines before changing allocation or transfer.
2. Measure real application workloads before replacing List-backed queues or maps. Compare small sizes, collision-heavy keys, retained pages, peak live bytes and repeated calls. Keep rollback and moved-owner tests mandatory.
3. Investigate engine/module caching separately from guest optimization. Cache keys must include engine configuration, artifact identity and policy boundaries. Avoid reusing trapped instances.
4. Evaluate codegen changes with scalar, aggregate and owned-value probes, both engines, fuel and byte counts. Preserve the component canonical ABI and post-return behavior.

## Measurement method

These release `alloc_layer` builds use `--strip`. Repeated-map warm timing
uses an unmetered instance. The map-index and scalar probes use the same
metered instance after the fuel call. Compare like with like. The release
`alloc_layer` tests use three warmups and ten samples. [Repeated-map harness](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/alloc_layer/measurement.rs#L114-L226) records setup, same-instance calls, retained pages and separately metered fuel. [Shape reader](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/alloc_layer.rs#L572-L600) counts decoded operators, including control operators. The harness adds a memory export to a measurement-only copy after measuring the original artifact. Setup is engine creation, module compilation, store and instance creation and export lookup. Warm timings include the call and page-size check. The original fixed and growable programs have different memory policies; the growable case also runs under a larger host limit. Raw logs are local scratch, not committed artifacts.

## Release results

The Linux x86-64 run used the repository's locked release profile with
`CARGO_INCREMENTAL=0`, `CARGO_BUILD_JOBS=3` and the shared audit lock.
The following are single setup samples and median warm calls. The setup
includes engine construction and compilation. Times vary with load.

| Map policy and host limit | Core / Component bytes | Operators | Initial → retained pages | Wasmtime setup / warm / fuel | Wasmi setup / warm / fuel |
| --- | --- | ---: | --- | --- | --- |
| Fixed, 2 pages | 5774 / 5830 | 2622 | 2 → 2 | 5.455 ms / 35.53 µs / 868268 | 0.228 ms / 207.68 µs / 1372765 |
| Growable, 1 page | 5800 / 5856 | 2638 | 1 → 1 | 4.836 ms / 34.36 µs / 868275 | 0.122 ms / 213.27 µs / 1372955 |
| Growable, 5 pages | same | same | 1 → 3 | 4.205 ms / 37.27 µs / 868307 | 0.105 ms / 214.18 µs / 1375012 |

The fixture performs 256 owned-string replacements in 32 entries, then
requests a 131072-byte scratch reservation. The constrained runs return 1
(refusal), and the expanded growable run returns 2. Component size is measured
for the unmodified artifact; execution in this probe uses Core. Fuel is measured
separately on a fresh metered instance. It cannot be compared across engines.

[Map index probe](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/alloc_layer/measurement.rs#L653-L748)
constructs the map and performs 128 hit/miss pairs per call. Fixed-policy
results below compare a Core equality scan and the example's chained hash map.
The collision case forces all hashes to zero.

| Size / representation | Bytes | Wasmtime warm / fuel | Wasmi warm / fuel |
| --- | ---: | --- | --- |
| 5 / scan | 3365 | 7.02 µs / 246392 | 77.91 µs / 347754 |
| 5 / chained | 9086 | 6.18 µs / 220892 | 72.60 µs / 403311 |
| 5 / collision | 8788 | 17.81 µs / 630701 | 192.91 µs / 1002777 |
| 256 / scan | 3366 | 743.07 µs / 15235882 | 4.066 ms / 19578533 |
| 256 / chained | 9087 | 40.74 µs / 1168206 | 348.84 µs / 1803684 |
| 256 / collision | 8789 | 1.067 ms / 45009018 | 13.046 ms / 88986396 |

The [scalar probe](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-cli/tests/alloc_layer/measurement.rs#L520-L549)
returns 6000 without linear memory. Default and combined folding/dead-code
artifacts are 686 and 445 bytes, with 265 and 153 operators. Wasmtime fuel is
192062 and 140062, while median warm times are 3.26 and 4.63 µs. Wasmi fuel
is 250164 and 183465. Fewer operators or fuel units alone do not establish
lower wall time.

### Reproduction

Run sequentially from the repository root with the release profile and the
same feature configuration.

```sh
MEMOBITS_REVIEW=1 cargo test --release --locked -p memobits-cli --test alloc_layer repeated_map_replacements -- --nocapture --test-threads=1
MEMOBITS_REVIEW=1 cargo test --release --locked -p memobits-cli --test alloc_layer map_index_cost -- --nocapture --test-threads=1
MEMOBITS_REVIEW=1 cargo test --release --locked -p memobits-cli --test alloc_layer scalar_pass_cost -- --nocapture --test-threads=1
cargo test --release --locked -p memobits-wasm --test dense_ring -- --nocapture --test-threads=1
```

### Allocation evidence

The [production allocation probe](guest-alloc-probe.sh) adapts the same map
fixture into a package with an extra String export to expose the private
allocator hooks. Its [instrumentation](guest-alloc-count.cjs) adds two mutable
counters to a measurement-only copy and increments them at entry to the real
reserve and release helpers. Both fixed and growable variants made 290 reserve
calls and 935 release calls. These are helper invocations, including failed
reservations and releases of empty owners. They do not count distinct live
blocks or payload bytes. The fixed and growable instrumented package returned
1 and 2 respectively. The package artifacts are 6367 and 6393 bytes before
instrumentation and differ from the application artifacts above.

```sh
bash docs/compiler/refactor/guest-alloc-probe.sh target/release/mb
```

The six private ring tests passed. The scalar ring test asserts one host-modeled
allocation and 256 peak payload bytes for 10,000 rotations. The fragmentation
test asserts three allocations and 112 peak payload bytes after a neighbor
forces relocation. These counts describe the experiment's test allocator,
which excludes production headers and size classes.
