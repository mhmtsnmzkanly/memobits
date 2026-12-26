# Core operations in portable workloads

These examples exercise the current Core surface with fixed guest memory and
no host imports. Their entry points return a deterministic i32. They are
small workloads and do not establish throughput or complexity targets for a
larger application.

| Workload | Evidence and behavior |
| --- | --- |
| [Stock ledger](../../examples/apps/stock-ledger/README.md) | Six tests cover receipts, shipments, transfers, SKU limits, overflow and reservation refusal. The sample returns 42. |
| [Event replay](../../examples/apps/event-replay/README.md) | Three tests cover FIFO ties, queue capacity, late events, overflow and an empty stream. The sample returns 42. |
| [Sensor reading parser](../../examples/apps/reading-parser/README.md) | Four tests cover bounded input, UTF-8 validation, decimal and aggregate overflow and line endings. The sample returns 42. |

## Changes supported by the workloads

The [stock baseline](../../examples/apps/stock-ledger/src/main.mb) originally
used a negative sentinel with `get_or`, checked arithmetic and `try_put`.
The baseline is preserved in commit `c768868c`. The current implementation
uses `read` and `update` to distinguish a missing entry from an arithmetic
refusal. An update callback commits only after validation. A transfer checks
the source, receives at the destination, then ships from the source. The
source remains present throughout, including when its balance reaches zero.
The current example uses the scoped access operations below.

Event replay similarly updates a present balance in place and inserts only
on a miss. It uses `try_enqueue` and `try_put` to count storage refusals.
The parser uses checked integer multiplication and addition and caches the
current byte in the label and digit loops. Byte access returns an option, and a local helper maps
absence to a value outside the byte range. The checked UTF-8 view writes
validation status and the error offset in a single pass. For a 64-byte
packet whose final byte is invalid, the previous failure path inspected
64 bytes twice (128 byte inspections), while the checked view inspects
64 bytes once. The successful path still validates once.

The validator call counts were measured using the same current compiler to
build the previous source at af1d7d97 and the current source. A mutable Wasm
global counted entries into the generated validator in instrumented copies
executed in Node. Each harness checked the result and offset and returned 42.
The parity artifacts remain uninstrumented.

| Packet | Before | After |
| --- | ---: | ---: |
| Valid 64 bytes | 1 | 1 |
| Invalid byte at offset 63 | 2 | 1 |
| Length 65 | 0 | 0 |

The ledger calls IntMap methods directly on its stock field, including
`len` and `try_reserve`. The reservation test verifies that refusal
preserves the existing stock.

### Examples of the change

The ledger previously looked up an integer using a sentinel and then put
the replacement. The baseline in `c768868c` contains the full transaction.

```mb
let current := self.stock.get_or(sku, -1);
if current < units { return false; }
self.stock.try_put(sku, current - units).is_none()
```

The transfer previously used a sentinel for a missing source. The scoped
reader makes absence explicit.

```mb
// Before
let source := self.stock.get_or(from, -1);
if source < units { return false; }

// After
let Some(source) := self.stock.read(from, fn(value) => value.copy()) else {
    return false;
};
if source < units || !self.receive(to, units) { return false; }
```

The current shipment validates and changes the stored value within the
scoped writer. A missing entry and a rejected shipment both return false.

```mb
self.stock.update(sku, fn(value: share i32) => {
    if value.copy() < units { return false; }
    value = value.copy() - units;
    true
}) ?? false
```

The [event replay baseline](../../examples/apps/event-replay/README.md) in
`7b8af041` used `get_or(account, 0)`, checked addition and `try_put`.
The current `update` returns `Some(false)` for overflow, `Some(true)` for
success and `None` for a miss. Only a miss requires insertion.

The parser in `b26bcb11` already used checked arithmetic and cached the
current byte. An earlier uncommitted draft called the byte helper in
separate comparisons. The following illustrates that draft.

```mb
// Before
if byte(input, position) == 61 { break; }
if byte(input, position) == 10 || byte(input, position) == 13 {
    return Err(ReadingError { code: 2, offset: position });
}
```

The current label loop reuses the byte for both comparisons.

```mb
// After
let current := byte(input, position);
if current == 61 { break; }
if current == 10 || current == 13 {
    return Err(ReadingError { code: 2, offset: position });
}
```

## Comparison and priorities

| Rust facility | Current Memobits approach | Decision to consider |
| --- | --- | --- |
| [HashMap](https://doc.rust-lang.org/std/collections/struct.HashMap.html) and its entry API | IntMap scans u32 keys; scoped callbacks read or update a hit. Insertion can return the refused value. | Measure larger key sets before considering hashed storage. It adds hashing, memory and deterministic behavior requirements. |
| [BTreeMap](https://doc.rust-lang.org/std/collections/struct.BTreeMap.html) | Maps visit in insertion order. Ordered lookup and range queries are not provided by IntMap. | Consider a separate library if sorted traversal or range queries recur. Tree nodes add allocation and implementation costs. |
| [VecDeque](https://doc.rust-lang.org/std/collections/struct.VecDeque.html) | Queue preserves FIFO order using a List and shifts on removal. | The ring and two-stack prototypes were measured against Core. See [Queue measurements](queue-measurements.md) for costs, fixed-heap fit and the decision to retain Core's implementation. |
| [str](https://doc.rust-lang.org/core/primitive.str.html) | Byte access, UTF-8 views and validation support the bounded parser. The checked view writes error offsets into a shared record. | Measure validation cost for larger inputs. |
| Rust mutable references and map entry handles | Scoped callbacks keep access within a call. They do not expose a persistent entry handle. | Prefer the existing scoped contract for current workloads. Persistent handles would need separate lifetime and mutation rules. |

A general deque still needs a storage design that preserves ownership and
fixed-pool capacity through wrapped growth. Larger streaming inputs would
also warrant measurements of validation throughput and chunk boundaries.
Additional collection representations and persistent entry handles need
separate design decisions. Host I/O, clocks and filesystem access remain
host capabilities. Network clients and application-specific parsing belong
in libraries or host adapters with explicit contracts.

## Verification

Each row used one Core build and its verified descriptor for the native
and browser comparison. Wasmi and Wasmtime ran the same Core bytes.
The Chromium check calls the entry once and repeats it 100 times on the
same instance. Source and Component builds are separate artifacts.

| Project | Source | Core Wasmi | Core Wasmtime | Component | Chromium (101 calls) |
| --- | --- | --- | --- | --- | --- |
| Stock ledger | 42 | 42 | 42 | 42 | 42 |
| Event replay | 42 | 42 | 42 | 42 | 42 |
| Sensor reading parser | 42 | 42 | 42 | 42 | 42 |

| Core artifact | SHA-256 |
| --- | --- |
| Stock ledger | `d1a27156d1feeede32c1ca5604cf05e69b86e3001fe3542f8f4983b58b2db661` |
| Event replay | `3917889bc22bb4ba4435ef5750f3193dd363ae3cdc2f71d7ce60a4d90c4921e0` |
| Sensor reading parser | `ccd74ef1de4dd307321aaa8bdc52ffee360b280bd014c1dd25b0d5cbacb14445` |

From the repository root, build the default CLI and descriptor tool with
`cargo build --locked -p memobits-cli --bin mb` and
`cargo build --locked -p memobits-runner --example web_descriptor`.
Install the Playwright Chromium runtime as described in the
[web host guide](../../crates/memobits-runner/web/README.md).
With Playwright on Node's module path, run

```sh
artifact_dir=$(mktemp -d)
for project in stock-ledger event-replay reading-parser; do
    manifest="examples/apps/$project/project.toml"
    target/debug/mb test --project "$manifest"
    target/debug/mb run --project "$manifest"
    target/debug/mb build --core --project "$manifest" --output "$artifact_dir/$project.wasm"
    target/debug/mb run "$artifact_dir/$project.wasm"
    target/debug/mb run "$artifact_dir/$project.wasm" --engine wasmtime
    target/debug/mb build --project "$manifest" --output "$artifact_dir/$project.component.wasm"
    target/debug/mb run "$artifact_dir/$project.component.wasm"
    target/debug/examples/web_descriptor "$artifact_dir/$project.wasm" > "$artifact_dir/$project.web.json"
    node crates/memobits-runner/web/verify-core.cjs "$artifact_dir/$project.wasm" "$artifact_dir/$project.web.json" 42
done
```

The browser prototype supports trusted, bounded Core programs with a plain
i32 entry and supported host imports. It has no native fuel limits or
Component lifting. This check does not establish general browser portability.
