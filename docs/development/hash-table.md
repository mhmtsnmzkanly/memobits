# V3 · Generic hash storage and bulk updates

[Table and KeyedSet](../../crates/memobits-core/portable/src/keyed.mb)
already supported user-defined identity, cached hashes, unique keys and
owning keys and values. Their old per-bucket Lists made it impossible to
promise space for an arbitrary batch without knowing its distribution.
A warehouse importing records could not reserve space before transferring
owners, inspect the whole table or keep duplicates in a source table.
The existing [List algorithms](../../crates/memobits-core/portable/src/algorithms.mb)
can filter a dense List, but they cannot maintain a hash directory.

V3 changes storage inside the existing source package. It keeps the
`HashPolicy<K>` interface, `Table<K, V, P>`, `KeyedSet<K, P>` and the
[u32 wrappers](../../crates/memobits-core/portable/src/hash.mb). Built-in
insertion-ordered maps and sets keep their previous contracts.

## An example

Use a source dependency named `portable` as in the
[fixed-memory benchmark manifest](../../benchmarks/hash-growth/project.toml).
Import the module to activate the extensions. The example below transfers
a new record without overwriting a conflicting one.

```text
use portable;
use portable::{Table, TextPolicy};

fn main() -> i32 {
    let a: Table<string, u32, TextPolicy>? = portable::table(4, TextPolicy {});
    let b: Table<string, u32, TextPolicy>? = portable::table(2, TextPolicy {});
    var stock := try a else { return -1; };
    var incoming := try b else { return -2; };
    if !stock.try_reserve(2) { return -3; }
    assert(stock.try_insert("rope", 40).is_none());
    assert(incoming.try_insert("rope", 1).is_none());
    assert(incoming.try_insert("sail", 2).is_none());
    if !stock.try_append(incoming.share()) { return -4; }
    assert(incoming.contains("rope"));
    assert(incoming.len() == 1);
    var total := 0u32;
    assert(stock.visit(fn(k, v) => {
        total += v.copy();
        true
    }));
    total as i32
}
```

## Contracts

| Operation | Behavior |
| --- | --- |
| `table(size, policy)` | Rejects zero and unallocatable directories. Only the bucket directory is initialized. The first nonzero row reservation tries the initial size and can fall back to the requested row count. |
| `capacity()` | Total rows supported without another table allocation, including live rows. Initially zero. `buckets()` reports the directory length on Table and HashMap. |
| `try_reserve(additional)` | Checks the sum with the live count. Success covers any distribution of the next `additional` rows. Overflow or allocation refusal leaves the live entries, capacity and directory unchanged. |
| `try_insert(key, value)` | A duplicate or failed reservation returns both input owners to the Table caller. Otherwise the table takes both. The u32 map returns the rejected value. KeyedSet returns the refused key. HashSet returns a success boolean. |
| `visit(action)` | Lends keys and values for the duration of each call. Set visitors receive only the key. Returning false stops traversal and returns false. Order is unspecified. |
| `retain(keep)` | The predicate borrows each entry. False drops both owners. Returns the number removed. `clear()` drops all entries. Both preserve capacity. |
| `try_append(src.share())` | Prepares for every source entry to move. Allocation refusal leaves both tables unchanged, even if the actual number of distinct entries would have fit. On success existing destination keys win, moved entries use the destination policy and duplicates stay at the source. |
| `take(key)` | Returns both stored owners on a hit. A removal can move another row. No persistent index, pointer or loan is exposed. |

The table cannot be mutated during its visit. Both `t.visit(fn(k, v) => {
t.clear(); true })` and `t.try_append(t.share())` are rejected with BE005
for a mutable table. The existing `read` and `update` callbacks scope
access to individual values. Key mutation in place would invalidate the
cached hash, so only values can be updated.

Policies must implement stable equivalence and give equal keys equal
hashes. A destination may use another seed. If its equivalence is coarser
than the source's, which incoming representative moves is unspecified.
The built-in policies are deterministic. Adversarial collisions can make
lookups linear. A user policy, visitor or separately constructed key can
allocate or trap independently. Table reservation covers only table storage.
A trap does not roll back callbacks or partial application updates.

## Storage and costs

A directory of u32 heads and a dense List of live entries replace a
List of Lists. Each link holds a row index plus one. Zero ends the
chain. Every row stores its hash, link, key and value. Empty buckets
have no key or value and unused List capacity has no payload tags.

- Growth stages a fresh directory sized for at least twice the previous
  bucket count and the requested total. Reserving the row array is the
  final fallible operation. Rebuilding links uses cached hashes without
  calling user code. Both directories and, while growing the List, both
  row arrays can contribute to peak memory.
- Before removing a row the implementation repairs the incoming link.
  It then repairs the last row's incoming link and moves that row into
  the gap. This order also works for adjacent rows in the same chain.
- Visits cost O(live rows). Retention compacts in place. A deletion batch
  rebuilds links once in O(buckets + live rows). Appending scans the source
  backwards and rebuilds the source directory only if a row moved. In the
  worst case every destination comparison hits the same chain.
- For u32 keys and values the old directory used 12 bytes per bucket
  and the old entry used 12 bytes. The new directory uses 4 bytes per
  bucket and each new row uses 16 bytes. This excludes List headers in
  the table itself, spare capacity, allocator rounding and block metadata.
  Preallocating many large rows can cost more than sparse chains.

## Verification and measurements

The [benchmark](../../benchmarks/hash-growth/src/main.mb) uses one
64 KiB fixed heap page. It checks forced collisions between owned station
records, fills to the first rejected u32 pair, checks every prior entry,
then reinserts the refused pair after draining. It requires at least
1,024 successful insertions and stops at 4,096. Separate tests check a
sparse first insertion, repeated batch refusal with owned records, reuse
after clearing and repeated move and lookup cycles. The package tests
also cover capacity overflow, a constant hash, a reference array for
512 mixed updates, seeded policies and early visitor termination.

```sh
target/release/mb test --project crates/memobits-core/portable/project.toml
target/release/mb test --project benchmarks/hash-growth/project.toml
target/release/mb run --project benchmarks/hash-growth/project.toml
```

With the same initial 1,024 buckets, the earlier implementation admitted
1,024 u32 pairs and the dense one admitted 2,048. Starting at one bucket
admitted 1,024 in both. These are observed thresholds on this allocator,
not guaranteed limits. The application returned `Ok(42)` from source,
Core on Wasmi and Wasmtime, and the new Component on Wasmtime.

The comparison used release `mb` at `483e1a86` on Linux x86-64 for both
sets of sources. Only `keyed.mb` and `hash.mb` changed relative to
`8fd7beb3`. Churn repeats 512 insertions, 512 successful lookups and 512
permuted removals 16 times. Collisions runs eight groups of 32 owned
station records in three hash classes. The main program fills until
refusal, so it performs different amounts of work and is excluded from
timing comparisons.

| Workload | Old Core bytes | Dense Core bytes |
| --- | ---: | ---: |
| Main | 34,029 | 33,998 |
| Churn | 15,503 | 15,754 |
| Collisions | 18,528 | 18,227 |

Native timings include process launch, loading and engine setup. Each
side had three warmups and ten measured runs in alternating ABBA order.
The resident set is the highest process RSS in KiB measured by GNU time.
Chromium 161.0.8219.4 ran the same files in one page. It alternated two
instances for three warmup rounds of five calls and eleven timed rounds
of twenty calls. Each result had to equal 42. Browser values are per
twenty calls and exclude compilation. Each cell gives median milliseconds
and the observed range.

| Workload | Engine | Earlier ms | Dense ms | Peak KiB before → after |
| --- | --- | ---: | ---: | ---: |
| Churn | Wasmi | 10.96 (10.09–13.94) | 10.74 (9.86–13.35) | 9,728 → 9,728 |
| Churn | Wasmtime | 20.04 (18.02–25.55) | 17.80 (16.31–21.33) | 16,928 → 16,620 |
| Churn | Chromium | 12.9 (10.9–14.1) | 10.1 (8.9–11.5) | — |
| Collisions | Wasmi | 5.22 (4.61–7.25) | 5.34 (4.84–5.70) | 9,728 → 9,856 |
| Collisions | Wasmtime | 20.97 (18.89–26.70) | 18.66 (16.90–22.23) | 17,592 → 16,712 |
| Collisions | Chromium | 1.3 (1.2–1.3) | 1.1 (1.0–1.3) | — |

The larger fixed-heap fit and the ability to reserve for arbitrary keys
motivate this layout. Native timing ranges overlap. Wasmi's collision
median rose slightly and the Churn module grew by 251 bytes. Browser
timing depends on the adapter and machine.

To repeat the comparison, copy the benchmark into each checkout with
the same relative path to the library, then set the manifest entry to
`main::churn` or `main::collisions` in those copies. Keep the compiler
constant. Build with `mb build --core --project benchmarks/hash-growth/project.toml --output guest.wasm`.
Run `mb run guest.wasm --engine wasmi` and `mb run guest.wasm --engine wasmtime`.
To measure the fill threshold temporarily return `Ok(i as i32)` at the
success return in `main` in both copies. For the browser comparison use
the [paired Core probe](../compiler/tools/paired_core.cjs) with warmup
and measured batch sizes reduced from 1,000 and 10,000 to five and
twenty, passing the two Wasm paths and expected result 42.

<details>
<summary>Individual measured trials in milliseconds</summary>

The native rows contain elapsed times rounded to two decimals. Chromium
rows are batches of twenty calls rounded to the timer resolution.

| Workload | Engine | Storage | Trials |
| --- | --- | --- | --- |
| Churn | wasmi | Earlier | 12.05, 13.94, 12.87, 10.25, 11.33, 10.59, 12.24, 10.09, 10.34, 10.14 |
| Churn | wasmi | Dense | 13.35, 13.34, 11.19, 10.46, 10.18, 10.29, 9.86, 10.71, 11.13, 10.76 |
| Churn | wasmtime | Earlier | 25.55, 18.3, 20.15, 18.02, 18.09, 21.04, 19.92, 25.04, 24.1, 19.71 |
| Churn | wasmtime | Dense | 19.32, 16.91, 17.2, 16.31, 16.71, 21.33, 16.39, 20.61, 19.61, 18.4 |
| Churn | Chromium | Earlier | 12.7, 14.1, 13.1, 11.7, 13.8, 12.1, 10.9, 12.5, 13.6, 13.8, 12.9 |
| Churn | Chromium | Dense | 10, 9.7, 11, 10.1, 8.9, 9.7, 9.2, 11.4, 10.1, 11.5, 10.1 |
| Collisions | wasmi | Earlier | 4.68, 5.67, 5.52, 6.13, 4.85, 4.93, 7.25, 5.79, 4.77, 4.61 |
| Collisions | wasmi | Dense | 5.24, 5.49, 5.69, 5.65, 4.84, 5.7, 5.3, 5.39, 5.01, 5.17 |
| Collisions | wasmtime | Earlier | 20.85, 19.14, 22.04, 21.38, 26.7, 21.54, 21.1, 19.46, 18.89, 19.24 |
| Collisions | wasmtime | Dense | 21.43, 18.16, 19.17, 22.23, 20.31, 16.9, 20.16, 16.92, 17.54, 17.91 |
| Collisions | Chromium | Earlier | 1.2, 1.2, 1.3, 1.3, 1.3, 1.3, 1.2, 1.2, 1.3, 1.3, 1.3 |
| Collisions | Chromium | Dense | 1.3, 1.2, 1.1, 1.1, 1, 1.2, 1.2, 1, 1.1, 1.1, 1.1 |

</details>
