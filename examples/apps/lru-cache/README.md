# lru-cache

Generic O(1) LRU cache and separate-chaining hash map using arena-indexed `List` storage.

Modules:
- `src/hash.mb`: `HashKey` interface, FNV-1a 64-bit (`fnv1a_text`, `hash_scalars` via `char as u32`), SplitMix64 (`mix64`), `Key64`, `TagKey` (`array<u8, 16>`), and `T ?! CacheError` validation (`try_make_tag`).
- `src/buckets.mb`: shared separate-chaining bucket helpers (`make_buckets`, `reset_buckets`, `find_chain_prev`, `compute_chain_stats`).
- `src/hashmap.mb`: generic `HashMap<K, V>` with separate chaining, slot recycling via `free_slots`, automatic 75% load-factor rehashing, and closure filtering (`count_where`).
- `src/lru.mb`: generic `LruCache<K, V>` combining chained bucket lookup with a doubly-linked MRU/LRU arena, hit/miss/eviction metrics, and a differential oracle test using `List::insert` and `List::remove`.
- `src/main.mb`: exercises `HashMap<TagKey, u32>`, `LruCache<Key64, u32>`, a `const` page trace, `Box<TraceReport>`, closures, and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/lru-cache/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/lru-cache/project.toml
cargo run -p memobits-cli -- run examples/apps/lru-cache/target/cli/lru-cache.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/lru-cache/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 14 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
hashmap: len=5 buckets=16 rehashes=2 max_chain=2 ge30=3
lru: hits=3 misses=11 evictions=7 len=4 buckets=8 max_chain=2
mru_order: 102 105 107 101
Result: Ok(i32(0))
```
