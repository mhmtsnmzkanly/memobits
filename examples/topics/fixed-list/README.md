# Lists in fixed memory

The device batch test uses Core IntSet to remove duplicates while retaining
first-seen order. It creates and drops 512 batches in one fixed pool,
including a valid zero ID.

This example reserves room for 100 numbers and simulates 120 available inputs.
It stops before the next push would exceed either the logical limit or the
reserved capacity. A shorter input produces a shorter list.

`List<T>` needs no import. The [manifest](project.toml) disables Wasm memory
growth and gives the guest a reusable pool of one 64 KiB page in addition to
the stack and static data. The pool is shared across live allocations.
When `fixed_heap_pages` is omitted, the compiler sizes the pool from reachable,
statically known `List::with_capacity(...)` requests, Box constructions and
selected String operations, using payload layouts and allocator size classes.
A full slice of a known-length concatenation or append budgets space for the
copy as well as the original. If there are no known requests, it uses one page. This estimate may overcount exclusive branches. Later pushes, dynamic reservations, loop
counts and other allocation patterns are not inferred. Set `fixed_heap_pages`
to choose an explicit pool size; that value is never increased automatically.
`List<T>::with_capacity(100)` requests **at least** 100 slots for an empty
List. It can trap if storage is exhausted. The capacity check only prevents
growth after a successful reservation. `try_reserve(additional)` returns
`false` on exhaustion and leaves the List's length, capacity, and contents
unchanged. Use an array when the length itself is fixed.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/topics/fixed-list/project.toml
cargo run -p memobits-cli -- build --core --project examples/topics/fixed-list/project.toml
cargo run -p memobits-cli -- run examples/topics/fixed-list/target/cli/fixed-list.wasm
```

## Tests

The [allocation test](../../../crates/memobits-cli/tests/alloc_layer.rs)
uses the summary below for both the source suite and its standalone test
module. It also checks the memory maximum and absence of growth instructions.

```sh
cargo run -p memobits-cli -- test --project examples/topics/fixed-list/project.toml
```

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: i32(100)
```
