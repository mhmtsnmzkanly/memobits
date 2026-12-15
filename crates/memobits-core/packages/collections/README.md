# List-backed collections

This local source package exports `Queue<T>`, `IntSet`, `IntMap<V>`, `Set`,
`Map`, `KeyIdentity`, `KeySet<T>`, `KeyMap<K, V>`, `KeyEquality`, `EqSet<T>` and `EqMap<K, V>`.
It uses Core List storage in the consuming application's allocation mode.
The [guide manifest](../../../../examples/guide/project.toml) and
[collection tests](../../../../examples/guide/src/collections.mb) are a runnable
consumer. From the repository root, run

```sh
mb test --project examples/guide/project.toml collections::
```

## Using the embedded collections

All eleven public names above are available without a dependency or a `use`
declaration. The compiler loads the basic collections and custom-key collections
independently. Explicit package imports remain available for existing clients.
See the [standalone declarations in the guide](../../../../examples/guide/src/core_collections.mb).
A local type or explicit import with the same name takes priority.

When a collection crosses a module boundary, use the same type source on
both sides. For example, if a function returns a Queue from an explicit
dependency, import that same Queue in the caller. To switch to the embedded
type, remove the explicit Queue imports from both modules. The two types
have distinct identities even when their source code is identical.

Existing `alloc::List` and `alloc::Box` imports remain valid. The `alloc`
module does not export the collection library. For unsigned `u32` keys use
`IntSet` or `IntMap<V>` directly.

## Choosing signed integer keys

Use `Set<i32>` and `Map<i32, i32>` when keys can be negative. Both compare
keys as signed integers. Updating a key keeps the number of entries unchanged.

```mb
var values := Map::new_i32();
var keys := Set::new_i32();
values.put(-7, 42);
assert(keys.insert(-7));
assert(!keys.contains(7));
assert(values.get_or(-7, 0) == 42);
```

Use `with_capacity_i32(n)` to reserve storage at construction. The distinct
constructor names keep `Map::new()` and `Set::new()` available for text keys
without requiring a type annotation. After construction, signed maps and
sets use the same insertion and refusal results as `IntMap<i32>` and
`IntSet`, respectively.

## Choosing text keys

Use `Set<string>` for membership and `Map<string, i32>` for integer values.
These are the only supported text specializations. Both scan entries in
order and compare UTF-8 bytes. Equal lengths and a matching prefix mean
the whole key matches, even when the two strings have separate storage.
For example, `a` and `ab` are different keys. The single code point U+00E9
and the sequence U+0065 U+0301 are also different keys. The collections
perform no Unicode normalization or case folding.

```mb
var counts: Map<string, i32> = Map::new();
counts.put("ab", 40);
counts.put("a", 2);
assert(counts.get_or("a".borrow(), 0) == 2);
```

Lookup and removal borrow the search key. Insertion consumes the incoming
string. A duplicate keeps the stored string and releases the incoming one.
For an explicit source dependency, list `"api::Map"` and `"api::Set"` in
`import`, then write both `use containers;` for methods and
`use containers::{Map, Set};` for the types.

## Identifying records by a stable number

Choose `KeySet<T>` when each record already has a stable, unique `u32`
identifier. Two records with the same identifier represent one member,
even when their other fields differ. Two different identifiers remain
distinct even when their display names match. The set scans the identifiers
linearly. Never use a hash that can collide as the identifier, since the
set does no further comparison.

To use the optional source package in a project beside `crates`, add the following to its manifest.

```toml
[dependencies.containers]
type = "source"
path = "../crates/memobits-core/packages/collections"
import = ["api::KeyIdentity", "api::KeySet"]
```

```mb
use containers;
use containers::{KeyIdentity, KeySet};

type User { id: u32, revision: u32 }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}

fn main() -> i32 {
    var users: KeySet<User> = KeySet::new();
    assert(users.insert(User { id: 7, revision: 1 }));
    assert(!users.insert(User { id: 7, revision: 2 }));
    42
}
```

Both `contains` and `remove` borrow the query record. Insertion keeps the
first record when identities match and releases the duplicate. Use
`try_insert` to distinguish a duplicate from a storage refusal. It returns
`(true, None)` on insertion, `(false, None)` for a duplicate, and
`(false, Some(record))` on refusal so the caller can retry.

## Mapping a record to a value

Use `KeyMap<K, V>` when a record implementing `KeyIdentity` identifies a
separate value. Add `"api::KeyMap"` to the import list above. In this
example the revision changes, but the user ID stays the same.

```mb
use containers;
use containers::{KeyIdentity, KeyMap};

type User { id: u32, revision: u32 }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}

fn main() -> i32 {
    var scores: KeyMap<User, i32> = KeyMap::new();
    scores.put(User { id: 7, revision: 1 }, 10);
    scores.put(User { id: 7, revision: 2 }, 42);
    let query := User { id: 7, revision: 3 };
    let current := scores.read(query.borrow(), fn(score) => score.copy());
    assert(current.is_some());
    match scores.take(query.borrow()) {
        Some(entry) => {
            let (original, score) := entry;
            assert(original.revision == 1);
            score
        },
        None => 0,
    }
}
```

- `contains` checks membership without changing the map. `remove` discards
  the stored pair and reports whether it was present.
- `take` removes and returns the stored pair. A missing ID returns `None`.
  All three operations borrow the query.
- `read(query.borrow(), reader)` lends the stored value to a
  `borrow fn(borrow V) -> R` reader and returns `Some(result)`. A missing
  ID returns `None` without calling the reader. The map, its length,
  capacity and stored key are unchanged. The loan ends when the reader
  returns: returning the borrowed value, mutating captures from the reader
  and copying a String with `.copy()` are TE017. Copy a primitive value out
  with `fn(value) => value.copy()`; owned values leave the map with `take`.
- `update(query.borrow(), writer)` calls a `borrow fn(share V) -> R`
  writer once on a hit and returns `Some(result)`. Return an owned,
  non-Unit result such as `true` after a write. A miss returns `None`
  without running the writer. The writer can change the stored value.
  It cannot keep the loan, mutate captures or access the map again during
  the call. The original key, length and capacity stay unchanged. Use
  `put` to replace a value. See the [runnable example](../../../../examples/guide/src/collections.mb).
- `try_put` returns `None` after insertion or replacement. An existing ID
  keeps its original key and needs no extra slot. If storage for a new
  entry is refused, the map stays unchanged and the caller gets
  `Some((key, value))` to retry.
- Pass that result directly to `try_insert_entry` to retry without splitting
  an owned pair. It returns the pair unchanged if storage is still full or
  another entry now has the same ID. Success returns `None`. Passing
  `None` does nothing and returns `None`.

For keys containing owned strings, `let (key, value) := entry;` splits the
pair when the value is a String. When the value has no heap storage, such
as `KeyMap<User, i32>`, destructuring is still TE017; read the fields
through `entry.0` and `entry.1` inside the `Some` branch instead.

## Comparing keys directly

Only for an explicit dependency, import `"api::KeyEquality"`, `"api::EqSet"` and `"api::EqMap"` from the
source package. The [ticket example](../../../../examples/guide/src/collections.mb)
compares every bit of a 64-bit number and ignores the display label.
Implement `KeyEquality` with `type Other = Self;` and a `key_eq` method
taking two borrowed keys of that type. Use a deterministic, reflexive,
symmetric and transitive comparison that stays stable while keys are
stored. A partial equality such as floating-point comparison with NaN
would violate reflexivity.

`EqSet` and `EqMap` scan linearly. They keep the first equal key and
use the same refusal and retry conventions as the ID collections.
`EqMap.read`, `update` and `take` likewise lend or transfer the stored
data, including records with owned text. An implementation of `PartialEq` alone does not enable these types.

## Visiting entries in order

Use `collection.visit(fn(item) => ...)` on a queue or set and
`map.visit(fn(key, value) => ...)` on a map. Each parameter borrows a
stored value read-only. Use `.copy()` to read a primitive. The visitor
is a `share fn` so it can update an independent captured accumulator.
Return `true` to continue or `false` to stop. The method returns `true`
if every callback returned `true`, including on an empty collection.
An early stop returns `false` even on the last element. The callback's
return exits the callback. The caller can test the result to return
early itself.

The collection stays borrowed for the entire visit. Insertion, removal,
replacement and capacity changes must wait until it ends. No entry
moves and each live entry is visited once unless the callback stops.
Queues visit oldest first. Sets and maps visit in insertion order.
A duplicate or replacement keeps its position. Removing an entry leaves
the rest in order. Inserting it again appends it. Reserve, growth and
shrink preserve the order. See the [Core checks](../../../../examples/guide/src/core_collections.mb)
and [ticket example](../../../../examples/guide/src/collections.mb).

## Importing a queue from an explicit source dependency

For a project beside the `crates` directory, add this dependency to
its project.toml. Adjust the relative path for other locations.

```toml
[dependencies.containers]
type = "source"
path = "../crates/memobits-core/packages/collections"
import = ["api::Queue"]
```

Import the package for its methods and the selected type for its name.

```mb
use containers;
use containers::Queue;

fn run() -> i32 {
    var queue: Queue<i32> = Queue::with_capacity(1);
    queue.enqueue(42);
    match queue.dequeue() { Some(value) => value, None => 0 }
}
```

Use the default bundled source mode. The current binary package format cannot
represent these generic exports. Both external linking and a separate library
build reject this manifest with PE006. A consuming application can still
build standalone Wasm.

## Storage and failure

Each type has `new`, `with_capacity`, `capacity`, `len`, `try_reserve` and
`shrink`. To handle allocation refusal, start with `new()` and check
`try_reserve(n)`. The backing Lists are private.

- `Queue<T>` removes the oldest item and shifts remaining items. A refused
  `try_enqueue` returns the original value in `Some`.
- `IntSet` scans u32 keys. `try_insert` returns `Some(true)` on insertion,
  `Some(false)` for a duplicate and `None` on refusal.
- `IntMap<V>` scans u32 keys. `try_put` returns `None` on insertion or
  replacement and `Some(value)` on refusal. Only `IntMap<i32>` exposes
  copying lookup with `get_or`.
- `Map<string, i32>.try_put` returns `None` after insertion or replacement.
  Allocation refusal returns `Some(key)`. The caller can reuse the original
  integer because `i32` values are copied.
- `Set<string>.try_insert` returns `(true, None)` on insertion,
  `(false, None)` on a duplicate and `(false, Some(value))` on refusal.

## Checking the source package

```sh
mb analyze-project --project crates/memobits-core/packages/collections/project.toml --lib
```

This checks the source exports. Run the guide tests above for execution and
ownership coverage. `mb check --lib` also checks the binary Wasm ABI, which
cannot represent this package's generic exports (PE006).
