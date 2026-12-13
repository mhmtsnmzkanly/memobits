# List-backed collections

This local source package exports `Queue<T>`, `IntSet` and `IntMap<V>`.
It uses Core List storage in the consuming application's allocation mode.
The [guide manifest](../../examples/guide/project.toml) and
[collection tests](../../examples/guide/src/collections.mb) are a runnable
consumer. From the repository root, run

```sh
mb test --project examples/guide/project.toml collections::
```

## Using the embedded collections

The compiler includes this source. You can use `Queue<T>`, `IntSet` and
`IntMap<V>` without adding a dependency or writing a `use` declaration.
See the [standalone declarations in the guide](../../examples/guide/src/core_collections.mb).
A local type or explicit import with the same name takes priority.

When a collection crosses a module boundary, use the same type source on
both sides. For example, if a function returns a Queue from an explicit
dependency, import that same Queue in the caller. To switch to the embedded
type, remove the explicit Queue imports from both modules. The two types
have distinct identities even when their source code is identical.

Existing `alloc::List` and `alloc::Box` imports remain valid. The `alloc`
module does not export the collection library. For integer keys use
`IntSet` or `IntMap<V>` directly.

## Importing a queue from an explicit source dependency

For a project beside the `libraries` directory, add this dependency to
its project.toml. Adjust the relative path for other locations.

```toml
[dependencies.containers]
type = "source"
src = "../libraries/collections"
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
