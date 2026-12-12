# Language quick reference

Current executable syntax, checked against the December 2026 Phase F baseline.
This is a compact reference, not a new specification. See the
[builtins and standard operations](builtins-and-stdlib.md),
[accepted decisions](decisions.md), [runnable guide](../../examples/guide/README.md)
and [known limits](known-limits.md). Snippets are illustrative fragments unless
a complete program is shown; the linked guide contains executable tests.

## Minimal program

```text
fn main() -> i32 ! Error {
    Ok(42)
}
```

Set `[package]` in project.toml with `name = "hello"` and
`entry = "main::main"`; put the program in `src/main.mb`.

| Purpose | Current spelling |
| --- | --- |
| Immutable / mutable binding | `let n := 1;` / `var n := 1;` |
| Explicit type | `let n: u32 = 1;` (not `:=`) |
| Module constant | `const N: u32 = 4;`; `const T: array<u8, N> = [1, 2, 3, 4];` |
| Function / tail result | `fn inc(n: i32) -> i32 { n + 1 }`; `fn f() -> i32 defaults 42 { return; }` evaluates the fallback on a valueless exit |
| Branch | `if n > 0 { 1 } else { 0 }` |
| Loop | `loop { if done { break; } }`; `loop if cond { ... }`; `loop i in 0..5 { ... }` |
| Record | `type Point { x: i32, y: i32 }`; `Point { x: 1, y: 2 }` |
| Enum | `type State [Ready, Done]`; `State::Ready` (no trailing declaration semicolon; payload-free enums are `Copy` and `PartialEq`) |
| Derived error | `type MyErr: Error { pub detail: u32 }`; `Err(MyErr { code: 1, detail: 2 })` |
| Interface & extend | `interface Draw { fn draw(borrow self); }`; `extend Pt { ... }`; `extend Pt of Draw { ... }` (`Self`); `fn make(x: i32) -> Self` without `self` is an associated function, called `Pt::make(1)` |
| Generics & bounds | `fn f<T, const N: u32>(x: array<T, N>) where T: Draw`; `type Boxed<T> where T: Draw { ... }` |
| Function & closure | `fn(i32) -> i32`, `var fn() -> u64`; `fn(x) => x + 1`; `fn(x: i32) -> i32 { ... }` |
| Alias / tuple / array | `type Row = array<i32, 3>;`; `(1, true)`; `[1, 2, 3]` |
| Optional / result | `i32?`, `i32 ! Error`, `i32 ?! Error` |
| Heap box (Core) | `let b: Box<T> = Box(value);`; `let v := unbox(b);` (`use alloc::Box;` remains accepted) |
| Import | `use alloc::List;`; `use model;`; `use model::Point;` |
| Method receiver | `fn inspect(borrow self)`; `fn update(share self)` |
| Test | `test fn arithmetic() { assert(2 + 2 == 4); }` |
| Build & host FFI | `[build] alloc = false`; `[host] profile = "cli"`; `extern fn read_scalar() -> u32;`; `extern fn write_str(text: string);`; `extern fn read_line() -> string?;`; `extern fn read_line_into(buffer: share array<u8, 64>) -> i32;` |

## Ownership, collections and outcomes

```text
fn read(p: borrow Point) -> i32 { p.x }
fn update(p: share Point) { p.x = 42; }
```

Use `read(p.borrow())` and, for a mutable owner, `update(p.share())`. String
literals can also be passed directly to a `borrow string` parameter. An owned
aggregate call result can be passed to a direct internal `borrow` parameter
with `make().borrow()` for the duration of that call.
The access mode follows the colon in named parameters. A bare type is owned;
primitives copy, but aggregate owners move. Do not implicitly move a field
or indexed element out of its parent. For supported places, use
`replace(place, value)` or `swap(a, b)`; same-collection dynamic indices are
supported, and equal runtime indices make `swap` a no-op.

```text
// Core List works with either alloc setting.
fn count() -> u32 {
    var items: List<u32> = List::with_capacity(8);
    items.push(42);
    items.capacity() // total slots including occupied ones
}
fn unwrap(value: i32?) -> i32 {
    match value { Some(n) => n, None => 0 }
}
```

`pop()` returns an optional value; `insert(i, x)` and `remove(i) -> T` mutate at
a checked `u32` index (shifting elements and trapping on out-of-range indices).
`reserve(additional)` grows capacity without changing length; `shrink()` releases
unused capacity (and releases storage for an empty List). `try_reserve(additional)`
returns `false` without changing the List when the allocation cannot be served.
`try_push(value)` returns `None` after appending or `Some(value)` when the
List cannot grow, preserving the rejected value.
Test an optional or result without moving it
with `is_some()`, `is_none()`, `is_ok()` and `is_err()`; read the payload with
`match`, `try expr else { ... }` or postfix `expr?` (which returns `None` or
`Err(e)` when the enclosing result type is compatible). An ordinary enum
cannot be the error type of `T ! E`; use Error or a supported derived error.
Integer literals default to i32 and floating literals to f64 without other
type context; explicit numeric suffixes (`1u64`, `0xFF_u8`, `1.5f32`, `0u32..6`)
fix a literal's type directly. Use explicit numeric `as` casts, `char as u32`
to extract a Unicode scalar's code point, and `char::from_u32(code)` for `char?`.

For public names across modules use `pub`; fields need their own visibility.
Import a module directly to activate its public extensions; selective symbol
imports alone do not activate them. See the guide's
[numbers](../../examples/guide/src/numbers.mb),
[collections](../../examples/guide/src/collections.mb),
[ownership](../../examples/guide/src/ownership.mb) and
[outcomes](../../examples/guide/src/enums_outcomes.mb) modules.

## Command line

With the mb executable on PATH, run from a project directory:

```sh
mb check
mb fmt --check
mb test
mb run
mb build --output app.wasm
mb run app.wasm
mb exec app.wasm
```

Use `mb fmt` to apply canonical formatting. Build with `--tests` for a test
artifact; an ordinary application build excludes tests. Supply
`--project project.toml` to run/exec an artifact requiring host imports.
`exec` requires a Wasmtime-enabled CLI. See the [CLI reference](../../crates/memobits-cli/README.md)
for options and the [guide commands](../../examples/guide/README.md) for a
source/core/Component example.
