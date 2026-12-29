# Language quick reference

See the [built-ins and standard operations](builtins-and-stdlib.md),
[language rules](rules.md), [runnable guide](../../examples/guide/README.md)
and [known limits](known-limits.md). Snippets are illustrative fragments unless
a complete program is shown. The linked guide contains executable tests.

## Minimal program

```text
fn main() -> i32 ! Error {
    Ok(42)
}
```

Set `[package]` in project.toml with `name = "hello"` and
`[host.cli]` with `entry = "main::main"`; put the program in `src/main.mb`.

| Purpose | Current spelling |
| --- | --- |
| Immutable / mutable binding | `let n := 1;` / `var n := 1;` |
| Grouped bindings | `let a := 1, b: i32 = a + 1;` or `var x := 1, y := 2;`, evaluated left to right |
| Multiple assignment | `a, b = b, a;` evaluates all values first. Destinations must be disjoint. |
| Postfix update | `n++;` or `values[i]--;` as a statement, equivalent to `+= 1` or `-= 1` |
| Explicit type | `let n: u32 = 1;` (not `:=`) |
| Grouped constants | `pub const { W: i32 = 40, H: i32 = 16 };` shares visibility. Omit `pub` for private names. |
| Constant function | `const fn twice(n: u32) -> u32 { n * 2 }` and `const SIZE: u32 = twice(21);` |
| Module constant | `const N: u32 = 4;`; `const T: array<u8, N> = [1, 2, 3, 4];` |
| Numeric constants | `u8::MAX`, `i64::MIN`, `f32::EPSILON`, `f64::PI`, `f64::TAU` retain the named type. |
| Associated constant | `extend Color { const Cyan: Self = Self::Custom(0x00FFFF); }` or `const Cyan := Self::Custom(0x00FFFF);` inside the extension. Use `Color::Cyan` as a value or pattern. |
| Function / tail result | `fn inc(n: i32) -> i32 { n + 1 }`. In `fn f() -> i32 defaults 42 { return; }` the fallback runs on a valueless exit. |
| Direct call | `fn add(a: i32, b: i32 = 1) -> i32 { a + b }`. Both `add(41)` and `add(b: 2, a: 40)` return `42`. Positional arguments come first. |
| Branch | `if n > 0 { 1 } else { 0 }` |
| Conditional pattern | `if let Some(n) := item { use_number(n); }` or `if var Some(n) := item { n++; }` |
| Pattern binding | `let Some(n) := item else { return 0; };` binds `n` after the statement. Use `var` for a mutable local. |
| Repeated pattern | `loop let Some(item) := items.pop() { process(item); }` stops at `None`. Use `loop var` for mutable bindings. |
| Integer range patterns | `match n { 0..10 => 1, 10..=20 => 2, _ => 0 }` checks coverage and rejects unreachable arms. |
| Loop | `loop { if done { break; } }`; `loop if cond { ... }`; `loop i in 0..5 { ... }` |
| Indexed iteration | `loop i, value in items { ... }` binds the zero-based `u32` index and element of an array or List. |
| Range values | `let r: Range<i32> = 1..6;` or `let closed: RangeInclusive<u8> = 254..=255;` with fields `start` and `end`. |
| Loop ordinal | `loop_counter` reads the current zero-based `u32` body entry, including in reversed loops. |
| Collection membership | `letter in tried` and `byte not in reserved` search primitive Lists or numeric and boolean arrays. |
| Range membership | `x in 0..width && y in 0..height` or `x in valid` with a named range. |
| Range modifiers | `loop i in 1..9 step 3 reversed { ... }` visits 7, 4, 1. Both modifiers are optional. |
| Labelled loop | `loop outer: { loop { break outer; } }` or `continue outer;` inside the body |
| Record | `type Point { x: i32, y: i32 }`; `Point { x: 1, y: 2 }` or `Point { x, y }` |
| Mixed owners | `type Depot { order: array<u32, 2>, lanes: array<List<Parcel>, 2> }`. Use a whole move, `pop`, or `replace` to transfer ownership. See [the guide](../../examples/guide/src/ownership.mb). |
| Nested tuple access | `pair.0.1` reads the second slot of the first tuple. Destructure the whole tuple to move out named owners. |
| Record update | `Settings { volume: 80, ..settings }` consumes the base. Calls such as `..Settings::default()` and `..load()?` also work. |
| Contextual unit variant | `let state: State = Ready;` or `state == Ready` when the enum type is known. |
| Contextual payload | `let shape: Shape = Circle(4);` or `match shape { Circle(r) => r, _ => 0 }` |
| Contextual record | `let p: Point = { x: 42, y: 0 };` uses the expected type. `let p := { x: 42 };` makes an anonymous record. |
| Field default | `type Settings { retries: i32 = 3 }` and `let s := Settings {};` evaluate an omitted field per instance. |
| Bodyless type | `type Token;` and `let t := Token();` create a nominal type and an owned value. |
| Explicit constructor | Define `fn construct(...) -> Self` in an extension, then call `Player(level: 2)`. For `Self ! E` use ordinary error handling such as `Age(input)?`. |
| Generic constructor | `use core::ops::Construct;` and `extend Player of Construct { fn construct() -> Self { Player {} } }` enable `fn make<T>() -> T where T: Construct { T() }`. |
| Enum | `type State [Ready, Done]`; `State::Ready` (no trailing declaration semicolon; payload-free enums are `Copy` and `PartialEq`) |
| Derived error | `type MyErr: Error { pub detail: u32 }`; `Err(MyErr { code: 1, detail: 2 })` |
| Interface & extend | `interface Draw { fn draw(borrow self); }`; `extend Pt { ... }`; `extend Pt of Draw { ... }` (`Self`); `fn make(x: i32) -> Self` without `self` is an associated function, called `Pt::make(1)` |
| Qualified members | Inside `extend Cart`, use `type Price::Amount = i32;` and `fn Price::total(borrow self) -> i32 { self.price }`. Select it with `cart.Price::total()` or `cart.total() of Price`. |
| Interface method | `interface Merge { fn merge(self, rhs: Self) -> Self; }` binds both occurrences to the implementing type. |
| Interface constant | `interface Bounded { const Min: Self; }` requires `const Bounded::Min := Self { points: 0 };` inside the extension. Read `Score::Bounded::Min` or `T::Bounded::Min` with `where T: Bounded`. |
| Generic interface | `interface Convert<T> { fn convert(borrow self) -> T; }` accepts separate implementations of `Convert<i32>` and `Convert<f32>`. Select `x.Convert<i32>::convert()` or `x.convert() of Convert<i32>`. |
| Generics & bounds | `fn f<T, const N: u32>(x: array<T, N>) where T: Draw`, `type Boxed<T> where T: Draw { ... } extend { ... }` |
| Function & closure | `fn(i32) -> i32`, `var fn() -> u64`; `fn(x) => x + 1`; `fn(x: i32) -> i32 { ... }` |
| Alias / tuple / array | `type Row = array<i32, 3>;`; `(1, true)`; `[1, 2, 3]` |
| Optional / result | `i32?`, `i32 ! Error`, `i32 ?! Error` |
| Optional fallback | `value ?? 42` unwraps one level and evaluates `42` only on `None`. Use spaces around `??`. |
| Optional assignment | `timeout ??= 30;` stores `Some(30)` only when the mutable optional is empty. Keep all three characters of `??=` together. |
| Optional access | `branch?.leaf?.value`, `branch?.leaf?.add(2)`, `n.checked_mul(10)?.checked_add(digit)`. An absent receiver skips the access and its arguments. |
| Heap box (Core) | `let b: Box<T> = Box(value);`; `let v := unbox(b);` (`use alloc::Box;` remains accepted) |
| Import / re-export | `use model;`, `use model::Point;`, `pub use math::double as twice;`. Core `List` and `Box` need no import. |
| Method receiver | `fn inspect(borrow self)`; `fn update(share self)` |
| Expression body | `fn twice(x: i32) -> i32 => x * 2;` also works for methods. The final semicolon is optional. |
| Repeated array | `let bytes: array<u8, 16> = [0; 16];` or `[value; N]` with a const generic length. |
| Grouped imports | `pub use geometry::{Point as Pixel, Rect};` re-exports both names. Omit `pub` to keep imports local. |
| Test | `test fn arithmetic() { assert(2 + 2 == 4); }` |
| Local dependencies | Set `type`, `path` and `import` under `[dependencies.alias]`. [Memory selection](package-dependencies.md#dependency-memory) defaults to `auto`. |
| Component hosts | Check the [host interfaces](component-model-contract.md#host-imports-v1) before building with `mb build`. |
| HTTP | With an [embedded transport](builtins-and-stdlib.md#scoped-http), call `http::start(7)`, poll the handle, read the completed body and close the handle. |
| App callbacks | Declare [custom functions](builtins-and-stdlib.md#custom-host-functions) in `[host.cli.custom]`, request `custom` and call `custom::record(42)` after `use host::cli::custom;`. |
| CLI samples | For [clocks and randomness](builtins-and-stdlib.md#clocks-and-randomness), use `time::unix_ms()`, `time::elapsed_ns()` or `random::next_u32()` with separate grants. |
| CLI files | Grant [named files](builtins-and-stdlib.md#named-files) with `--allow-read source=input.txt --allow-write report=output.txt`. Use `fs::read("source")` and `fs::create("report", "hello")`. |
| CLI inputs | Request [args and env](builtins-and-stdlib.md#process-inputs) under `[host.cli]`. Use `args::get(0)` and `env::get("MODE")` with `--allow args --allow-env MODE -- hello`. |
| CLI console | Request `permissions.required = ["console"]` under `[host.cli]`, import [console](builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole) with `use host::cli::io;`, call `io::write_i32(42);` and run with `--allow console`. |
| Interpolation | `"{n + 1:04} {label.len()}"` evaluates expressions left to right. Escape braces as `{{` and `}}`. |
| CLI streams | `io::write_error("message");` writes stderr. `io::write_byte(255); io::flush(1);` writes raw stdout. Use `--exit-code` to omit the development result. |
| Line input | `read_line() -> string?;` needs `allocator = "growable"`. `read_line_into(buffer: share array<u8, 64>) -> i32;` works in either memory mode. |

## Ownership, collections and outcomes

```text
fn read(p: borrow Point) -> i32 { p.x }
fn update(p: share Point) { p.x = 42; }
```

For a mutable record, `increment(p.count.share())` lends the primitive
field for one call to a `share` parameter. The same applies to tuple slots
and indexed elements. The exclusive loan cannot be stored.

Use `read(p.borrow())` and, for a mutable owner, `update(p.share())`. String
literals can also be passed directly to a `borrow string` parameter. An owned
aggregate call result can be lent to a direct internal call with
`make().borrow()` or `make().share()` for the duration of that call.
The access mode follows the colon in named parameters. A bare type is owned;
primitives and payload-free enums copy, but other owners move. Do not implicitly move a field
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

In an expected List position, `[0, ..values, 9]` appends the values in
order. `[loop n in 0..4 { n * n }]` builds a List of squares. Use
`continue` to skip an element or `break` to stop early.

Use `loop item in items` for arrays and Lists. For queues and sets call
`items.visit(fn(item) => true)`. For maps use `map.visit(fn(k, v) => true)`.
The callback borrows the entries in insertion order. Returning `false`
stops the visit and makes the method return `false`.

Test an optional or result without moving it
with `is_some()`, `is_none()`, `is_ok()` and `is_err()`; read the payload with
`match`, `try expr else { ... }` or postfix `expr?` (which returns `None` or
`Err(e)` when the enclosing result type is compatible). An ordinary enum
cannot be the error type of `T ! E`; use Error or a supported derived error.
Integer literals default to i32 and floating literals to f64 without other
type context; explicit numeric suffixes (`1u64`, `0xFF_u8`, `1.5f32`, `0u32..6`)
fix a literal's type directly. `1.5f` is short for `1.5f32`. Use explicit numeric `as` casts, `char as u32`
to extract a Unicode scalar's code point, and `char::from_u32(code)` for `char?`.

For public names across modules use `pub`; fields need their own visibility.
Import a module directly to activate its public extensions; selective symbol
imports alone do not activate them. See the guide's
[numbers](../../examples/guide/src/numbers.mb),
[collections](../../examples/guide/src/collections.mb),
[ownership](../../examples/guide/src/ownership.mb) and
[outcomes](../../examples/guide/src/enums_outcomes.mb) modules.

Core supplies [ByteView and ByteCursor](../../crates/memobits-core/byte-io.md)
without a package dependency or import.
For a four-byte array, write `let view: ByteView<4> = ByteView::all();`,
then `var cursor := view.cursor();`. A call such as
`cursor.read_u16_be(data.borrow())` returns an optional value.
A failed read or write leaves the position unchanged.
Use `view.slice(1, 3)` for a checked relative subrange and `view.is_empty()`
for a zero-length test. For [embedded files](static-resources.md), write
`let logo := embed_bytes("assets/pixel.png");` and read `logo.byte_at(0)`.
Use `EmbeddedByteView::all(logo).copy_to(logo, out.share(), 0)` for a fixed byte array. Check the returned boolean before consuming the destination.
Use `text.try_push_str(suffix)` on a `var` string or direct `share string`
parameter to handle failed growth without changing the text. `push_str`
traps if growth fails. Both require a separate borrowed suffix.
The [portable package](../../crates/memobits-core/portable/README.md) adds
bounded JSON and binary operations, hash tables, error context and UTC.

Use `embed_text("assets/config.json")` for compile-time UTF-8 validation.

## Command line

With the `mb` executable on PATH, run from a project directory:

```sh
mb check
mb fmt --check
mb test
mb run
mb build --core --output app.wasm
mb run app.wasm
mb run --engine wasmtime app.wasm
```

Use `mb fmt` to apply canonical formatting. `mb check` includes test bodies.
Use `mb build --tests` for a test artifact. An ordinary application build
skips type checking test bodies and excludes them from the artifact. Supply
`--allow console` to run or test a target requiring the console.
Components require a Wasmtime-enabled CLI. See the [CLI reference](../../crates/memobits-cli/README.md)
for options and the [guide commands](../../examples/guide/README.md) for a
source/core/Component example.

## Asynchronous tasks

[Owned tasks](rules.md#owned-asynchronous-tasks) support private
`async fn` bodies with default u32 pairs or [typed requests and children](rules.md#typed-requests-and-child-tasks) via `using(Query, Reply)` and `let n: u32 = await task child(2);`. Use `poll(None)`,
`poll(Some((ticket, reply)))` and consuming `cancel()`. The caller schedules
the next turn. [Structured tasks](rules.md#cooperative-control-flow)
support `if await request`, `loop if await request` (boolean replies) and `return await request;`. Resume `Yielded` with `poll(None)`.
Use `(await key)` in eager operands, `loop x in values` over an immutable
owned primitive List, and `return await task countdown(n - 1);` for a
self tail call. Before a later await, a direct call to a non-generic function
in the same module can save an explicitly declared primitive result.
For other calls, bind the result first or use a supported numeric cast.
A numeric local's compound update reads its old value before the request.
See [the suspended update](../../examples/guide/src/functions.mb). See [ordered_reads, survey, local_walk and countdown](../../examples/guide/src/functions.mb).
