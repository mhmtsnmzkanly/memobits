# Known language and engine limits

This page describes current limits and practical alternatives. See the
[language rules](rules.md) for required behavior, the
[feature inventory](feature-inventory.md) for implementation status and
[compiler research](../compiler/research.md) for measurements. Check the diagnostic message and source location because
a code can have several causes.

## Intentional rules and practical alternatives

| Situation | Current rule / alternative |
| --- | --- |
| A formula needs a loop or external data | Keep it in an ordinary function. A [constant function](rules.md#constant-functions) accepts one integer or boolean expression. Pass configuration values as arguments. |
| SE002 on parameter access or binding | Write `name: borrow T`, `name: share T`; receiver mode precedes self. Use `let x := value` or `let x: T = value`. |
| Record updates | The base in `Point { x: 4, ..base }` must be owned. Use an explicit copy when supported if the original must remain usable. Explicit fields evaluate before the base. |
| Interface members | An interface constant can use `Self` as its entire type. Interface parameters and method results can use `Self` for the implementing type. `Self<T>` is invalid. Select overlapping names with `cart.WithFee::total()`. |
| Struct defaults | A direct, non-generic function can use a [record literal](../../examples/guide/src/functions.mb) as an owned parameter default. For generic records or borrowed and shared parameters, construct a record first and pass it explicitly. For qualified generic literals, import the type before constructing it. |
| Bodyless types | Construct `type Token;` with `Token()`. `Token {}` is TE023. A type parameter named `Token` shadows the marker. Calling `Token()` then requires a `Construct` bound (TE007). An alias can construct the same value, but use the declared type name for associated functions such as `Token::make()`. |
| SE002 on enum syntax | Write `type State [Ready, Done]` without a declaration semicolon; not pub enum. |
| SE002 "syntax nesting is too deep" | Expressions, blocks, types and patterns nest at most 256 levels (`memobits_syntax::MAX_NESTING`). Every link of an operator, call, field or `else if` chain counts one level. Split the code into `let` bindings or helper functions. |
| TE015 on a generic function in `mb analyze FILE` | Standalone file checks have no module resolution and do not specialize generics. Check the code in a project with `mb check`. |
| Borrowed option payload | Use `let Some(x) := value else { return None; };` to keep a borrowed string payload. Postfix `?` propagates an owned payload. |
| Borrowed match result | A match arm cannot return a loan. Bind `let Some(line) := buf.view_str(0, n) else { return; };` in the surrounding scope. |
| Borrowing a constant | Bind a local first, for example `let bytes := CODE; sum(bytes.borrow())`. A constant expression has no stable local address. |
| Static files | Use a package-relative literal and a regular file of at most 64 MiB. [EmbeddedBytes](static-resources.md) supports internal by-value calls and checked reads. No handle export or mutable access. |
| Package calls in casts and tuples | With `use portable;` and `trigonometry::sin` selected in the manifest, `portable::sin(1.0) as i32` and `(portable::sin(1.0), true)` work directly. The namespace import does not expose unselected exports. |
| Missing names / extensions | For cross-module methods, use both `pub extend` and `pub fn`. Import required types or qualified modules; direct module imports activate their public extensions, while selective imports do not. Queue, IntSet, IntMap, Map and Set are available from Core when unshadowed. The same applies to KeyIdentity, KeySet, KeyMap, KeyEquality, EqSet, EqMap, ByteView, EmbeddedByteView and ByteCursor. Keep Core and explicit package types separate. Use pub fields for cross-module access. |
| List or Box storage | `List<T>` and `Box<T>` are in Core. Fixed mode uses a reusable bounded pool; known reachable `with_capacity` and Box requests are estimated when `fixed_heap_pages` is omitted. Integer literals and named `const` values can pass through immutable parameters and local aliases across direct calls. Bind arithmetic such as `10000 + 10000` to a `const` first. Forwarding analysis is bounded and does not resolve indirect calls, mutable values or arbitrary loops. Dynamic values or subsequent growth can still exhaust the pool. |
| Wrong error type | `T ! E` requires `Error` or an Error-derived type. See the [outcome rules](rules.md#3-types). |
| TE017 on call arguments | Match the parameter's access mode. A direct internal call can receive `make().borrow()` or `make().share()` for supported aggregate owners. Bind the owner first if the loan must outlive the call or the callee is a function value. |
| BE001 / TE022 | A moved owner is unavailable; field/index extraction does not implicitly move non-copyable values. Read by borrow, or use supported explicit replace/pop to take an owner. |
| BE005 | Overlapping live loans are rejected. Keep shared mutation exclusive and end read loans before moving or mutating the owner. Distinct constant indices can be disjoint; dynamic indices are conservative except for the two operands of `swap`, where same-collection dynamic indices are allowed and equal runtime indices are a no-op. |
| Spread and comprehensions | Use an expected `List<T>` type. Arbitrary sources have no compile-time length. Spreading borrowed owners into the new List is TE017. Project a copyable field or build a fresh owned element inside a comprehension. Bind a `concat` result to a local before yielding it. |
| List iteration / mutation | Non-copyable List elements are lent read-only; unbox requires an owned Box. Use a mutable place for push/pop/clear/insert/remove. |
| Numeric and text types | Use typed bounds and explicit supported numeric casts; match optional bytes before casting. Constant integer overflow is a compile error and dynamic overflow traps; use checked/wrapping/saturating methods when appropriate. UTF-8 bytes are not Unicode scalars. |
| Match syntax | Assignment needs a block arm; inspect enum variants with match. Payload-free enums are automatically `Copy` and `PartialEq`; payload enums need an explicit visible `PartialEq` implementation where admitted. |
| Test bodies | `mb check` checks tests by default. Ordinary `mb build` and `mb run` skip type checking test bodies, although syntax errors can still fail the command. Use `mb test` to run tests or `mb build --tests` to compile a test artifact. |
| Bounds on a generic type's parameter | Declare them on the type (`type Heap<T> where T: Ranked { ... } extend { ... }`); each instantiation selects the implementation visible where it is named, so a private `extend Job of Ranked` in the using module works. A `where T: Ranked` on a method that bounds the type's own `T` is resolved in the declaring module instead, and a caller's private implementation is not found (TE007). Selected generic method bodies count against the 256-instance budget. |
| User-defined collection keys | Core provides `KeyIdentity.key_id(borrow self) -> u32`, `KeySet<T>` and `KeyMap<K,V>`. Equal IDs define identity. For stable pairwise equality use `KeyEquality` with `Other = Self`, `EqSet` and `EqMap`. Lookup is linear. `KeyMap.take` removes and returns the stored pair. `KeyMap.read` lends the stored value to a `borrow fn(borrow V) -> R` reader for the duration of the call. `KeyMap.update` gives a `borrow fn(share V) -> R` writer exclusive access for one call. Neither operation returns a loan. Use `visit` to inspect entries. Mutating the collection during a visit is BE005. See the [collection implementation](../compiler/core.md#list-backed-core-collections). |
| HTTP | The `host::cli::http` [embedding adapter](../../crates/memobits-runner/README.md#http-adapters) must grant each GET destination. It has no inbound listener, redirect following or guest-supplied URL. The separate [native platform](../agents/native-platform-host.md) supports a policy-controlled `http-listen` route with `native-network`. |
| Custom host callbacks | The [embedding SDK](../../crates/memobits-runner/README.md) accepts numeric scalars or a unit return. The [native event host](../agents/native-platform-host.md) accepts standalone Core applications with the wire imports. Named directories and subprocesses require Unix. The [Web platform](../../crates/memobits-runner/web/platform/README.md) encodes bounded text and bytes as integers and delivers async results as later events. Large transfers require multiple bounded events. GPU programs come from trusted policy. The interactive browser adapter requires Core. Wasmtime Components support registered numeric callbacks through [`memobits:host/custom@1.0.0`](../../crates/memobits-host/src/wit.rs) and the [Component host bindings](../../crates/memobits-runtime/src/component_hosts.rs). Callbacks cannot return Promises or expose direct memory handles. |
| File access | Give the runner an explicit mapping per file. There is no directory listing, overwrite or append. `fs::read` requires growable memory. |
| Fixed allocation and process inputs | Use `args::count()` and permission queries. Both text getters require growable allocation. |
| Console imports in modules | Import `use host::cli::io;` in each module that needs console access. |
| Reassigning `Box<T>?` and `try` results | `head = f(head)` on a mutable `Box<T>?` and destructuring a heap-owning struct returned by `try ... else` are supported. The FW-07 bounded-memory regressions cover both forms. |

## Engine and tooling boundaries

- Internal calls can move records combining inline arrays, Lists, Boxes
  and owning tuples. The [dispatch example](../../crates/memobits-cli/tests/fixtures/owner_composition/dispatch.mb)
  uses two Lists of jobs inside an array and borrows a boxed depot.
  An independent limit still applies to the address space and frame size.
  For example, `array<u64, 536870912>` alone needs 4 GiB and fails with
  LE900 inside a record. The [editor](lsp.md) checks record layouts.
  Build the program to test stack usage and target-specific restrictions.
- External package and Component interfaces are bounded, versioned contracts,
  not unrestricted export of every internal type. See [package dependencies](package-dependencies.md)
  and the [Component contract](component-model-contract.md) for admitted
  parameters, results, nesting limits and cleanup.
- To run an artifact that requests console access, grant `--allow console`.
  The [CLI console](builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole)
  provides text and byte input. `read_line` needs `allocator = "growable"`. In fixed
  memory use `read_into` or `read_line_into` with a `share array<u8, N>`.
  The host does not validate those bytes. `buffer.view_str(start, end)`
  checks UTF-8 and lends the range as a `string`. Use
  `buffer.view_str_checked(start, end, validation.share())` with a mutable
  `Utf8Error` to obtain the error offset in the same pass. This view cannot be
  returned because `from` requires a `string` parameter as its source.
- The editor server has bounded navigation/completion and diagnostics; see
  [LSP](lsp.md). Check current formatter rules in [formatting](formatting.md).

## Remaining triaged gaps and deferred investigations

### Temporary owners (F04)

Temporary structs and boxed structs support owned, `borrow` and `share`
methods. A temporary List, including one in a Box, can be mutated with
methods such as `push` and `pop`. The owner stays alive through argument
evaluation and is released on completion or early exit.

| Operation | Current boundary and workaround |
| --- | --- |
| Call an owned method on nested Boxes | A by-value method consumes one Box level (TE017). For a `Box<Box<Point>>` result, use `unbox(make()).eat()` to remove the outer Box first. |
| Lend a temporary owner, field or element | Use `.borrow()` or `.share()` as an immediate argument to a direct internal call. Primitive fields and elements allow only `.borrow()`. For a stored loan, an indirect call or a string view, bind the owner first (TE017). |
| Assign to a temporary field or index | Bind the owner with `var` before assigning (TE006). |
| Read a temporary List | Direct calls, indirect calls and block results support `len()`, `capacity()` and primitive `get(i)`. The List stays alive through index evaluation. Bind the result before lending it to an indirect call. |
| Call a temporary or projected receiver | Read-only methods support forms such as `make_map().len()` and `h.borrow().map.len()`. Fresh owned temporaries can receive `share self` methods. Named immutable owners and borrowed projections cannot be mutated (BE005). Exclusive projections retain the source loan's access rights. |
| Move a field | Reference-free temporary structs, tuples, nested Boxes and a temporary List index support moves such as `bag().items[i].name`. Named owners and fixed-array elements remain protected (TE022). Use whole-owner destructuring or `replace` on a mutable place. |

See the [temporary owner tests](../../crates/memobits-cli/tests/f04_temporary_fields.rs),
[List receiver cases](../../crates/memobits-cli/tests/cli_cases/lists.rs)
and [bounded-memory tests](../../crates/memobits-cli/tests/fw07_memory_stability.rs).

### Overlapping loans (BE005)

For overlapping indexed loans, BE005 explains when the compiler cannot
prove the indices select distinct elements. Separate the two loan lifetimes
or use distinct constant positions when possible.
For two dynamic List positions, [portable update_pair](../../crates/memobits-core/portable/README.md#3-checked-pair-access) checks indices before lending both elements.

The compiler can distinguish `xs[i].a` from `xs[j].b` even if `i` and `j`
might be equal. It rejects conflicting loans of `xs[i]` and `xs[j]` unless
they are the two operands of `swap`. A whole-owner loan covers all its
fields. Closures capture whole variables, and enum variants share payload
storage. See the [loan tests](../../crates/memobits-analysis/tests/disjoint_loans.rs).

### Diagnostics after errors (F38)

Project checks and the language server can report ownership errors in
independent functions after a type error. An invalid body skips that body.
An invalid declaration also skips dependent declarations and bodies.
A shadowing local, a same-named function in another module or a method
on a different receiver can still be checked. Imported aliases and public
re-exports refer to the original declaration. See the
[recovery tests](../../crates/memobits-cli/tests/check_cli.rs).

Syntax errors, name-resolution errors and type errors without a source
location still block ownership analysis. Recovery requires validated IR and
can stop after four lowering attempts. No artifact is emitted when checking
fails.

### Tuple ownership (F39)

Destructure a whole named owner. A tuple may be the only owning field of
a record, and a record may be the only owning element of a tuple. Each
sibling still needs a supported layout and a valid move. For example,
`let t := (label().text, 42);` moves a field out of a fresh temporary.
Replacing `label()` with a live named record would be a partial move
(TE022). A consuming method can move a direct field of `self`.
The [guide](../../examples/guide/src/tuples.mb) covers nested projection
such as `pair.0.0` and transfer through block results.

### Numeric inference in match arms (F40)

A leading untyped numeric arm can use context from a later typed arm.
Ambiguous expressions retain their default type. Give deeply nested
expressions an explicit result type or numeric suffix.

### Reporting a problem

For a new report include the source, manifest, exact compiler commit,
command, full diagnostics, expected behavior and a minimal reproduction.
Distinguish an intentional restriction, an unshipped accepted feature,
and an actual defect. Avoid disabling borrow or backend validation to
work around a reported gap.

## Open boundaries

- Borrowed String Option results are available for internal functions with an
  explicit `from` source, including function-value calls and branch joins.
  Nested options and selected wrappers such as
  [a record with a view field](../../examples/guide/src/text.mb) preserve
  the source loan in source and core Wasm. Arbitrary reference fields and
  mutable view results remain unsupported.
  A partial update of a view array or a record with multiple views can
  keep the overwritten source borrowed through the aggregate's last use.
  Use explicit elements such as `[text.view(0, 1), text.view(0, 1)]`
  when a repeat initializer would reuse a live descriptor and trigger BE005.
  See the [view update examples](../development/language-checks.md#arrays-and-records-with-multiple-views).
  Library Components copy borrowed views into owned WIT options, including
  nested chains, with canonical cleanup. Binary package core Wasm calls use
  versioned source metadata and rehome nested Option descriptors to the
  caller's original String, including record fields, fixed arrays, and a
  selected custom enum payload. Untyped raw Wasm conventions remain open.
- [Component host imports](component-model-contract.md#host-imports-v1)
  include text, byte buffers, named file operations, arguments, environment,
  clocks, random samples, HTTP bodies and registered callbacks. HTTP and
  callbacks require an embedding application. A single sized console read
  is limited to 16 MiB in a Component.
- [Component package links](component-model-contract.md#linking-local-packages)
  pass scalars directly and copy owned strings, lists, arrays, records and
  enum payloads between isolated packages. Use internal source or a Core
  build for supported borrow, share and borrowed-result signatures.
- The [MEM-01 acceptance review](../compiler/core.md#mem-01-acceptance-review)
  records the tested allocation and ownership boundaries. `KeyIdentity` uses
  a `u32` projection. Use `KeyEquality` for pairwise comparison. Neither API
  provides general hashing.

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
