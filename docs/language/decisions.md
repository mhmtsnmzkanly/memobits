# Accepted Design Decisions

This document records accepted language and project direction, including the
dated decisions and implementation checkpoints below. It is not the status
catalog: for shipped behavior and current limits, use the
[roadmap](../roadmap.md). Older sections are retained as decision history;
later dated checkpoints supersede earlier wording when they conflict. Syntax
examples are normative only where explicitly stated; unresolved API spellings
remain proposals.

The per-slice implementation records that used to follow each decision (the
"Shipped ... details" sections) live in
[implementation details](../compiler/implementation-details.md).

## Explicit generic call arguments (implemented 2026-12-05)

Generic free functions and generic methods may receive explicit
arguments in postfix form, for example `identity<i32>(value)` or
`array_width<u8, 4>(items)`. Arguments follow declaration order and must
specify every type and const parameter; the compiler checks each argument's
kind and seeds ordinary call inference with the supplied bindings. Calls with
no explicit list retain inference. To keep `<` comparisons unambiguous, the
callee and opening `<` must be adjacent; `value < 4` remains a comparison.
Interface methods and their `extend T of I` implementations may declare their
own type/const parameters and `where` bounds. Interface and implementation
signatures must agree on parameter kinds, method bounds, receiver access, and
alpha-equivalent parameter/result types. The selected implementation is
specialized at each `of Interface` call using the same inference and evidence
rules as a generic inherent method.

## Nested associated type projections (implemented 2026-12-05)

A generic parameter may project through multiple associated types using an
explicit interface/name pair at each step: for example,
`T::Outer::Element::Inner::Item`. The first pair resolves through the selected
bound evidence for `T`; each later pair resolves through selected bound
evidence or a visible implementation for the concrete type produced by the
previous associated type. `T::Name` and `T::Interface::Name` remain available for a single
projection. Further shorthand is not inferred: every nested step names its
interface. Missing, private, or ambiguous steps are type errors.

## Bounds on projected associated types (implemented 2026-12-05)

Generic function, method and nominal type `where` clauses may constrain an
associated projection, for example
`where T::Outer::Output: Measure, T: Outer`. The base bound is required for
each explicit projection step and is processed before the projected bound,
regardless of source order. Its selected evidence is forwarded into generic
calls and can resolve further associated projections such as
`T::Outer::Output::Measure::Code`. Associated types do not need to declare
their own interface bounds. Bounds on a bare `T::Name` projection remain
subject to the existing uniqueness and evidence checks.

## Mutable function payloads in consuming matches (implemented 2026-12-05)

When a consuming `match` binds a `var fn(...)` enum payload, that binding is a
mutable local because the match owns the payload and moves it into the arm.
This permits calls that mutate the closure environment and preserves the
payload's ownership cleanup. A borrowing or projected in-place match does not
grant mutation; its payload binding remains read-only.

## Conditional loops: `loop if` (accepted 2026-12-07, shipped in FW-05)

A loop with a condition is written with the existing `loop` keyword and `if`:

```memobits
loop if count != 4 {
    count += 1;
}
```

- **Form.** `loop if <bool expression> { ... }`. The keyword after `loop`
  selects the form: `{` is the unconditional loop, `<name> in <iterable>` is
  the range and collection loop, `if` is the conditional loop. No new reserved
  word is introduced and there is still no `while`.
- **Evaluation.** The condition has type `bool` and is evaluated before every
  iteration, including the first; a false condition on entry runs the body zero
  times. Loans taken by the condition end at their last use, as in `if`.
- **Control flow.** `break` and `continue` behave as in `loop`. The loop is
  a statement and yields no value. Unlike a bare `loop` without a reachable
  `break`, it can complete normally, so it is not a diverging loop.
- **Negation.** A stop condition is written `loop if !done`. `loop until` and
  `loop when` are not adopted; they would be second spellings of the same form.
- **Not decided.** The one-time `after` block (natural completion without
  `break`), labelled loops and `defer` stay open (ideas, IDEA-NOTE-L06/L08/L10).
  Binding forms such as `loop let v := e if cond` are not part of this decision.
- **Status.** Shipped in FW-05 (`StatementKind::LoopIf`, guide tests in `examples/guide/src/numbers.mb`). See [LANG-09](feature-inventory.md).

## Review of pending language ideas (2026-12-07)

The owner reviewed the pending and idea-stage list against evidence from 23
interactive stress-test programs. Accepted items are language or tooling
direction only; none is implemented except LANG-16, the FW-02b part of
LANG-13, LANG-15, the FW-02d part of COL-08 (`List::remove`/`List::insert`),
and TOOL-04 (`write_str`), which have shipped (see the
[feature inventory](feature-inventory.md)). Code samples below are proposals.

**Accepted (inventory rows in parentheses):**

- Payload-free enums are automatically `Copy` and `PartialEq` (LANG-10; shipped in FW-03b, 2026-12-08; enums with any payload keep move semantics and need a `PartialEq` implementation).
- Associated functions without `self` in inherent `extend` blocks, `Type::name(...)` (LANG-11; shipped in FW-03a, 2026-12-08; a trailing or standalone `extend` of a type declared in the same module; `extend ... of Interface` and interfaces still need a receiver).
- A `string` literal can be passed to a `borrow string` parameter (LANG-12; shipped in FW-03c, 2026-12-08; literals only, other temporaries and `share string` parameters are unchanged).
- `char as u32`, `char::from_u32`, and numeric literal suffixes (LANG-13; `char as u32` and numeric literal suffixes shipped in FW-02b, 2026-12-08; `char::from_u32` shipped in FW-03d, 2026-12-08 as a built-in associated function of `char`).
- Postfix `?` as sugar for `try ... else { return ... }` (LANG-14; shipped in FW-05).
- Module-level `const` arrays (LANG-15; shipped in FW-02c, 2026-12-08; copy scalars and nested const arrays up to 4096 total elements, depth 8, expression depth 64).
- `is_some`, `is_none`, `is_ok`, `is_err` (LANG-16; shipped in FW-02a, 2026-12-08).
- `List::remove` and `List::insert` (COL-08; shipped in FW-02d, 2026-12-08), and dynamic-index `swap` on Lists and arrays (shipped in FW-04b, 2026-12-09; equal runtime indices are a no-op).
- `write_str(string)` in the CLI host profile (TOOL-04; shipped in FW-06a, 2026-12-08; binds as `extern fn write_str(text: string);` or `extern fn write_str(text: borrow string);` over `(ptr, len)` with zero guest allocation and works with `[build] alloc = false`).
- Console line input beyond `read_scalar` (owner-requested; shipped in FW-06d, 2026-12-08, outside the 2026-12-07 review list): `extern fn read_line() -> string?;` returns an owned line without its `\n` or `\r\n` (`None` at EOF, alloc layer, invalid UTF-8 is a host error). It is a body-less host import whose generated wrapper reserves the storage from the guest allocator after the host reports the length, so the host never allocates in guest memory. For `[build] alloc = false`, `read_into(buffer: share array<u8, N>) -> u32` and `read_line_into(buffer: share array<u8, N>) -> i32` fill a caller buffer with raw bytes (`0` / `-1` at EOF); a line longer than the buffer is an error, never a silent truncation, and the host does not validate UTF-8. `buffer.view_str(start, end) -> (borrow string)?` then borrows a validated range as a `string`. Limits: a view cannot be returned from a function yet (`from` sources must be `string` parameters) and `N` is fixed per `extern fn` declaration.
- Engine corrections for whole-struct `share`/`borrow` with List fields and
  repeated `share` in loops (OWN-08).
- Tooling: diagnostic hints, formatter fixed point, stdin-tested examples
  (TOOL-05 to TOOL-07), and a one-page cheat sheet with a curated "known limits"
  document (roadmap).

```memobits
// Proposed, not supported yet
pub type TargetState [Unknown, Miss, Hit, Sunk]
let code := 'w' as u32;                                  // LANG-13
let first := words.get(0)?;                              // LANG-14
```

**Kept as is:** `T ! E` keeps requiring an `Error`-derived `E` (OUT-02); the
`i32` overflow trap and the `--project` requirement for artifacts with host
imports stay, and their diagnostics should improve.

**Not adopted** (recorded in [rejected alternatives](../ideas/rejected-alternatives.md)):
grouped bindings (L04), multiple assignment (L05), `defer` (L10), refinement
types (L11), the property/accessor system (L12), and `loop until` (L07).

**Deferred** (stay in the [idea notebook](../ideas/README.md)): `after` blocks,
named/default arguments, labelled loops, stepped and reversed ranges, `?.`,
spread, comprehensions, borrow/share blocks, `@no_alloc` effects, tasks,
`on_panic`, and Map/Set/Queue (after LANG-10).

## Project and build

The [host profile manifest design](../ideas/host-profiles.md) is a historical future-schema
proposal for per-host entry points, interfaces, and artifact settings. The
implemented manifest and current status are documented in the [project
crate README](../../crates/memobits-project/README.md) and [roadmap](../roadmap.md).

- The project is a Rust workspace with crates under `crates/`; implementation
  begins with project discovery/configuration and diagnostics.
- The default manifest is `project.toml`. `--project PATH` selects another
  manifest. Unless configured otherwise, sources are rooted at `./src`.
- CLI execution and portable Wasm output are the target; begin with compile and
  run. Reconsider a separate interpreter after measuring costs.
- Project identifiers, diagnostics, comments, and published docs use English.
- Package metadata and application entry belong under `[package]`. Source files
  map to modules by path; compile reachable dependencies from selected roots.
- Source imports use `use`. `pub` permits cross-module visibility; declarations
  without it are module-private. The manifest `[export]` table maps external
  names to public internal definitions; exporting private definitions is an error.
- `[prelude]` maps automatically available short names; no extra `use` is needed.
- Dependency selection is the required `import` field. `import = []` selects all
  public exports. Dependencies may be local or remote Wasm artifacts. Source dependencies identify manifest-bearing packages. Container details and
  transitive distribution rules remain open. Remote fetching is deferred.
- `external = true` keeps a dependency as a separate artifact; `false` bundles it
  with application output. Omission means `false`. Application and library
  builds have separate roots; library output excludes unrelated entry code.
- Package dependency cycles are rejected. Stable ABI is a later goal, not an
  experimental-stage guarantee. Cross-language calls follow the core language.

## Bindings, values, and control flow

- `let` bindings cannot be reassigned or mutated through; `var` bindings can
  change while retaining their type. Bindings require an initializer. `:=`
  infers a type; `:` introduces an annotation. Shadowing creates a new binding.
- Owned assignment and owned function parameters transfer ownership of
  aggregate values: arrays, field-based types, enums, and later collections and
  strings. Primitive values (integers, floats, `Bool`) are copied implicitly:
  binding, assigning, passing, or returning one leaves the source usable, and a
  primitive element or field may be read into an owned position. Moving a
  primitive protects no resource, and arithmetic already read its operands
  without consuming them, so requiring explicit copies only added noise. Wrap a
  primitive in a field-based type when it must not be duplicated.
- Function parameter access is fixed by its signature: `T` takes ownership,
  `borrow T` grants read-only borrowing, and `share T` grants exclusive mutable
  borrowing. Call syntax cannot override the signature. A `share` parameter
  needs no extra `var`; mutation of an owned parameter requires `var`.
- `share` is not shared ownership. A `let` owner cannot produce a mutable share.
  A locally stored share binding requires `var` to mutate its target. Conflicting
  access is rejected while a borrow remains live; liveness follows last use.
  Proven disjoint child fields may be borrowed independently; uncertain dynamic
  locations are treated as overlapping. Borrowed fields in user structs are
  deferred, while borrowed payloads in Option/result-like types are supported.
- Copying an aggregate is explicit and available only for copyable types.
  Copy-on-write may provide independent value semantics for suitable
  collections; it is distinct from `share`. The spelling is `expr.copy()`; it
  only reads its receiver and yields a fresh owned value. It is also accepted on
  primitives, where it is never required. Aggregate copy and copy-on-write are
  not implemented yet.
- Collections are homogeneous. `Array<T, N>` has fixed length; `List<T>` is
  dynamic. `let` prevents element mutation. Indexing checks bounds; proven bad
  constant indices are compile errors, dynamic failures are controlled runtime
  errors. `get` expresses absence as `Option`. Extracting an aggregate
  element into an owned binding requires explicit borrow/share/copy/removal;
  primitive elements are copied implicitly. Removal transfers
  ownership from a dynamic list; fixed arrays need a replacement operation.
- Conditions are Bool. Value-producing branches have one compatible result
  type; use an enum for alternatives with different payload types. Enums support
  payloads and exhaustive pattern matching, with Rust-inspired semantics.
- Initial looping supports `loop`, `break`, and `continue`; there is no `while` keyword. Conditional loops are
  written `loop if condition { ... }` ([accepted 2026-12-07](#conditional-loops-loop-if-accepted-2026-12-07-user-decision-not-yet-implemented)).
- A common three-state result distinguishes success, skipped/not performed, and
  failure. It is distinct from `Option` absence. `try` propagation is optional
  syntax sugar for matching a Result: with an `else` block it handles the error;
  without one it discards the Result error. It does not catch traps. Exact
  spelling/translation of the sugar is a compiler detail.
- Functions may declare `defaults` for normal completion without an explicit
  result. Explicit returns and tail values win; a bare return or ordinary
  valueless completion yields the default. This is not error or trap recovery.
  Evaluate the default only when needed. LANG-06 is implemented: named
  functions, methods and anonymous functions support `defaults` after an
  explicit result type; the expression sees parameters, not body locals.

## Types, numbers, and text

- Type declarations use `type Name { fields... }` for field-based types,
  `type Name [ variants... ]` for enums, `type Name;` for a bodyless nominal,
  and `type Name = Other;` for aliases. A bodyless nominal is distinct from an
  empty struct and cannot be constructed as a value in the current slice.
- Non-generic nominal types can attach inherent methods with a trailing
  `extend { ... }` block, or declare them in `extend Type { ... }`. Calls use
  `value.method(...)`; public methods become available across a direct module
  import. Trailing inherent extensions on generic types remain gated.
- **Superseded spellings (2026-11-23):** the type spellings in this file are
  being migrated per "Built-in type spelling" at the end of this document:
  `bool`, `char`, `array<T, N>`, `T?`, `T ! E`, `T ?! E`; `Option<…>`,
  `Result<…>`, `Attempt<…>`, `Bool`, `Char`, `Array<…>` are rejected and
  `Bytes` no longer exists. Where text below conflicts, that section wins.
- Compiler-known types include `Array<T, N>`, `Bytes<N>`, `List<T>`,
  `Option<T>`, `Result<T, E>`, and the three-state `Attempt<T, E>`. User
  nominal structs and enums also accept concrete type parameters; `u32` const
  parameters are supported for admitted fixed-array shapes. Generic enum
  variants are constructed and matched using the expected concrete enum type.
  Generic functions support one direct owned `T` parameter constrained by one
  interface bound, with explicit method selection and caller-visible unique
  evidence forwarded through nested generic calls. Other constraint shapes,
  borrowed parameters, and generic const-plus-evidence combinations remain
  gated while G1 continues.
- `Array<T, N>` remains in the portable core. `Bytes<N>` is a compatibility
  alias for `Array<u8, N>` outside the target core; existing `Bytes` sources
  remain accepted during migration.
- A postfix `T?` is shorthand for `Option<T>`. Grouped `(borrow T)?` parses as
  `Option<borrow T>`, while `borrow T?` keeps the borrow outside the optional
  type. This does not expand the current reference transport subset.
- The three-state result is `Attempt<T, E>` with variants `Done(T)`, `Skipped`,
  and `Failed(E)`. `Result<T, E>` has `Ok(T)` and `Err(E)`; `Option<T>` has
  `Some(T)` and `None`. No short variant name is shared between them.
- Errors form a hierarchy rooted in the compiler-known type `Error`, which the
  host understands. `Error` has the public fields `code: u32`, a
  program-defined numeric code, and `message: string`, which joins it when
  strings are implemented. The compiler also records the concrete error type's
  identity in every error value; programs do not write it, and the host uses it
  to name the error type from artifact metadata.
- An error type derives from `Error` or from another error type with
  `type ParseError: Error { line: u32 }`. Derivation exists only inside this
  hierarchy; it is not general inheritance. A derived type contains its
  ancestors' fields first, in order, followed by its own. Ancestor fields are
  accessed directly (`e.code`) and initialized explicitly in a literal like any
  other field.
- A borrow or share of an error is accepted wherever a borrow or share of one
  of its ancestors is expected. The current compiler implements this for
  direct internal call arguments, including reborrows. An owned error converts
  to an ancestor type only explicitly; the conversion drops the derived fields
  and keeps the recorded concrete identity. Its spelling is not designed yet.
- The error parameter `E` of `Result<T, E>` and `Attempt<T, E>` must be `Error`
  or a type derived from it. There are no separate standard error types per
  result type; simple programs use `Error` directly. An entry function may
  return `Result` or `Attempt`; the host reports a returned error through its
  `Error` part. The [current entry adapter](../compiler/features/outcome-implementation.md)
  supports primitive success payloads. The host reports guest traps separately.
- Empty field-based types (`type Unit {}`) are allowed. Empty enums
  (`type Never []`) are rejected.
- The prelude exposes the variants of `Option`, `Result`, and `Attempt` by short
  name. Variants of user enums are written `Type::Variant`.
- Initial integers are `i8/i16/i32/i64` and `u8/u16/u32/u64`; floats are `f32`
  and `f64`. Unconstrained integer literals default to `i32`, floats to `f64`.
  Wider integers, SIMD, and target-width integer types are deferred.
- Integer overflow is consistent across build modes: statically proven overflow
  is rejected; dynamic overflow is a controlled execution error. Wrapping,
  saturating, and checked arithmetic are explicit alternatives. Integer division
  errors remain checked.
- Floating-point operations follow IEEE behavior, including NaN and infinities.
  Protocol libraries can impose stricter finite-value requirements.
- `Char` is a distinct Unicode scalar type. Single-quoted literals contain
  exactly one scalar; `\\n`, `\\r`, `\\t`, `\\0`, `\\\\`, and `\\'` escapes are
  accepted. Its current Wasm representation is an unsigned 32-bit scalar code
  point; only equality is supported in this slice.
- Tuples preserve positional type identity and order. `(value)` remains
  grouping; `(value,)` and `(first, second)` construct tuples, with `.0`/`.1`
  projections. Positional initializers evaluate in written order and store by
  tuple position. Labels are occurrence-local projection aliases: each labeled
  type or value maps its own names to tuple slots, while structural identity
  remains the ordered element types. Labeled initializers evaluate in written
  order and store by mapped slot. Internal tuple arguments/results and local
  tuples with owned String fields are supported. Named local tuples with direct
  String fields can move through internal owned parameters and results; Wasm
  transfers their cleanup with the tuple. A temporary tuple with direct String
  fields can also move directly into an owned internal call; lowering stages it
  in a cleanup-tracked local before transfer. Nominal String-owning struct
  transport retains its separate gate. Positional tuple destructuring binds every slot
  from a named owned tuple local, an owned call result, a successful
  `try` or `?` result, or an owned `if`, `match`, block or tuple-literal
  result; lowering stages a heap-owning temporary in a cleanup-tracked local.
  Field and index projections are not destructuring sources. Owned fields move to their new local owners, and source tuple
  descriptors are cleared before scope cleanup.
  Nested positional patterns and wildcard slots consume their complete tuple
  shape; wildcard-owned Strings use normal local cleanup. Nested tuple elements
  that own Strings transfer recursively through construction and internal
  signatures, with exact descriptor clearing at each move. Local nominal
  records can contain String-owning tuple fields and clean them recursively.
  By-value nominal String-owner transport, String-owning tuple placement in
  arrays/enums, other owner placements, destructuring aliases, and partial
  destructuring remain open pending the full D2 scope.
- Strings are UTF-8. The only source type spelling is lowercase `string`.
  Byte length and Unicode scalar traversal are separate operations: `.len()`
  counts UTF-8 bytes, and `.scalar_at(offset)` reads at a byte offset. A source
  loop can advance across valid scalars by their UTF-8 widths; this does not
  promise an iterator API.
  Integer indexing is unsupported. Initial interpolation accepted identifiers
  only, read without consuming, and formatted basic types; G4-02 below adds
  bounded width/alignment formatting. String literals appear as owned `String`;
  storage may be optimized without changing semantics.
- Property/getter/setter systems, static storage, tasks, and parallel execution
  are deferred. The host/task boundary needs a separate design. Properties are
  not ordinary field syntax. The implemented I1 extension slice selects a
  method explicitly with postfix `of`, and activates public extensions only
  from a direct module import. See the [runnable multi-module example](../../examples/topics/module-imports/README.md).
  Loading independent packages and cross-package extension identity remain
  outside the current implementation.
- User-defined `+` selects the compiler-provided `core::ops::Add` interface.
  Add declares associated `Rhs` and `Output` types, bound by an implementation
  with `type Rhs = T;` and `type Output = U;`. The selected method takes owned
  operands and returns its declared output. A constrained `T: Add` function
  may use `T::Rhs` and `T::Output` in its signature; specialization resolves
  these projections through the uniquely selected, forwarded evidence. A local
  interface named `Add` does not affect operator selection. Primitive numeric
  `+` remains checked and built in; broader operator families remain gated.
- User-defined `-` selects the compiler-provided `core::ops::Sub` interface.
  It follows the same owned `Rhs`/`Output` and constrained evidence-forwarding
  contract as `Add`. Primitive numeric subtraction remains checked and built in.
- User-defined `*` selects the compiler-provided `core::ops::Mul` interface.
  It follows the same owned `Rhs`/`Output` and constrained evidence-forwarding
  contract as `Add` and `Sub`. Primitive numeric multiplication remains checked
  and built in.
- User-defined `/` and `%` select the compiler-provided `core::ops::Div` and
  `core::ops::Rem` interfaces for nominal operands. Both follow the same owned
  `Rhs`/`Output` and constrained evidence-forwarding contract. Primitive
  numeric division and remainder retain their built-in checked semantics.
- User-defined `&` selects the compiler-provided `core::ops::BitAnd` interface
  for nominal operands. It uses the same owned `Rhs`/`Output` and constrained
  evidence-forwarding contract. Primitive `u32 & u32` keeps its existing
  per-bit semantics. User-defined `|` selects `core::ops::BitOr` for nominal
  operands with the same contract; primitive `u32 | u32` keeps its per-bit
  semantics. User-defined `^` selects `core::ops::BitXor` for nominal operands
  with the same contract; primitive `u32 ^ u32` keeps its per-bit semantics.
  Nominal equality and inequality select `core::ops::PartialEq`; the borrowed
  left receiver stays available and the right operand follows owned argument
  rules. `!=` negates the selected equality result. Nominal ordering selects
  `core::ops::PartialOrd` by operator and calls its matching `lt`, `le`, `gt`,
  or `ge` method directly. Each method borrows the left receiver, takes an
  owned associated `Rhs`, and returns `Bool`; ordering is never inferred from
  equality. Primitive equality and ordering remain built in. Nominal `+=`
  selects `core::ops::AddAssign` with `share self`, an owned associated `Rhs`,
  and implicit `Unit` result. It captures the writable target once, evaluates
  the RHS before invoking the method, and preserves primitive checked `+=`.
  Early-return tests for indexed and field-projected targets prove the method is
  skipped; they do not establish separate frame or allocation-cleanup guarantees.
  Nominal `-=` selects `core::ops::SubAssign` under the same receiver, RHS,
  target capture, and evaluation-order contract; primitive checked `-=` remains
  built in. Nominal `*=` selects `core::ops::MulAssign` with `share self`, an
  owned associated `Rhs`, and implicit `Unit` result. It preserves the same
  single place capture and RHS-before-method sequencing; primitive checked `*=`
  stays built in. Nominal `/=` selects `core::ops::DivAssign` under the same
  receiver, owned `Rhs`, single place capture, and RHS-before-method sequencing
  contract; primitive checked `/=` stays built in. Nominal `%=` selects
  `core::ops::RemAssign` under the same receiver, owned `Rhs`, single place capture,
  and RHS-before-method sequencing contract; primitive checked `%=` stays built in. Nominal `&=` selects `core::ops::BitAndAssign` with the same shared receiver, owned associated `Rhs`, single place capture, and RHS-before-method sequencing; primitive `u32 &= u32` follows existing per-bit `&` semantics. Nominal `|=` selects `core::ops::BitOrAssign` with the same shared receiver, owned associated `Rhs`, single place capture, and RHS-before-method sequencing; primitive `u32 |= u32` follows existing per-bit `|` semantics. Nominal `^=` selects `core::ops::BitXorAssign` with the same shared receiver, owned associated `Rhs`, single place capture, and RHS-before-method sequencing; primitive `u32 ^= u32` follows existing per-bit `^` semantics. Nominal `<<=` selects `core::ops::ShlAssign` with the same shared receiver, owned associated `Rhs`, single place capture, and RHS-before-method sequencing; primitive `u32 <<=` keeps checked shift-count behavior. Nominal `>>=` selects `core::ops::ShrAssign` with the same shared receiver, owned associated `Rhs`, single place capture, and RHS-before-method sequencing; primitive `u32 >>=` keeps checked shift-count behavior. All concrete nominal compound assignment families are enabled; generic constrained compound
  selection is supported for owned generic parameters whose selected interface
  evidence is caller-forwarded; `AddAssign`, `SubAssign`, `MulAssign`, `ShrAssign`, and `DivAssign` have
  source/Wasm proof, including distinct associated `Rhs`, missing/wrong-evidence
  rejection, and owned RHS consumption. Generic
  projected/indexed targets and remaining nominal compound operators stay gated.
  Selected indexed compounds defer dynamic bounds validation until RHS completes
  while preserving an exclusive loan on the nearest owner. Literal indices keep
  checked place capture before RHS because invalid constants are compile-time
  errors. Dynamic-index loans conservatively cover the nearest array owner while
  RHS executes, so uncertain accesses into that owner remain overlapping.
- User-defined `<<` selects the compiler-provided `core::ops::Shl` interface
  for nominal operands. It follows the same owned `Rhs`/`Output` and
  constrained evidence-forwarding contract. Primitive `u32 << u32` keeps its
  built-in behavior, with counts at or above 32 rejected statically or trapped
  dynamically.
- User-defined `>>` selects the compiler-provided `core::ops::Shr` interface
  for nominal operands, with the same owned `Rhs`/`Output` and constrained
  evidence-forwarding contract. Primitive `u32 >> u32` remains a built-in
  zero-filling shift with counts at or above 32 rejected statically or trapped
  dynamically.
- User-defined unary `-` selects compiler-provided `core::ops::Neg` for
  nominal operands. `Neg` has an associated `Output` and an owned `neg(self)`
  method; constrained generic evidence is forwarded to the selected method.
  Primitive numeric negation remains built in, including signed-minimum
  literal handling and checked runtime overflow.

## Expression and control-flow contracts

- A trailing expression without a semicolon supplies a block/function result;
  explicit return supports early exit. Unit-returning functions may omit `-> ()`.
- Evaluate call arguments and ordinary binary operands left to right. Boolean
  `&&` and `||` short-circuit. Optimization preserves observable evaluation order.
- Element assignment `a[i] = value` evaluates the base and every index operand
  left to right, then the right-hand side, and performs the bounds checks
  immediately before the store. A dynamic out-of-range index therefore fails
  after the right-hand side's effects. Rationale: checking before the right-hand
  side would hold exclusive access to the element while it is evaluated and
  reject ordinary code such as `a[i] = a[j] + 1`; operand order still follows
  the left-to-right rule. Java orders array stores the same way. Compound
  assignment reads the element, evaluates the right-hand side, then stores.
- Owned matching consumes the scrutinee and transfers selected payloads. Matching
  a read-only borrow produces borrowed payload bindings. Mutable matching is deferred.
  A scrutinee that cannot be moved (a `borrow`/`share` parameter or reference
  binding, a field `l.shape`, an element `a[i]`, nested places) is matched in
  place and consumes nothing: a primitive payload binding is copied into a
  plain value, an aggregate payload binding is a read-only `borrow` of its
  slot that lives as long as it is used and that can be passed on, indexed and
  field-read but not moved out or written. Matching through a `share` gives
  read-only bindings too. Owned scrutinees (owned locals, temporaries, owned
  parameters) keep consuming semantics.
- Function parameters cannot override access modes at the call site; share
  parameters mutate their targets but are not rebound to another target.
- Struct fields default to module-private. Outside its defining module a
  private field cannot be read, written, named in a struct literal, or
  destructured, so a type with a private field cannot be constructed
  externally. A `pub` field is readable externally and writable through a `var`
  owner or a `share`. Every field must be initialized explicitly. Closing reads
  as well as writes lets a module keep invariants and change its representation.
- A struct literal `Name { field: value }` may not appear directly in an `if`
  condition, where `{` would be ambiguous with the block; parenthesize it.
- A `match` uses its expected result type when available. With no expected type,
  leading untyped numeric literal arms can use the next typed numeric literal,
  primitive cast, or unshadowed numeric local as context. Unconstrained integer
  and floating literals still default to `i32` and `f64` respectively.
- `match` arms are separated by commas; the comma is optional after an arm whose
  body is a block.
- A struct literal may not appear directly as a `match` scrutinee either. An arm
  that is not exhaustive is an error naming the missing variants. A duplicate
  variant arm, an arm after a `_` arm, and a `_` arm after every variant is
  already matched are errors (unreachable arms), not warnings. `return`,
  `break` and `continue` may be written directly as an arm body.
- Whole-value destructuring uses `let Type { field, field: alias } := value;`,
  or `var` for mutable bindings. Initial patterns name all accessible fields;
  implicit partial field moves and nested/omitting destructuring are deferred.
- Default source-root configuration is `[package].src = "./src"`; manifest
  override is resolved relative to the invoking directory.

## Memory layout and limits

- Aggregate values are addressed storage. Whether a value lives on the stack or
  the heap is a backend decision that the language rules, typed IR, and
  ownership analysis do not observe, so storage placement can change later
  without affecting programs.
- Linear memory is ordered: reserved low addresses, the stack, static data, then
  the heap. The stack sits below the heap so that exhausting it fails with a
  controlled error instead of overwriting heap data. The heap is introduced
  with dynamic collections and strings and grows at the end.
- The stack size is a build setting, `[build].stack_size` in bytes, with a
  default of 1 MiB. There is no separate per-function frame limit: a frame that
  cannot fit in the configured stack is a compile error, and dynamic exhaustion
  is a controlled runtime error.
- Enum tags use the smallest unsigned integer width that fits the variant
  count. Tag width and field layout are not a stable ABI.

## Ownership direction after the D2 aggregate work (2026-11-23)

- **Composition is allowed by default.** String-owning values may be composed
  into any aggregate placement (struct field, tuple element, fixed-array
  element, enum payload, nesting of these) once the type-directed ownership
  facts and cleanup cover that placement. A single shared predicate decides
  which String-owning aggregates may be transported; per-shape gates are
  temporary and are removed as each placement gains source/Wasm, capped-memory
  and negative evidence. Only compositions that cannot be proven sound stay
  rejected, each with a specific diagnostic and test.
- **References stay second-class.** References are parameter and local-loan
  forms. General reference-returning functions, references stored in struct,
  tuple, array or enum storage, and named lifetime parameters remain rejected.
  The narrow internal `(borrow string)? from parameter` result is documented
  under STR-10 and does not make arbitrary references first-class. Data moves
  by value; `borrow`/`share` parameters and local loans provide access.
- **No implicit partial moves.** Moving a value out of a field, element or
  payload of a live owner stays rejected. The intended explicit forms are a
  place replacement that returns the old value (spelling open, e.g.
  `replace(place, new_value)`) and a same-type `swap` of two disjoint places;
  neither needs a default value or leaves a hole in the owner. Whole-owner
  destructuring and consuming `match` of a whole owner remain supported. A
  consuming `self` method is also allowed to move a direct field projection:
  because the receiver is transferred at entry, lowering destructures every
  field into a fresh local and ordinary cleanup releases the fields the method
  does not return. Borrowed/shared receivers, nested projections and closure
  captures remain subject to the no-partial-move rule.
- A scalar field of an owned struct or tuple returned by a call can be read
  directly, as in `make_point().x`. Nested field reads, read-only methods,
  matches, indexing and List iteration can use projections of a temporary call result;
  the owner stays live for that operation and is released on scope exit.
  Taking ownership of a field or storing a loan still requires a named owner.
- An owned heap-owning struct returned by a call may receive a user method
  with an owned, `borrow`, or `share` receiver. The temporary stays live while
  the method arguments are evaluated and is released after the call or an
  early exit from a later argument. The same rule applies to user methods
  through a temporary `Box<T>` call result.
- An owned aggregate call result can be borrowed with `.borrow()` as an
  immediate argument to a direct internal call. The owner remains live through
  the argument evaluation and call, and is released on normal or early exit.
  Storing the temporary borrow and sharing it remain gated.
- A temporary owned List call result or List field of a temporary owner can
  receive mutating List methods. Removed values transfer to the caller, while
  the temporary owner and remaining elements are released on scope exit.
- **Fixed-array spelling.** `Array<T, N>` is the target spelling, consistent
  with `List<T>`, `Option<T>` and other applied types. The earlier
  `array(T; N)` proposal is withdrawn. `Bytes<N>` remains a compatibility
  alias outside the target core.
- **Anonymous records use the same ownership predicate.** String-owning
  anonymous records are admitted through the shared transport predicate
  together with nominal structs, not through a separate gate.

## Optional spelling (2026-11-23, user decision)

- `T?` is the preferred source spelling for optional types and is shorthand
  for `Option<T>`. The `Option<T>` spelling stays accepted with identical
  meaning and reports no warning (user decision; the earlier MW001 migration
  warning was removed). D3's legacy migration-diagnostic clause is waived by
  this decision.
- The compiler keeps a non-failing warning channel: warnings are printed with
  code and span on `check`, `build` and `run`, never change the exit status
  of an otherwise successful command, and never suppress errors. MW001 and
  MW002 are unused and reserved.
- Maintained guide sources use `T?`.

## Text traversal and spelling migration (2026-11-23)

- Scalar traversal reuses the existing collection loop: `loop ch in text`
  over a borrowed or named `string` visits Unicode scalars in order and binds
  each as an immutable `Char`. `.len()` remains the byte length. The loop
  borrows the text for its duration, like other collection loops. No general
  iterator protocol is introduced by this decision.
- `Bytes<N>` stays accepted as a compatibility alias of `Array<u8, N>` and
  reports migration warning MW003 on the non-failing channel. Maintained guide
  and fixture sources migrate; protected example directories are left
  unchanged.
- `String` is NOT a compatibility spelling: the earlier accepted decision
  "The only source type spelling is lowercase `string`" stands, and bare
  `String` stays rejected with TE001 and its migration guidance. (Corrected
  2026-11-23: an architect note briefly listed `String` as accepted with a
  warning; that contradicted the committed decision and was reverted.)

## Source-level tests (accepted direction, 2026-11-23)

- The language will gain a source-level test mechanism so that checked
  examples need no hand-numbered error codes: test functions (proposed
  spelling `test fn name() { ... }`), a built-in `assert(condition)`, and an
  `mb test` command that runs each test in source and standalone Wasm and
  reports failures by test name.
- Open details to settle before implementation: exact spelling, whether a
  failed `assert` traps (discarding the instance, per the trap contract) or
  returns a reported failure, test discovery and filtering, and whether test
  functions are excluded from normal builds.
- Shipped (T1/T2): the runnable guide and the examples now check their facts
  with `test fn` and `assert`; the old module-ranged check codes are gone.

## Built-in type spelling (2026-11-23, user decision)

This section supersedes earlier spelling statements in this file, including
"Optional spelling", "Fixed-array spelling" and the `Bytes<N>` notes.

- Built-in value types are lowercase: integers and floats (unchanged),
  `bool`, `char`, `string`, and the fixed array `array<T, N>` (a built-in
  feature of the core). User types and `Error` keep their declared names.
- Optional, fallible and three-state results are type operators, not named
  types:
  - `T?` — a value that may be absent; variants `Some(T)` and `None`.
  - `T ! E` — a value or an error; variants `Ok(T)` and `Err(E)`. `E` must be
    `Error` or derived from it. Example: `fn main() -> i32 ! Error`.
  - `T ?! E` — exactly the same type as `T? ! E` (a fallible operation whose
    success may carry no value). There is no separate `Attempt` type, and
    `Done`, `Skipped` and `Failed` are removed entirely (no aliases): values
    are built and matched as `Ok(Some(v))`, `Ok(None)` and `Err(e)` using
    nested patterns.
  - `?` binds tighter than `!`: `u32? ! E` is `(u32?) ! E`; parentheses group
    explicitly, e.g. `(u32 ! E)?`, `(borrow T)?` and `T ! (borrow E)`.
    Grouping is syntax only; it does not widen reference transport gates.
- Removed spellings are compile errors (TE001) with guidance naming the
  replacement: `Option<T>` → `T?`, `Result<T, E>` → `T ! E`,
  `Attempt<T, E>` → `T ?! E`, `Bool` → `bool`, `Char` → `char`,
  `Array<T, N>` → `array<T, N>`. There is no warning period.
- `Bytes` is removed entirely, as if it never existed: no alias and no special
  diagnostic (an ordinary unknown-type error). Byte buffers are
  `array<u8, N>`. Migration warnings MW001–MW003 are unused; the non-failing
  warning channel remains available for future use.
- `List<T>` is unchanged for now; its name and model are decided with the
  general collection work.
- Diagnostics and host-visible type names use the new spellings.

## Nested patterns (2026-11-23, user decision)

- `match` arms accept nested constructor patterns at any depth: enum and
  optional/fallible variants (`Ok(Some(v))`, `Ok(None)`, `Err(e)`,
  `Shape::Pair(Point::Origin, other)`), tuple patterns inside payloads and
  arms, `_` wildcards and binding names in any position.
- Exhaustiveness and unreachable-arm checks cover nested patterns; missing
  cases are reported with an example of an uncovered pattern.
- Ownership follows the existing match rules: an owned match consumes the
  whole scrutinee, moves bound payloads into the arm and releases unbound
  owned parts exactly once; an in-place (borrowed) match copies primitive
  payloads and lends aggregate payloads read-only. No partial moves out of a
  live owner are introduced.
- Literal patterns, or-patterns and guards followed in G7 (see "Shipped G7
  details"); pattern bindings with `@` remain open.

## Platform layers and memory model (2026-11-24, user decision)

The original allocation boundary below was revised on 2026-12-12 for
Lists. See [fixed memory](#fixed-memory-and-core-lists-2026-12-12).

- The library surface is layered like Rust's core/alloc/std:
  - **core** — always available, needs no heap: primitives, `bool`, `char`,
    `array<T, N>`, `T?`, `T ! E`, tuples, records, enums, interfaces,
    `core::ops`, string literals and read-only string operations.
  - **alloc** — available when the build includes the guest allocator:
    heap-producing String operations and owned containers. With
    `[build] alloc = false`, `concat`, `push_str`, `slice`, and
    `to_utf8_string` use the configured fixed heap pool and trap if an
    allocation cannot fit.
  - **platform** — host capabilities selected by `[host] profile`.
- `List<T>` is a library type, so it keeps a capitalized name; built-in
  language features are lowercase. Its first implementation stays in the
  compiler (Rust intrinsics); a self-hosted Memobits implementation is a later,
  separate consideration (needs allocator interface, drop, `Index`, iteration).
- A future allocator-free profile (working name `core-only`) omits the
  allocator and heap; using `alloc` there is a compile error.
- Memory model is kept: one Wasm linear memory holding reserved space, a
  shadow stack for fixed-size scope-bound values, static data, and a heap only
  for dynamically sized values. Research items (no behavior change): scalar
  replacement of small aggregates into Wasm locals, and multi-memory to
  isolate stack from heap (verify engine support first).

## Source-level tests, assert, replace/swap (2026-11-24, user decision)

- Test functions are top-level items `test fn name() { ... }`: no parameters,
  Unit result, normal module visibility (a test may call private items of its
  own module). They are type-checked by `check`, `build` and `test`, but are
  excluded from normal `build`/`run` artifacts.
- `assert(condition)` takes a `bool`. A false condition is a controlled trap
  ("assertion failed") with source location, discarding the instance like
  every other trap. It is usable in ordinary code as well. As with `drop`, an
  in-scope function, import or value named `assert` takes precedence.
- `mb test` compiles the project's tests, runs each test in a fresh instance,
  reports each test by qualified name (`ok` / `FAILED` with trap reason and
  location), prints a summary and exits non-zero if any test fails. A filter
  argument selects tests by substring. A test artifact can be built and run
  standalone for source/Wasm parity.
- `replace(place, value)` returns the old value of an owned place and installs
  the new one; `swap(a, b)` exchanges two disjoint places of the same type.
  Both are built-in functions whose first arguments are places (fields,
  elements, locals), consistent with `drop(value)`. Details are designed with
  the general owned-element work.

## Fixed memory and Core Lists (2026-12-12)

The growth policy supersedes the 2026-11-24 List import requirement.
`List<T>` is available without an import. Existing `alloc::List` imports
remain valid. A plain user-defined type called `List` is still permitted.

`[build] alloc = false` fixes linear memory at instantiation. Modules that
need the allocator get a reusable pool sized by `fixed_heap_pages`. When the
CLI manifest omits the setting, it estimates reachable compile-time-known
`List::with_capacity` requests and uses one page when none are known. This
does not infer later growth; an explicit value remains authoritative.
`reserve(additional)` traps when the requested capacity
cannot be supplied; `try_reserve(additional)` instead returns `false` and
preserves the List's length, capacity, and elements. A List can change length
within reserved capacity. `try_push(value)` returns `None` when appended and
`Some(value)` when reservation is refused, preserving both the List and the
rejected value. Arrays retain their type-level length.
`alloc = true` remains the default and permits growth within runtime limits.
Neither setting grants host services. `Box` retains its allocation gate.
String interpolation and owned capturing closures use the fixed pool when
`alloc = false` and trap if their result or environment cannot fit.

## Owned elements in collections (2026-11-24, architect, from accepted principles)

Derived from "composition allowed by default", "references stay second-class"
and "no implicit partial moves"; no new user-facing principle.
- `List<T>` and `array<T, N>` accept any admitted element type, including
  `string` and String-owning aggregates. (`List<T>` is no longer limited to
  `u8`/`u32`; the old "unchanged for now" note in "Built-in type spelling"
  is superseded.)
- Non-empty list literals use the existing contextual form: with an expected
  `List<T>`, `[a, b, c]` builds a list (as `[]` already builds an empty one);
  elements evaluate once in written order and move in.
- `items[i]` on a list is a place, like array indexing: bounds-checked
  (controlled trap), copyable elements read by copy, non-copyable elements
  usable only in place — as `borrow`/`share` receiver or argument, in an
  in-place `match`, or through a projection (`items[i].name.len()`). Moving
  an element out of a live collection is rejected (partial move); use
  `pop()`, `replace(items[i], v)` or `swap(...)` instead. `get(i) -> T?`
  stays available only for copyable `T`.
- A live loan of an element blocks operations that may move or reallocate
  storage (`push`, `pop`, `clear`, replacement) — enforced by the existing
  loan checker at owner granularity.
- `loop x in items` binds copies for copyable elements and read-only loans
  for non-copyable elements, for the duration of each iteration. Consuming
  iteration is not part of this step.
- Element-borrow limits recorded during D2 (`grid[i][j].borrow()`,
  `bag.items[0].borrow()`, `d.title.size()`) are lifted under these rules.

## Stage 3 ergonomics (2026-11-24, user approved architect defaults)

- `try … else` (direction LANG-07): `let n := try parse(s) else e { return Err(e); };`
  binds the `Err` payload to `e` in the handler, which must produce a value of
  the success type or exit. Without `else`, an `Err` is discarded (assignment
  context leaves the target unchanged). On `T?`, `try x else { … }` handles
  `None`. `try` is matching sugar: it does not catch traps.
- Ranges in loops: `loop i in 0..n` (half-open) and `loop i in 0..=n`
  (inclusive) over integer types, bounds evaluated once in written order.
  Ranges are not first-class values in this step.
- String interpolation (direction STR-06): `"x = {x}"` with identifiers only,
  read without moving, basic types (integers, floats, bool, char, string);
  `{{` and `}}` escape braces. It produces a heap string, so it belongs to the
  alloc layer.
- `const NAME: T = expr;` at module level, evaluated at compile time from
  literals, other constants and pure built-in operators; primitives and
  `string` literals only in this step.
- Numerics: `checked_*` arithmetic returns `T?`; `saturating_*` added;
  bitwise operators and shifts for all integer widths; signed `>>` is an
  arithmetic shift; shift counts keep the bounded-count rule.
- Patterns: literal patterns, or-patterns `A | B` (bindings must agree), and
  `if` guards; exhaustiveness treats guarded arms as non-covering.
- `~` bitwise complement for integers; `Self` names the extended type inside
  `extend` blocks.

## Stage 4: functions as values, closures, generics, Box (2026-11-25, user approved)

- **Function types** are written `fn(T1, T2) -> R` (`-> R` omitted for
  Unit); parameter access modes appear in the type (`fn(borrow string) -> u32`).
- **Named functions** may use an expression body: `fn f(x: i32) -> i32 => x * 2`
  (block bodies keep the existing tail/`return` rules). Same in `extend`.
- **Anonymous functions** are named functions without a name:
  `fn(x: i32) -> i32 => x * 2` or `fn(x: i32) -> i32 { … }`; with a known
  expected function type, parameter and result types may be omitted
  (`fn(x) => x * 2`). The bare `x => …` form is not used (it would clash
  with match arms).
- **One function type, access modes decide escaping** (reusing the
  language's ownership vocabulary instead of new keywords):
  - an owned `fn(...)` value may be stored, returned and moved; it may only
    capture by move (owned environment, reusable fixed pool with
    `[build] alloc = false`);
  - a `borrow fn(...)` parameter receives any function value, including
    closures that capture surrounding variables by read-only borrow; like
    every borrow it is second-class: callable and passable, never stored or
    returned (non-escaping, no heap);
  - a `share fn(...)` parameter additionally accepts closures that mutate
    captured variables (exclusive access for the call's duration).
  A function value that captures nothing works everywhere and needs no heap.
  Captures are inferred from use: read → borrow, mutation → share, explicit
  move into an owned environment only for owned `fn` values.
- **Generics**: several type parameters and bounds via
  `where T: A + B, U: C`; borrowed generic parameters allowed; existing
  single-bound forms keep working.
- **`Box<T>`** (Core; legacy `use alloc::Box;` remains accepted): single-owner heap box built
  with `Box(value)`; allocation uses the guest heap and can exhaust a fixed pool.
  Field access, method calls and `match` see through it; recursive types require `Box` indirection.
- Order: H1 function values + anonymous non-capturing functions + `=> expr`
  bodies → H2 borrow/share closures → H3 generics → H4 Box → H5 owned
  (escaping) closures.

## Owned closure mutation and function value ownership (2026-11-25, user chose option C)

- `var fn(T, …) -> R` is the type of an owned function value whose
  environment may change when it is called (a closure that mutates its
  captured state). It can only be called through a mutable place (`var`
  local, `share` parameter, field or element of a mutable owner).
- `fn(T, …) -> R` values never mutate their environment: an owned closure
  whose body mutates a capture is a compile error in a `fn(...)` position,
  with a note suggesting `var fn(...)`. A `fn(...)` value may be used where
  a `var fn(...)` is expected; the reverse is rejected.
- Lending: `fn` values may be lent to `borrow fn` and `share fn` parameters;
  `var fn` values only to `share fn` parameters.
- All owned function values (`fn` and `var fn`) follow one rule everywhere:
  they are move-only owners with a nullable environment (null = no heap,
  trivial release). Calling through a place and lending borrow the value and
  do not move it. A function name or a non-capturing literal produces a
  fresh value at each mention. This replaces the interim per-type switch and
  the runtime check (trap 14), which are removed.

## Source formatting (2026-11-25, architect default; stage 5 step 1)

- `mb fmt` formats Memobits sources to one canonical style, derived from the
  style already used by the runnable guide: 4-space indentation, opening
  braces on the same line, one space around binary operators and after
  commas/colons, one blank line between top-level items (blank lines inside
  bodies are preserved but collapsed to at most one), maximum line width 100
  with breaking of long argument/parameter/field lists one item per line
  with trailing commas, and all comments preserved in place.
- Member chains stay compact while they fit and break before each `.` selector
  with one extra indent when the line is too wide. String literals are
  byte-for-byte preserved; a single literal is an unbreakable token and may
  exceed the width limit.
- Formatting never changes meaning (same syntax tree modulo positions) and
  is idempotent. `mb fmt --check` reports files that would change and exits
  non-zero without writing.

## Execution engines and the Component Model (2026-11-26, user decision)

> **Historical implementation checkpoint (2026-11-26).** This paragraph records the initial delivery only; its limits were later expanded. Current Component and package ABI support, including nested options through 32 levels, aggregate mappings and borrowed String results, is summarized in the [roadmap](../roadmap.md) and [Component contract](component-model-contract.md).

- Two engines are used, selected by command rather than by a flag:
  - `mb run` and `mb test` use **wasmi** (interpreter: instant start, fuel
    limits, detailed trap reports) for the development loop;
  - `mb build` produces core artifacts and, with `--component`, supported
    WebAssembly Components with their WIT world;
  - `mb exec` runs built artifacts and supported Components with **wasmtime**
    (Cranelift JIT and the Component Model).
  Core `.wasm` behavior is covered by engine parity tests for `mb run` and
  `mb exec`. wasmtime is built behind a
  Cargo feature that is enabled by default for `mb`.
- The Component Model is the external ABI direction. The current bounded scalar, String, List, record, enum, array, outcome and borrowed-result mappings are implemented as described in the roadmap; this dated decision records the original direction, not the current support boundary.
- The CLI console profile supports WIT imports for integer output and Unicode scalar input/output. Additional host capabilities mapped from `[host] profile` remain future work.
- Original planned order and current status: (1) `mb exec` with wasmtime and
  engine parity tests — complete; (2) WIT type mapping and
  `mb build --component` — partial, with the current bounded aggregate, option and outcome slices shipped; (3) host capabilities as WIT imports — partial, with the CLI console capabilities shipped. Additional capabilities remain gated; see the roadmap for current status.
  Core Wasm and Component library exports now also support primitive `T?`,
  `T ! Error` and `T ?! Error` results with owned scalar parameters; outcomes
  require exact root `Error`. Component functions accept at most 16 flattened
  canonical parameters. The CLI runner still invokes only zero-argument exports.

## Stress-test findings, FW-07 (2026-12-08)

Thirty example programs written to probe the compiler produced 74 findings;
34 reproducers already passed and these were fixed (each has a guide test):

- `Enum::name` resolves to an associated function before it is read as a
  variant; a name that is neither stays the TE028 "no variant" error.
- `match x` on a named local `T?` with a primitive `T` reads the option in
  place and copies the payload, so the local is not consumed. User enums and
  other payloads keep the consuming match.
- A list literal may be returned directly (`return []`).
- `?` suffixes apply to tuple types: `(u32, u32)?`, `(T, U) ?! E`.
- On a named local of a user struct or enum type, a user method named `get`,
  `push`, `pop`, `clear`, `remove`, `insert` or `len` wins over the built-in
  List/String method of that name. Receivers that are not plain locals (such
  as `a.b.push(x)`) still use the built-in check.
- A trailing `try e else { ... }` is the block's value, and the payload of a
  `() ! E` result can be bound by `try`.
- Loan analysis: a block is processed only after a state reaches it, so
  re-sharing a `share` parameter after a `loop` with `break` no longer reports
  a spurious BE005.
- A nested struct holding only primitives is plain data inside a
  String-owning struct (admitted, copied with its owner).

Not changed: moving an owned `string` parameter into a struct field (LE900).
Seeding owned `string` parameters as heap owners broke 26 tests, so it needs
its own design. Details per finding are in `docs/compiler/architecture-modernization/progress.md`.

## Read-only borrows of primitive places (2026-12-15, user decision)

- `.borrow()` of a primitive struct field, tuple slot or collection element
  (`record.count.borrow()`, `xs[i].borrow()`) is accepted as a read-only loan.
  This lets generic code such as `KeyMap.read` lend `i32` values to a reader.
- The ownership checker treats it like any other loan: writing the place,
  moving its owner, or growing or clearing the List while the loan is live is
  BE005.
- `.share()` of a primitive field or element stays rejected (TE017). Mutable
  references to primitive places, needed for scoped KeyMap updates of `i32`
  values, require a separate decision.
- The F39 tuple destructuring extension recorded under "Types, numbers, and
  text" was approved by the user on the same date.
