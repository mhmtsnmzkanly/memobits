# Memobits language rules

The **Rules** in sections 1–14 define how Memobits must behave. A conflict
with a rule is a bug. **Limits** describe the current implementation and
can change as support expands. The [feature inventory](feature-inventory.md)
tracks implementation status, [known limits](known-limits.md) gives practical
workarounds and the [roadmap](../roadmap.md) orders future work.

A change to a rule here needs an owner decision. Record it by editing the
relevant topic, not by appending a dated section. Syntax in sections marked
**Accepted, not implemented** is a proposal until it ships.

## 1. Programs, projects and builds

**What it is.** A Memobits program is a project: a `project.toml` manifest
and a source tree. The compiler checks it and produces WebAssembly; programs
run only as Wasm.

**Rules.**

- The default manifest is `project.toml`; `--project PATH` selects another.
  Sources are rooted at `[package].src`, default `./src`, resolved relative to
  the manifest's directory. Source files map to modules by path.
- In file-backed project modules, unshadowed `embed_bytes("path")` and
  `embed_text("path")` take one literal relative to the declaring package's
  manifest directory. The regular file must remain inside that directory.
  Resolution rejects invalid paths and non-UTF-8 text. Binary data yields
  an immutable, copyable `EmbeddedBytes` handle with byte length and checked
  `byte_at`. Text follows string literal value semantics. Neither exposes a
  writable reference to the static data or requires a runtime file grant.
  See [limits and examples](static-resources.md).
- `[package]` holds `name`, optional `version`, `src` and `default_host`
  (default `cli`). Names and versions use ASCII letters, digits, dots,
  underscores, plus and minus. The components `.` and `..` are reserved.
- `[host.cli]` and `[host.core]` can each select an application `entry`,
  `allocator` (`"growable"` by default or `"fixed"`), `fixed_heap_pages`,
  `stack_size` (default 1 MiB, multiple of 16 from 4 KiB through 256 MiB),
  `strip` and `permissions`. The freestanding `core` host has no capabilities.
  Select the build with `--host NAME`. Each source dependency inherits the
  host selection. A library with only shared declarations works on either.
- `[exports]` maps aliases to public function and type definitions. Source
  packages can also export interfaces such as `KeyIdentity`. The
  [binary contract](package-dependencies.md) has a narrower interface.
  `[prelude]` provides short names to every module.
- `[dependencies.<alias>]` requires `type` (`source` or `binary`), `path`
  and `import`. Use `import = []` for all public exports or list internal
  target paths. In Core builds `external = true` keeps a separate artifact. Bundling is
  the default. Cycles are rejected. Dependency `memory` defaults to `"auto"`.
  Non-external source defaults to `"internal"` (same module). Binary and
  external dependencies require `"isolated"` (separate linear memory).
  Source can also request isolation while remaining bundled.
- `[host.<name>.dependencies.<alias>]` and `[host.<name>.exports]` add
  host-specific names. Duplicate aliases and unknown fields are errors.
  The old `[build]`, `[package].entry`, `[export]`, dependency `src` and
  `[[host.imports]]` forms are rejected.
- Identifiers, diagnostics, comments and documentation are in English.
- Builds are deterministic: the same input and compiler produce the same
  bytes. A failed build never replaces an existing artifact.

**Limits.** Remote dependency fetching is not supported. There is no stable
external ABI yet; package and Component ABIs are experimental and versioned.
See the [artifact header](artifact-header.md) for the execution metadata.

## 2. Bindings and values

**What it is.** `let` and `var` introduce named values.

**Rules.**

- `let` bindings cannot be reassigned or mutated through; `var` bindings can
  change but keep their type. Every binding needs an initializer. `:=` infers
  the type; `name: T = value` annotates it. Shadowing creates a new binding.
- A comma groups simple bindings under one keyword, as in
  `let a := 1, b: i32 = a + 1;` or `var x := 1, y := 2;`. This is equivalent
  to consecutive declarations with that keyword. Evaluate each initializer
  once from left to right, then bind its name before the next initializer.
  Shadowing, moves, loans and cleanup follow the ordinary declaration rules.
  A trap or early return skips the remaining initializers. Binding an ordinary
  `Err` or `None` value does not. Each name needs its own initializer
  and may have its own type annotation. A missing binding after a comma, a repeated keyword
  or a destructuring pattern inside the group is SE002. Use a separate
  statement for destructuring.
- Multiple assignment `a, b = b, a;` uses plain `=` and requires the same
  number of destinations and values (SE002). Evaluate the values once from
  left to right in their destinations' type contexts. Then evaluate destination
  indices left to right and save them before the first write. Perform checked
  writes in destination order. An early return during evaluation skips the
  writes and cleans up staged owners. Earlier expression effects remain.
  Ordinary mutability, move and loan checks apply. Reject overlapping
  destinations (TE006), including a whole value and its field or two
  possibly equal indices. Distinct fields and distinct literal indices are
  disjoint. Tuple labels and indices identify the same underlying slots.
  Two different handles with the same owner are conservatively treated as
  overlapping. Use `swap` to exchange owned projections without a partial move.
- Postfix updates are statements. `place++;` and `place--;` mean
  `place += 1;` and `place -= 1;`. The place is evaluated once. The
  usual mutability, loan, operator selection and overflow rules apply.
  The integer literal takes its ordinary context. For a float, write
  `x += 1.0;` or `x -= 1.0;`. Updates produce no expression value.
  The signs must be adjacent and followed by a semicolon, allowing
  whitespace and comments before the semicolon. Elsewhere `x--y` means
  `x - -y` and `++x` applies unary plus twice without updating `x`.
- Primitive values (integers, floats, `bool`, `char`) and payload-free enums
  are copied implicitly when bound, assigned, passed or returned.
- Structs, tuples, enums with payloads, arrays, `string`, `List`, `Box` and
  function values move on owned assignment, owned parameters and returns.
  A moved-from binding cannot be used (BE001).
- Built-in `expr.copy()` reads a primitive value, including through a
  reference. A record or enum may define an inherent method named
  `copy`. It is an ordinary explicit call and does not make the type
  implicitly copyable.
- Module-level `const NAME: T = expr;` (and `pub const`) is evaluated at
  compile time with checked arithmetic and inlined at every use. Constant
  arrays of scalars and nested constant arrays are allowed up to 4096
  elements, depth 8 and expression depth 64.
- Group related module constants with `pub const { A: u32 = B, B: u32 = 2 };`.
  Omit `pub` for a private group. At least one typed declaration is required.
  Separate members with commas and allow one trailing comma. Visibility
  applies to every member. Each name enters the module scope independently.
  Forward references work across and within groups. Duplicate names (ME005)
  and cycles (LE004) follow the same rules as separate declarations. A group
  creates no value, storage, initialization order or additional scope.
- Every integer and floating-point type exposes `MIN` and `MAX` without
  an import. For floats these are the most negative and most positive
  finite values. `f32` and `f64` also expose `PI`, `TAU` and `EPSILON`
  (the gap from one to the next larger value). Each constant retains its
  owner type in expressions, checked initializers and legal constant patterns.
- A non-generic record or enum can declare constants in an inherent
  extension. `const Cyan := Self::Custom(0x00FFFF);` uses the owner type.
  Use `const Mask: u32 = u32::MAX;` for a different type. Mark a member
  `pub` to export it with its public owner. A variant and a constant cannot
  share a name. Cycles and ordinary function calls are rejected.
- Structural initializers use explicit record fields or enum variants of
  non-generic types in the defining module. Their components can be scalars
  or other structural values. Write all fields. Each use produces an
  independent value without shared storage. A dependency chain is limited
  to 64 declarations and a structural value to 4096 nodes including leaves.
- In a pattern, `Color::Cyan` checks the variant and payload recursively
  without calling equality methods. It adds no variant to the enum. Normal
  pattern restrictions on private fields and floating-point literals apply.
  A bare variant of the matched enum takes precedence over an imported constant.

**Limits.** The built-in copy operation accepts non-Unit primitives only. There is no copy-on-write, global mutable
storage or `static`.

### Constant functions

A module-level `const fn` or `pub const fn` can be called in a module
constant initializer. Ordinary calls run at runtime. Use immutable integer
or boolean parameters and an explicit integer or boolean result. Write a
single expression using parameters, integer and boolean literals, integer
type constants, scalar operators, casts and positional calls to other
constant functions. Pass module constants as arguments. Generic parameters,
defaults, references, statements and host calls are outside this subset.
Import public functions from source modules as usual.

Both operands of `&&` and `||` are checked. Inside a constant function,
evaluation skips the right operand when the left determines the result.
Ordinary constant initializers retain eager checks. Evaluated arithmetic
reports overflow (LE001), zero divisors (LE002) and invalid shifts (LE003).
Cycles are rejected even in unused declarations (LE004). Unsupported
expressions and calls to ordinary functions in constants produce LE005.
Depth is limited to 64. Each constant may evaluate 4,096 expressions inside
function bodies, including nested calls and their arguments. One folding
pass allows 1,048,576 such visits in total. Exceeding a limit produces LE006.

## 3. Types

**What it is.** Built-in value types, user nominal types, tuples, anonymous
records and generics.

**Rules.**

- Built-in value types are lowercase: `i8`–`i64`, `u8`–`u64`, `f32`, `f64`,
  `bool`, `char`, `string` and the fixed array `array<T, N>`. `List<T>` and
  `Box<T>` are library types and keep capital names. Unit is `()`.
- Outcome types are type operators, not named types:
  - `T?` may be absent: `Some(T)` or `None`.
  - `T ! E` is a value or an error: `Ok(T)` or `Err(E)`; `E` must be `Error`
    or derived from it.
  - `T ?! E` is exactly `T? ! E`, matched as `Ok(Some(v))`, `Ok(None)` and
    `Err(e)`.
  - `?` binds tighter than `!`; parentheses group (`(u32 ! E)?`,
    `(borrow T)?`). Grouping never widens what references may do.
- Removed spellings are errors (TE001) that name the replacement:
  `Option<T>`, `Result<T, E>`, `Attempt<T, E>`, `Bool`, `Char`, `String`,
  `Array<T, N>`. `Bytes` does not exist; byte buffers are `array<u8, N>`.
- `type Name { fields }` declares a struct, `type Name [ variants ]` an enum,
  `type Name;` a bodyless nominal type and `type Name = Other;` an alias.
  Empty structs are allowed. Empty enums are rejected.
- A named struct field may provide an initializer, as in
  `type Settings { retries: i32 = 3 }`. Evaluate explicit fields in written
  order, then omitted defaults in declaration order. Supplying a field skips
  its default entirely. Each construction evaluates its own defaults and
  owns the results. A default has the declared field type and resolves names
  in the declaring module, with no implicit receiver or access to the
  caller's locals. The same field visibility checks apply. Missing required
  fields and duplicate initializers are TE023. Defaults create no implicit
  `Type::default` method. A generic default is checked when a concrete
  construction uses it, like a generic function specialization.
- A nonempty `{ x: 42 }` expression constructs the expected nominal
  struct when the type is known, including an annotated binding, a concrete
  argument, a field or a return value. It follows the same field checks,
  evaluation order, moves, visibility and defaults as `Point { x: 42 }`.
  Without such a target it remains an anonymous record. Giving a previously
  inferred record a nominal type later is a type mismatch (TE002).
  A leading field name and colon distinguish a record from a block.
  A final `..base` supplies all omitted fields from an owned value of the
  same record type. Evaluate explicit fields in source order, then the
  base once. Move the base, release replaced fields and keep all other
  fields without running defaults or cloning. Ordinary construction
  visibility applies. A call or propagation expression can supply the base.
  In a named literal or after that first explicit field, a bare field
  `x` means `x: x` with ordinary lookup, evaluation order and moves.
  `{ x }` alone stays a block.
  Empty `{}` stays a block. Write the type name to use all defaults.
- `type Token;` has one fieldless value, constructed as `Token()`. Each call
  produces an owned value with ordinary move and borrowing rules. Inside
  its extension, `Self()` constructs the extended type. Aliases
  and qualified names preserve the declared identity. A local callable
  with the same name wins. A bare type name supplies no value. Constructor
  arguments or type arguments are TE010. Braces are reserved for struct
  literals, so `Token {}` is TE023. Generic bodyless declarations remain
  unsupported (TE002).
- Methods attach with a trailing `extend { ... }` block or a standalone
  `extend Type { ... }`. A trailing block can use the type's generic
  parameters and bounds. Inside `extend`, `Self` names the extended type
  with its generic arguments.
  Associated functions without `self` are called as `Type::name(...)`.
  For imported enums, a declared variant keeps priority. Otherwise a
  visible associated function can supply the member.
- A record or enum may define one receiver-free `fn construct(...) -> Self`
  or `-> Self ! E` in its extension. `Player(...)` calls this function.
  Named and default arguments follow direct-call rules. A local callable
  shadows the constructor. An imported type also requires a public
  constructor. `Self(...)` calls the constructor from its own extension.
  No field-order constructor or implicit allocation is generated.
- Import `core::ops::Construct` and implement `extend Player of Construct`
  with `fn construct() -> Self` to enable `T()` under `where T: Construct`.
  An inherent constructor alone does not satisfy the bound. Constructors
  with parameters or a typed error remain available through concrete calls.
  Across modules, import the implementation module directly with `use model;`
  and declare `pub extend Player of Construct` in that module.
- A bare unit variant such as `Ready` can stand for `State::Ready` when
  an expected enum type selects it. Contexts include annotated bindings,
  concrete function parameters, return values and the other operand of
  `==` or `!=`. This also works through directly imported nominal enum
  types and their aliases. Import the selected enum itself for short names
  in expressions. Importing another enum with the same names is insufficient.
  Patterns still use the scrutinee's type. Lexical names take priority. Matching spellings
  never make distinct enums interchangeable. Without a unique expected
  type, qualify the variant. Unknown names remain NE001 and an unresolved
  variant without context is TE005.
- Payload constructors such as `Circle(4)` use the same lexical precedence
  and visibility when an annotation, parameter or return type selects the
  enum. A bare call cannot infer its enum from its arguments. Check arity
  and evaluate each argument once from left to right with the same moves
  as the qualified form. Patterns use the scrutinee type at each depth.
- Payload-free enums are automatically copyable and comparable with `==`.
  Enums with payloads move and need a `PartialEq` implementation to compare.
- Tuples keep positional identity: `(a,)`, `(a, b)`, projections `.0`, `.1`.
  Labels are occurrence-local aliases for positions; initializers evaluate in
  written order. Anonymous records have exact, order-independent field shape.
- Generic functions, methods and nominal types take type and `u32` const
  parameters with `where` bounds (`where T: A + B, U: C`). Explicit generic
  arguments use `callee<T, 4>(...)` with the callee and `<` adjacent, and must
  supply every parameter. Associated types are projected with an explicit
  interface at each step (`T::Outer::Element::Inner::Item`), and `where`
  clauses may bound a projection.
- Errors form a hierarchy rooted in the compiler-known `Error`, which has a
  public `code: u32` field. `type ParseError: Error { line: u32 }` derives a
  new error; ancestor fields come first and are initialized explicitly. The
  concrete error identity is recorded in every error value. A borrow or share
  of an error is accepted where an ancestor borrow or share is expected.
  Derivation exists only for errors; there is no general inheritance.

**Limits.** Generic specialization is capped at 256 instances. Owned
conversion of an error to an ancestor has no spelling yet. User-defined
enums with generic parameters are matched only through an expected concrete
type.

## 4. Numbers and text

**What it is.** Integer, float, `char` and `string` values and operations.

**Rules.**

- Unconstrained integer literals default to `i32`, floats to `f64`.
  Contextual literals are range-checked. Literals accept `0x`, `0b`, `0o`,
  `_` separators and explicit suffixes (`1u64`, `0xFF_u8`, `1.5f32`).
  Lowercase `f` fixes the type to `f32` on decimal literals including
  `2f`, `1.5f` and `5e-1_f`. The value uses the same rounding as `f32`.
  An `f64` context requires an explicit cast (TE002). Binary and octal
  literals reject float suffixes (SE001). In hexadecimal `f` is a digit.
- Integer arithmetic is checked in every build: statically proven overflow or
  division failure is a compile error, dynamic failure is a controlled trap.
  `wrapping_*`, `saturating_*`, `checked_*` (returning `T?`) and
  `overflowing_*` are the explicit alternatives. Signed `MIN % -1` is `0`.
- Shifts take a `u32` count; a count at or above the bit width is a compile
  error when constant and a trap otherwise. Signed `>>` is arithmetic.
- `as` converts between every pair of numeric types (Rust semantics: integer
  narrowing keeps low bits, float-to-integer truncates and saturates, NaN
  becomes 0) and `char as u32`. There are no implicit numeric conversions.
- Floats follow IEEE 754, including NaN, infinities and signed zero.
  Runtime `f32` and `f64` queries `abs()`, `sqrt()`, `floor()`, `ceil()`,
  `trunc()` and `nearest()` preserve the input width. The last rounds to the
  nearest integer with ties to even. The square root of a negative nonzero
  value is NaN. The square root of negative zero is negative zero.
  `is_nan()` and `is_finite()` return booleans.
- `char` is one Unicode scalar value. `char::from_u32(n)` returns `char?`.
- `string` holds valid UTF-8. `.len()` counts bytes; `.scalar_at(offset)`
  reads a scalar at a byte offset; `loop ch in text` visits scalars in
  order. Integer indexing of strings is not supported. Byte views validate
  UTF-8 before producing a `string` (`view_str` or `view_str_checked`).
  The checked form writes status and a range-relative error offset into a
  shared `Utf8Error` record.
- `text.push_str(suffix)` and `text.try_push_str(suffix)` require a whole
  mutable local or a direct `share string` parameter. They borrow the
  suffix and require exclusive access to the receiver throughout argument
  evaluation. Both append complete UTF-8. `push_str` returns Unit and traps
  on failed growth. `try_push_str` returns true on success or false on
  overflow or allocation refusal, leaving the original string unchanged.
- String interpolation evaluates each placeholder expression once, left
  to right. For example, `"{point.x + 1:04} {label.len()}"` pads the first
  result to four bytes. A top-level colon introduces formatting. Qualified
  paths retain `::`. Escape literal braces as `{{` and `}}`. Integers, floats,
  bool, char and string are supported (TE017 for other types). Scalars
  are copied and strings borrowed through formatting. Calls inside a
  placeholder retain their usual argument ownership rules. Runtime
  interpolation allocates an owned string.

**Limits.** No integers wider than 64 bits, no SIMD, no target-width
integers. Keep placeholders on one line. Bind expressions containing braces
and quoted strings to locals before interpolating them.

## 5. Evaluation order and expressions

**Rules.**

- Call arguments and binary operands evaluate left to right; `&&` and `||`
  short-circuit. Optimization never changes observable order.
- `value ?? fallback` evaluates the left operand once. It requires
  `T?` (TE029), unwraps one level on `Some` and evaluates the fallback
  only on `None`. The fallback must yield `T` (TE013) or diverge. The
  surrounding result type can supply `T`. Ownership follows a two-arm
  match, including moves of owned payloads and reads of copyable locals.
  A string result can initialize a record field directly, including
  when the selected branch owns heap text.
  Coalescing groups to the right and binds below arithmetic and logic.
  Parenthesize mixed range and coalescing expressions for clarity.
  Write spaces around `??`. Before `-`, `+`, `(` or `[`, an attached
  pair keeps double propagation (`v?? + 1`). Write `v ?? -1` for a
  negative fallback. In a control-flow header, keep a space before `??`
  when the fallback is named `step` or `reversed`. Type suffixes such as `i32??` keep their meaning.
- `value?.field` and `value?.method(args)` evaluate the optional receiver
  once. A non-optional receiver is an error (TE007).
  `None` skips the access, including any method arguments, and yields
  `None`. For `Some`, the access runs on the payload. An optional result
  passes through unchanged and any other result is wrapped in `Some`.
  This includes Core integer methods. In `a.checked_mul(10)?.checked_add(b)`,
  the `?.` is optional access. The result is absent on either overflow.
  Use `(a.checked_mul(10)?).checked_add(b)` to return early on the first
  overflow. Reading an optional integer local this way preserves it.
- A block's trailing expression without a semicolon is its value; `return`
  exits early. Unit-returning functions may omit `-> ()`.
- `a[i] = value` evaluates the base and indices left to right, then the
  right-hand side, then checks bounds just before the store. Compound
  assignment captures the target place once, reads it, evaluates the
  right-hand side, then stores.
- Functions may declare `defaults <expr>` after an explicit result type: a
  bare `return` or valueless completion yields the default, evaluated only
  when needed; it sees parameters but not body locals. It is not error
  recovery.
- A struct literal cannot appear directly as an `if` condition or `match`
  scrutinee; parenthesize it.

## 6. Control flow and patterns

**Rules.**

- Loops: `loop { }`, `loop if cond { }` (condition checked before every
  iteration), `loop i in a..b` / `a..=b` (bounds evaluated once, in order),
  and `loop x in collection`. `break` and `continue` work in all forms.
  There is no `while`.
- The reserved expression `loop_counter` reads the zero-based `u32` ordinal
  of the innermost loop body in the current function, including pattern
  loops and comprehensions. Each entry counts once, even on `continue`.
  A failed test or binding never enters the body. A nested loop starts
  fresh and leaves the outer ordinal unchanged. The header is outside
  its own body. Direction, step and source index do not affect counting.
  Reads produce independent values without borrowing the iterable or
  element. Assignment, increment and direct borrowing are invalid.
  Capture a local snapshot in a closure. When used, the counter traps
  on entry after `u32::MAX`. Unused counters generate no instructions.
- A bounded integer range is an inline value. `a..b` constructs
  `Range<T>` (exclusive end) and `a..=b` constructs `RangeInclusive<T>`
  (inclusive end). Each has public `start` and `end` fields of type `T`
  and follows ordinary struct ownership and mutation rules. A declared or
  imported type of the same name takes priority in annotations. Expressions
  evaluate endpoints left to right. An untyped integer literal takes the
  other bound's type. Two untyped literals use the expected range element
  type or default to `i32`. Mismatches are TE002 and nonintegers TE017.
  Range operators bind below logical OR. Missing bounds and chains such
  as `0..3..5` are SE002. Pattern ranges keep their existing meaning.
- `loop index, item in items` binds a distinct immutable zero-based `u32`
  index for each array or List element. Both names are local to the body.
  Element access follows ordinary iteration rules. In a comprehension
  the index is the source position even after a `continue`. Ranges and
  strings do not support indexed iteration (TE017).
- `x in a..b` tests `a <= x && x < b`. Use `..=` to include the upper
  bound. The value and both endpoints are evaluated once in written
  order, even when the first comparison fails. A named range is read
  without moving it. Membership binds like an ordered comparison, so
  `x in 0..w && y in 0..h` combines two tests. The integer types must
  agree, with ordinary contextual typing for integer literals.
- `x in items` searches numeric or boolean arrays and primitive Lists with
  the equality and receiver rules of `items.contains(x)`. Evaluate and
  snapshot the element first, then evaluate the collection once. Borrow
  it for the search and release temporary owners afterward. An empty
  collection returns false. Use `x not in items` or `x not in a..b` to
  negate the result at the same precedence. The word `not` is contextual.
  Use explicit methods for key identity, substrings and user-defined
  collections. Unsupported right operands produce TE017 and incompatible
  element types produce TE002.
- Iterating a range value reads both bounds before the first iteration.
  The loop neither moves the value nor keeps a loan into the body.
  Later changes to its fields affect subsequent loops only.
- Integer loop headers accept an optional `step expression` followed by
  an optional `reversed`. Both words remain valid identifiers. Evaluate
  the lower bound, upper bound and step once in that order, even for an
  empty range. The bounds determine one integer type and the step must
  match it. The default step is one. A nonpositive literal step, including
  an inlined literal constant, is TE008. A dynamic nonpositive step fails
  a runtime assertion before iteration.
  Each step starts from the preceding element and stops before crossing
  the endpoint, without overflow. Reversal visits the same elements in
  reverse order. For example, `1..9 step 3 reversed` visits 7, 4, 1.
  Descending bounds remain empty.
- `loop let pattern := value { ... }` evaluates the expression at the start
  of each iteration. Failure exits the loop. Success introduces fresh
  bindings with the same rules as `if let`. Use `loop var` for mutable
  bindings. A `continue` releases iteration locals before the next attempt.
- Any loop accepts an identifier and colon after `loop`, for example
  `loop row: i in 0..5 { ... }`. Inside its body, `break row;` exits
  that loop and `continue row;` starts its next iteration, including the
  normal condition check or iterator advance. Both end intervening scopes
  and release their owners. Unlabelled jumps use the innermost loop.
  Labels are separate from values and are visible only in the loop body.
  Duplicate active labels and unknown labels are SE002. A nested function
  cannot jump into its enclosing function. A later loop can reuse a label.
- `if let pattern := value { ... } else { ... }` evaluates the value once
  and matches it against the pattern and a wildcard fallback. The pattern
  must be refutable. Omitting the fallback gives an empty block. Only the
  successful branch sees the bindings. Use `if var` to mutate owned or
  copied locals. Borrowed aggregates stay read-only.
- `match` is exhaustive. Missing cases are errors with an example; duplicate
  and unreachable arms are errors. Patterns can nest and include
  literals, or-patterns (`A | B`, bindings must agree), `_`, bindings and
  `if` guards (guarded arms do not count for exhaustiveness). Arms are
  separated by commas, optional after a block body.
  Integer literal ranges include the lower bound. `a..b` excludes the upper
  bound and `a..=b` includes it. Coverage uses the scrutinee integer type
  and the union of prior unguarded arms.
- An owned scrutinee is consumed: bound payloads move into the arm, unbound
  owned parts are released once. A scrutinee that cannot be moved (a
  reference, field, element or other place) is matched in place: primitive
  payloads are copied and aggregate payloads are read-only borrows. A named
  local `T?` with primitive `T` is read in place. A consuming match may bind a
  `var fn` payload as mutable.
- `place ??= value;` evaluates a writable optional place once, including
  any indices. If it is `None`, evaluate the right side as the payload type
  and store `Some(value)`. A present value skips the right side entirely.
  The destination is exclusively reserved during the operation.
- `try e else [name] { ... }` handles the `Err` (or `None`) case; the handler
  must produce the success type or exit. Without `else`, an error is
  discarded. Postfix `e?` is shorthand for `try e else { return ... }` with
  the same error. Neither catches traps. In `items = fetch()?`, a successful
  list payload replaces the old owner once. Failure returns before the
  assignment and ordinary cleanup releases the old list. Postfix `?`
  requires an owned option or result. Use pattern binding for borrowed
  payloads (TE017). Propagation cannot move a field or indexed item
  out of a borrowed owner (TE022).
- `let Some(x) := value else { return 0; };` matches once. Enum
  patterns use ordinary match lookup, so a module constant in a payload
  pattern tests its value instead of creating a local. Enum
  patterns can nest. A successful binding is visible for the remainder
  of the block. Use `var` for mutable local values as in `if var`.
  The failure block cannot see the new bindings and must exit the
  current path (TE013), for example by returning or continuing a loop.
- Whole-value destructuring: `let Type { field, field: alias } := value;`
  names every accessible field. For a generic record, the owned initializer
  supplies the concrete type and constant arguments. The declaration must
  match, even for identical layouts. Tuples destructure positionally, including
  nested patterns and wildcards, from named locals, calls, `try`/`?` results
  and owned `if`, `match`, block or tuple-literal results.

**Limits.** Patterns share the [syntax nesting limit](known-limits.md#intentional-rules-and-practical-alternatives)
of 256 levels. `name @ pattern` binds the matched value for primitives and
in-place borrowing matches. Consuming a nonprimitive value with an `@` binding
is rejected (TE017). Matching does not grant mutable access. Destructuring from
field or index projections is rejected. An internal call can transfer a whole
tuple with one or more owning elements, including `(Note, i32)` and
`(Note, string)`. The compiler checks the full shape independently at
each enclosing record. An owning tuple can itself be the only owner in
a record. These checks do not extend an external ABI.

## 7. Ownership and references

**What it is.** Every aggregate value has one owner; access is lent with
`borrow` (read-only) or `share` (exclusive, mutable).

**Rules.**

- A parameter's access is fixed by its signature: `T` takes ownership,
  `borrow T` reads, `share T` mutates exclusively. Call sites cannot change
  it. A `share` parameter needs no `var`; an owned parameter needs `var` to
  be mutated. `share` is not shared ownership.
- `owner.borrow()` and `owner.share()` create loans. A `let` owner cannot be
  shared. A loan lives until its last use; a temporary argument loan starts
  when evaluated and lasts until the call ends.
- Conflicting access while a loan is live is BE005: writing, moving or
  growing the owner. Read-only loans coexist. Proven disjoint fields, constant
  indices and fields below `Box` or dynamic List indices may be lent
  independently; uncertain dynamic places count as overlapping (except in
  `swap`).
- References are normally parameters or local loans. There are no lifetime
  parameters or general reference fields or results. An immutable optional
  string view can be returned with an explicit source, as in
  `(borrow string)? from text` where `text: borrow string`. Every present
  view keeps the source loan live through calls and branches. This includes
  nested options and [specific aggregate forms](known-limits.md#open-boundaries),
  such as a record with a `(borrow string)?` field returned `from text`.
- No implicit partial moves: a field, element or payload cannot be moved out
  of a live owner. Use `replace(place, value)` (returns the old value),
  `swap(a, b)` (two disjoint places of the same type, dynamic indices allowed;
  equal indices are a no-op), `pop()`, or whole-owner destructuring. A
  consuming `self` method may move its direct fields.
- A call result's fields can be read, matched, indexed and iterated.
  Temporary owners can receive methods. An immediate argument to a direct
  internal call can use `.borrow()` or `.share()` on a supported temporary
  owner or projection. The owner stays alive for the operation and is
  released afterwards, including on early exit.
- A read-only method can query a temporary owner or a field projected
  through a loan, as in `make_map().len()` and `h.borrow().map.len()`.
  The receiver is evaluated once and stays alive through the call.
  A projected receiver retains the access rights of its source. A fresh
  owned temporary can receive a `share self` method through a scoped mutable
  temporary. Named immutable owners and borrowed projections cannot acquire
  exclusive access. Exclusive projections permit mutation and disjoint
  access under the ordinary loan rules. Consuming methods transfer ownership
  according to the ordinary move rules.
- `.borrow()` of a primitive field, tuple slot or element is a read-only loan
  on its owner. A named mutable owner or a `share` parameter can lend a
  primitive field, tuple slot or element exclusively via `.share()` as
  the immediate argument of a `share T` parameter. This includes callback
  calls. The loan lasts through the call. Overlapping reads and writes
  are rejected. After return the owner is available again.
- Composition is allowed by default: String-owning values may be placed in
  any aggregate once ownership facts and cleanup cover the placement. Only
  compositions that cannot be proven sound are rejected, each with its own
  diagnostic. An inline array of length zero contributes no live elements.
  A List or Box stores its contents indirectly. A plain fixed array can
  share a record with either, including inside a generic instantiation.
- An aggregate initializer evaluates slots in written order. On early
  return or error propagation the current scope releases the completed
  owners that have not moved on. A later slot does not run. On success
  the complete value owns its fields. A mutable owned parameter can be
  reinitialized after a move, just like an owned local. Replacing through
  a mutable `share` handle updates its referent and preserves the loan.

**Limits.** Storing or returning an exclusive loan of a primitive field
or element is rejected (TE017). A temporary
loan cannot be stored or returned. See [temporary ownership limits](known-limits.md#temporary-owners-f04)
for field moves through `Box` and List indices.

## 8. Functions and closures

**Rules.**

- Direct function calls accept positional arguments followed by named
  arguments. Each parameter can be supplied once. An omitted parameter
  needs a default, as in `height: i32 = 480`. Supplied expressions run in
  written order even when names reorder the arguments. Parameter defaults
  fill omitted arguments. The `defaults` expression in section 5 supplies
  a missing return value.
- Function types are `fn(T1, T2) -> R`, with access modes in the type
  (`fn(borrow string) -> u32`). Named functions may use `=> expr` bodies.
  Anonymous functions are `fn(x: i32) -> i32 => ...` or with a block; with a
  known expected type, parameter and result types may be omitted.
  For a generic callback, a matching expected result of the enclosing
  call can supply missing parameter types. For example, a result of
  `fn(i32) -> i32` can fix `T` in a callback of type `fn(T) -> T`.
  Constraints and explicit arguments still have to agree.
- An owned `fn` value can be stored, returned and moved, and captures by move.
  A `borrow fn` parameter accepts read-only callbacks, including closures
  that borrow captures. A `share fn` parameter also accepts closures that
  mutate captures. Captures are inferred from use. A borrowed callback
  cannot be stored or returned. An indexed callback can be called or
  lent in place without moving its environment. A scoped callback may
  update a heap field through a captured shared parameter.
- `var fn(...)` is an owned function value whose environment may change when
  called; it is called through a mutable place. A `fn` value is accepted where
  `var fn` is expected, not the reverse. `fn` values lend to `borrow fn` and
  `share fn`; `var fn` only to `share fn`.

**Limits.** Named arguments and omitted parameters are supported on direct
function calls. Calls through function values use positional arguments.
Function values cannot be exported or returned by the entry function.

## 9. Interfaces, extensions and operators

**Rules.**

- Interfaces declare receiver access (`borrow self`, `share self`, owned
  `self`). Anyone can extend any type or interface. Candidates come from local
  extensions, public extensions of directly imported modules and the core;
  importing a single symbol or a prelude name does not activate extensions.
  Ambiguous candidates are an error; `value.method() of Interface` selects
  one explicitly. The equivalent `value.Interface::method()` also supports
  module paths and method type arguments. Select an interface only once.
- Inside `extend Cart { ... }` or a trailing `type Cart { ... } extend { ... }`,
  qualify methods and associated types as `fn Price::total(borrow self) -> i32`
  and `type Price::Amount = i32;`. All members with the same qualifier in
  that block form one implementation of `extend Cart of Price`. It must
  satisfy the whole interface. An unqualified method stays inherent.
  A public extension, method or constant makes its qualified group public.
  A trailing extension inherits the type's visibility. In `extend Cart of Price`
  use plain member names.
- Interfaces can require typed constants, including `const Min: Self;`.
  Use `const Bounded::Min := Self { points: 0 };` in an inherent extension
  or `const Min: Self = Self { points: 0 };` in `extend Score of Bounded`.
  Each implementation must supply the declared type. Constant initializers
  follow the associated constant rules, including the local non-generic
  owner requirement. An interface declaration supplies no default value.
  A `pub const` in an explicit `extend Score of Bounded` also publishes that
  implementation. Import the implementation module directly to use its
  evidence in a generic call.
- Concrete reads and patterns use the full path `Score::Bounded::Min`.
  A generic expression `T::Bounded::Min` uses the implementation selected
  by `where T: Bounded`. The interface qualifier distinguishes constants
  with the same name. A method cannot fulfill a constant requirement.
- An interface can declare type parameters. For example,
  `interface Convert<T> { fn convert(borrow self) -> T; }` can be implemented
  twice on the same owner with `fn Convert<i32>::convert` and
  `fn Convert<f32>::convert` or in separate `extend ... of Convert<...>`
  blocks. Each implementation must supply all members with the substituted
  types. Method parameters such as `fn map<U>` are independent and cannot
  shadow an interface parameter. Interface parameters must be types.
- Select an implementation with `x.Convert<i32>::convert()` or
  `x.convert() of Convert<i32>`. A bound such as `where S: Convert<T>`
  selects the implementation for the concrete `T`. Qualify associated
  types and constants as `S::Convert<i32>::Item` and `S::Convert<i32>::Zero`.
  These projection paths take simple type names or type parameters.
- Generic calls select evidence at the caller and forward it through nested
  generic calls.
- Operators on nominal types select `core::ops` interfaces: `Add`, `Sub`,
  `Mul`, `Div`, `Rem`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr` (owned
  operands, associated `Rhs` and `Output`), `Neg` (unary `-`), `PartialEq`
  (`==`; `!=` negates it), `PartialOrd` (`lt`, `le`, `gt`, `ge`, never
  derived from equality) and the compound `*Assign` interfaces (`share self`,
  owned `Rhs`, the target captured once and the right-hand side evaluated
  before the call). A local interface with the same name does not affect
  operator selection.
- Primitive operators stay built in and checked; nominal operators never
  replace them.
- On a named local of a user type, a user method named like a built-in
  (`get`, `push`, `len`, ...) wins over the built-in.

- Interface method parameters and results may name `Self`, including
  inside an option or a composite type. During conformance checking it
  denotes the implementing type in its declaration scope. No extra type
  arguments are accepted. Associated types remain independent. For
  constants only the entire annotation may be `Self`.
- Generic compound assignments can use a mutable field or checked index
  when the concrete target has the required operator evidence. The index
  is evaluated once. Ordinary access, right operand type and loan checks apply.

## 10. Collections and Box

**Rules.**

- `array<T, N>` has a fixed length and `List<T>` grows. Each collection has
  one element type. Constant out-of-bounds indices are compile errors and
  dynamic violations trap. Indexing reads copyable elements by value and
  provides in-place access to other elements.
- List `get(i) -> T?` requires a primitive element type. List `pop`,
  `remove` and `insert` move elements explicitly. `replace` and `swap` work
  on writable places in both collections.
- A live element loan blocks `push`, `pop`, `clear`, `remove`, `insert` and
  replacement of that owner.
- `loop x in items` binds copies for copyable elements and read-only loans
  otherwise. With an expected `List<T>`, `[a, b]` builds a List.
  An internal call with an owned `List<T>` parameter accepts literals
  including `[]` when the element type is known. Each evaluation creates a
  fresh list. A complete List or Box from a call, block or branch can also
  move into an owned parameter. Earlier arguments stay live until the call
  takes them or a later argument exits early.
- `List` is available without an import (legacy `use alloc::List;` still
  works). `reserve` traps if capacity cannot be supplied; `try_reserve`
  returns `false` and `try_push` returns the rejected value, both leaving the
  List unchanged.
- `Box(value)` builds a single-owner heap box; `unbox(b)` empties it. Field
  access, methods and `match` see through a box. Recursive types require a
  `Box` (directly, in `T?` or in a `List`).
- Queue, IntSet, IntMap, `Set<string>`, `Map<string, i32>`, `Set<i32>` and
  `Map<i32, i32>` are available without a dependency. Core also supplies
  `KeyIdentity`, `KeySet`, `KeyMap`, `KeyEquality`, `EqSet` and `EqMap`.
  Local declarations, explicit imports and manifest aliases take precedence.
  A public method on an inferred Core receiver remains available across
  modules. Explicit source packages retain separate type identities and
  their usual direct import requirement for extensions. Lookup is
  linear. `KeyMap.read` lends a stored value to a reader callback.
  `KeyMap.update(key.borrow(), writer)` lends a matching value exclusively
  to a `borrow fn(share V) -> R` writer and returns `Some(result)`. A miss
  returns `None` without invoking the writer. Return an owned, non-Unit
  result because `Unit?` is unsupported (TE017). The map stays exclusively
  held, with the original key, length and capacity unchanged.
- Equal `KeyIdentity` IDs identify one entry. For keys without a unique
  `u32` projection, Core offers `EqSet<T>` and `EqMap<K, V>`.
  Implement `KeyEquality` with `type Other = Self;` and
  `fn key_eq(borrow self, other: borrow Key) -> bool` using the concrete
  key type. The relation must be reflexive, symmetric and transitive.
  It must remain deterministic and stable throughout storage. The compiler
  checks the comparison signature on use. The implementer guarantees the
  laws. `PartialEq` alone does not establish them. Linear lookup compares
  stored keys with the query. Replacement keeps the original key and
  changes only the value. Scoped reads and updates follow the same rules
  as for `KeyMap`.
- Arrays and Lists use `loop x in source` in index order. Copyable elements
  are copied and other supported elements are lent read-only. Exiting
  the loop by `break` or return releases the loop loan and any temporary
  owner. Queue, set and map types instead expose `visit`. A visitor
  receives a read-only borrow of each item or of each key and value.
  The `share fn` visitor may update independent captures. Return `false`
  to stop. The method returns `true` exactly when no callback stopped it.
  The collection remains borrowed throughout. Queues visit in FIFO order.
  Sets and maps visit each live entry once in insertion order. A duplicate
  or replacement keeps its position. Removal preserves the remaining order,
  reinsertion appends, and capacity changes preserve order.

- A collection literal containing a leading `..` on any element builds
  a List in an expected `List<T>` position. For example
  `let all: List<i32> = [0, ..prefix, ..3..=5];` appends 0, the elements
  of `prefix` and then 3, 4, 5. Use parentheses around a source range
  if helpful. Each source is evaluated once, left to right, and traversed
  immediately as in `loop x in source`. This includes arrays, Lists,
  integer ranges and named strings (Unicode scalar values). A range
  with no spread prefix remains an ordinary element.
- `let odds: List<i32> = [loop n in 1..9 step 2 { n * n }];`
  appends the final expression of each iteration. The single loop
  accepts the usual `step`, `reversed` and label rules. The block must
  end in an expression. Use `continue` to skip the current element and
  `break` to finish with the elements already collected.
- Both forms start with an empty List and append through normal List
  growth. A missing List context or a fixed-array destination gives
  TE002. Neither form infers a fixed length. Primitive and payload-free
  enum elements can be copied. A loan of another element cannot become
  an owned List item (TE017). Use a comprehension to project a field
  or construct a fresh value. Sources keep their ordinary loop loans.
  An early return or propagated failure cleans up the partial result.
  Allocation failure traps as for `push`.

- Core implements [byte I/O](../../crates/memobits-core/byte-io.md) and provides
  `ByteView<N>` for half-open byte ranges with `start <= end <= N`.
  A view stores checked offsets. Each operation borrows or shares an
  `array<u8, N>` for the call. It can use any buffer of that length.
  A visit lends one byte at a time in increasing order until the callback
  returns false. Mutation after the call is visible on the next read.
- `EmbeddedByteView` stores checked offsets. It takes the immutable resource
  handle by value on each access and rechecks the end against its length.
  Relative subranges cannot extend beyond the original selection.
  Both fixed and embedded views check the complete destination range before
  copying. Failed transfers leave the destination unchanged. Comparison is
  bytewise and makes no constant-time guarantee.
- `view.cursor()` starts at the first byte of that view. Cursors read
  and write unsigned 8, 16, 32 and 64 bit values without alignment
  requirements. Multi-byte operations specify little or big endian.
  Insufficient bytes give `None` on read or false on write. Both leave
  position and contents unchanged. Success advances by the entire width.

**Limits.** No consuming iteration, general slices or hashing. `Box<T>` cannot cross the entry ABI.

## 11. Memory and platform layers

**What it is.** One Wasm linear memory, laid out as reserved bytes, the
stack, static data, then the heap. Core operations work with either memory
setting, including operations that allocate. The alloc layer requires
`allocator = "growable"` and platform operations need a host.

**Rules.**

- Storage placement (stack or heap) is a backend decision; language rules,
  IR and ownership analysis do not observe it.
- A frame that cannot fit the configured stack is a compile error; dynamic
  stack exhaustion is a controlled trap (RE008).
- `allocator = "growable"` (default) lets memory grow within runtime limits.
  `allocator = "fixed"` fixes memory at instantiation; Lists, Box values, owned
  closure environments and allocating String operations use a reusable pool
  of `fixed_heap_pages` pages (estimated from known capacities when omitted)
  and normally trap when it is exhausted. Automatic sizing recognizes
  a List capacity taken directly from an immutable parameter when the
  caller supplies an integer literal or a named integer constant. It counts each direct call site
  once. Dynamic sizes and repeated loop allocations may need explicit
  pages. List `try_reserve` and `try_push`
  can report refusal as described in section 10. Neither setting grants
  host access.
- Enum tags use the smallest unsigned width that fits; tag width and field
  layout are not a stable ABI.

## 12. Modules and visibility

**Rules.**

- `use` imports; grouped `use a::{B, C};` equals two imports. Declarations
  are module-private unless `pub`.
- `pub use math::double;` re-exports a public declaration through the
  importing module. `pub use math::double as twice;` exposes it as `twice`.
  A plain `use` stays private. Re-exporting a private declaration is an
  error (ME007).
- Struct fields are private by default. Outside its module a private field
  cannot be read, written, named in a literal or destructured, so a type with
  a private field cannot be built there. A `pub` field is readable and
  writable through a `var` owner or a `share`.

## 13. Execution, traps and the host

**Rules.**

- `mb run` uses Wasmi for source and Core by default. `mb test` uses Wasmi.
  Both runners inspect the Wasm encoding and use Wasmtime for Components.
  Use `--engine wasmtime` for explicit selection on Core or source.
  `--engine wasmi` rejects Components. A light build rejects Wasmtime
  before guest execution. Failures never trigger a retry on another engine.
- A zero-argument application entry can return an owned `string`. Core runners
  check the descriptor range, allocation and UTF-8, copy the bytes into host
  storage and release the instance. Borrowed entry results remain unsupported.
- Supported owned application results include scalar/String lists, fixed
  arrays, positional tuples, public records and nominal enums. The runner
  preserves field order and the active case, using WIT spellings for names.
  Fixed arrays and tuples both display as tuples. Unsupported shapes,
  borrowed results, closures and recursive layouts cannot cross this boundary.
- A trap discards the instance; it is never caught or resumed. Traps carry a
  reason code and, unless stripped, a source location.
- The CLI host profile (`[host.cli]`) provides typed console
  imports: `write_i32`, `read_scalar`, `write_scalar`, `write_str` (no guest
  allocation), `read_line` (alloc layer) and the allocation-free
  `read_into` / `read_line_into`. Use `use host::cli::io;` and `io::write_i32(42);` from any
  module of the selected target. A fully qualified call, a module alias
  or a direct function import resolves to the same operation. The
  `host::` namespace resolves against the selected provider. Importing a
  service cannot grant access. Source-level host Required signatures are obsolete and produce ME004.
  The namespaced API borrows text, infers byte buffer sizes and exposes
  `read_line` only with growable memory. Set
  `permissions.required = ["console"]` to request console access. The
  runner fixes the granted set at startup using `--allow console` or
  `--allow all`. A required capability without a grant stops execution
  before the guest starts. The [header](artifact-header.md) carries requests.
  The JSON locator carries paths and hashes.
- [Scoped HTTP](builtins-and-stdlib.md#scoped-http) uses destination IDs
  assigned by an embedding application. Only anonymous HTTPS GET is
  supported. The application provides a nonblocking transport.
  A handle belongs to one execution and remains valid until closed.
  Closing a pending request cancels it. An optional denial returns
  permission error 1 before dispatch.
- [Custom host functions](builtins-and-stdlib.md#custom-host-functions)
  use `host::cli::custom`. The CLI target declares typed operations in
  `[host.cli.custom]` and requests `custom` separately. Parameters are
  owned numeric scalars. There are at most 16, with one scalar or unit
  result. An optional request adds `! Permission`. The embedding
  application supplies callbacks once per launch.
- [Clocks and randomness](builtins-and-stdlib.md#clocks-and-randomness)
  are independent CLI requests. `time::unix_ms()` is signed Unix time in
  milliseconds. `time::elapsed_ns()` returns nanoseconds since the
  launch snapshot. Elapsed time is nonnegative and never decreases.
  `random::next_u32()` returns a full-width unsigned sample. All three
  work with fixed allocation and follow the optional permission contract.
- [Named files](builtins-and-stdlib.md#named-files) use separate CLI services
  `fs_read` and `fs_write`. A grant binds a logical name to one runner-selected
  file. Guest text never supplies a filesystem path. Input is a startup UTF-8
  snapshot. Output can create a new file once per name. Deletion requires
  an explicit delete grant. Moving and renaming require a move grant for
  the source and a fresh write grant for the destination. The runner grants
  neither service through `--allow all`. Optional denial returns the usual
  permission error before lookup or creation.
- [Process inputs](builtins-and-stdlib.md#process-inputs) are immutable
  UTF-8 snapshots for the CLI target. Request `args` and `env` separately.
  Only tokens after `--` are guest arguments. Grant them with `--allow args`.
  Each `--allow-env NAME` grants one exact key. Even `--allow all` requires
  explicit environment names. Invalid UTF-8 in selected inputs stops startup.
  An explicit `--allow-cwd NAME` may instead bind a distinct key to the
  launch directory snapshot. It grants no file or directory operations.
  A missing entry returns `None`, an empty entry returns `Some("")`, and an
  ungranted optional service returns a permission error.
- The [native console](builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole)
  writes UTF-8 to stdout with `write_str` and stderr with `write_error`.
  Both flush immediately. Raw stdout writes accept one byte with
  `write_byte` or a borrowed array with `write_bytes`. They can buffer
  output. Use `flush(1)` for stdout or `flush(2)` for stderr.
  `is_terminal(stream)` returns 1 for a terminal and 0 otherwise.
  Stream IDs are stdin 0, stdout 1 and stderr 2. An invalid descriptor,
  out-of-range byte or failed write through these operations traps.
- With `permissions.optional = ["console"]`, each console operation returns its usual value followed by `! Permission`. Import the error type with `use host::cli::io::Permission;`.
  Without the grant the call returns `Err(Permission { code: 1 })`
  without reading input, writing output or modifying a buffer. Arguments
  are still evaluated. Granted calls return `Ok(value)`. EOF, malformed
  input and host failures retain the existing operation-specific behavior.
  Any module importing `io` can query `io::Permission::console() -> bool`.
  See the [report example](../../examples/topics/optional-console/README.md).
- `mb-runtime run FILE.wasm` uses the
  same artifact loader and grant checks. This runtime-only distribution
  requires a versioned header. It accepts no project or source inputs.
- By default the runners display the development result. The
  [`--exit-code` option](../../crates/memobits-cli/README.md#guest-exit-status)
  maps a completed result to process status and suppresses that line.
  The guest cannot terminate an embedding process.
- `mb build` emits a Component and a sibling WIT file by default. The
  [Component contract](component-model-contract.md) defines supported shapes.
  Use `mb build --core` for a Core module and `mb build --lib --core` for
  a binary dependency. Test artifacts are always Core.
  [Isolated package calls](component-model-contract.md#linking-local-packages)
  inside Components accept owned scalar, string, list, array, record and enum
  values within the package ABI. Reference arguments and borrowed results
  require internal source linking or a supported Core signature.
- Warnings use a non-failing channel: they never change the exit status or
  hide errors.

**Limits.** The core target has no host imports. Native file access is
limited to explicitly mapped files. HTTP requires an explicit transport and
destination grants. Inbound networking is unavailable. Components accept the
[versioned host imports](component-model-contract.md#host-imports-v1) only.

## 14. Tests and formatting

**Rules.**

- `test fn name() { ... }` declares a test: no parameters, Unit result,
  module visibility. `mb check`, `mb test` and `mb build --tests` check test
  bodies. Ordinary application builds and runs parse the source but skip
  type checking test bodies and exclude them from the artifact. `mb test`
  runs each test in a fresh instance and reports by qualified name. A
  substring filter selects tests. Test functions bind no ordinary value name.
- `assert(cond)` traps with "assertion failed" and the source location when
  false. An in-scope name `assert` takes precedence over the built-in.
- `mb fmt` produces one canonical style: 4-space indentation, same-line
  braces, spaces around binary operators, at most one blank line, a target
  width of 100 where breaks are possible, and preserved comments. See the
  [layout rules](formatting.md#layout-rules) for lists and trailing commas.
  Formatting never changes meaning and is idempotent; `--check` writes
  nothing and fails when a file would change.

## 15. Accepted, not implemented

The owner accepted these directions; each needs syntax, evaluation order,
ownership, diagnostics, negative cases and guide tests before it ships. The
[roadmap](../roadmap.md#work-list) orders them.

**Language.**

- Collections continue from the
  [collection criteria](../compiler/core.md#follow-up-criteria).

## 16. Not adopted

| Idea | Reason |
| --- | --- |
| `while`, `loop until`, `loop when` | `loop if cond` covers them. |
| `defer`, one-time loop `after` blocks | Owned locals are already cleaned up once; no demonstrated need. |
| Refinement types, properties and accessors | A private field with a validating associated function gives the same invariant explicitly. |
| Type unions `i32 \| f64 \| string` | Tagged enums cover the need with named variants. |
| Exponentiation `**` | The checked integer `pow` method exists. |
| `borrow`/`share` blocks | `.borrow()`/`.share()` with lexical loans already state access and extent. |
| `@no_alloc` annotation | The target policy governs the pool. A separate no-allocation contract would need transitive call checks. |
| Dynamic tuple `.nth()`, tuple swap | Projections, destructuring and `swap` cover the need. |
| Delayed `T?` declarations, implicit `None`, `.unwrap()` | Declarations require initializers; absence is explicit. |
| `when`, ternary, `_ => self` shorthand | `if` expressions and exhaustive `match` cover them. |
| `array(T; N)` spelling | `array<T, N>` is the only spelling. |
| Named lifetimes, general reference returns, borrowed fields | References stay second-class (section 7). |
| General classes and inheritance | Only the `Error` hierarchy derives. |
| Implicit numeric conversions, implicit aggregate cloning | Conversions and copies are explicit. |
| Trap-catching `try/catch` | Traps discard the instance; `try` handles typed outcomes only. |

**Evaluating a new idea.** Ask what concrete code it simplifies, which
existing feature already covers it, whether it is orthogonal to other
constructs, how ownership, evaluation order and cleanup work, whether it
allocates in the guest or host, and what ABI, diagnostic, test and
performance cost it adds. An idea may be rejected, postponed, written as a
library function or reduced to syntax sugar. See the [state and effect decisions](../compiler/research.md#state-visibility-and-effects).

## Owned asynchronous tasks

A private top-level `async fn read(id: u32) -> u32 { let n := await id; n }`
creates a synchronous constructor `read(id)` returning an owned `readTask`.
It also defines `readStep`. These names must be free in the module. A task
stores its owned arguments, completed replies and any pending child. No borrow
or share parameter, external stack reference or outstanding loan crosses a
suspension. Ordinary moves, exclusive access and cleanup apply.

* The linear form has 1 to 32 sequential `let name := await expression;` statements
  followed by one result expression of the declared type. By default requests and
  replies are u32. Use distinct binding names, at most 64 including parameters,
  and at most 128 bytes per identifier. The prefix `__task`, self and explicit
  return are unavailable inside task expressions. The reserved names also
  apply inside string interpolation placeholders.
* `task.poll(None)` starts a task or repeats its outstanding
  `readStep::Pending(ticket, request)` without recomputing the request.
  A first poll ignores any supplied reply. Each later exclusive poll with
  `Some((ticket, reply))` advances one stage only on a matching ticket.
  Tickets start at one and identify a stage within a single task.
* Completion transfers `Ready(value)` once. Further polls give `Closed`.
  Consuming `task.cancel()` or dropping the owner releases the live stage.
  The caller must track task identity, submit each request once, discard
  late completions and cancel external work separately when necessary.
* The host supplies wakeups, permissions and the request protocol. Each
  poll runs synchronously until suspension or completion. No event loop,
  thread, automatic timeout or Promise import is implied.

### Typed requests and child tasks

Add `using(Query, Reply)` after the result type to select two owned types
named in this module. A record can wrap a compound type. Each `Pending`
transfers the request once. Missing or stale replies produce `Waiting(ticket)`
and drop any rejected input. The first poll still starts the task.

In this form, `let n: u32 = await task child(2);` delegates to a local
child with a matching request and reply protocol. The explicit type names
its result. The parent stores the child, forwards each request under a new
parent ticket and delivers a matching reply under the child's own ticket.
Child completion makes the parent eligible to continue in that poll. Ticket exhaustion
closes the task before reuse. Cancellation drops the whole suspended tree.
Recursive inline task layouts and loans across turns remain invalid.

### Cooperative control flow

A direct host request can also suspend in `if await request { ... }`,
`loop if await request { ... }` and `return await request;`. Guards require
a bool reply. Return transfers the reply to the declared result. Each loop
visit issues a fresh ticket. A missing or stale reply leaves the same guard
or return pending. These forms use the structured step protocol below.

A task can suspend at a binding inside an `if` or `else` block, a `loop`,
`loop if`, or an ascending u32 range loop (`..` or `..=`). Bounds are
evaluated once. Use explicit named types for ordinary locals such as
`var sum: u32 = 0;`. Await bindings infer the reply type. A delegated
child needs its result type. Statements can update mutable locals.
An early `return value;`, `break;` or `continue;` ends the current block.
Each edge carries the bindings in the destination scope. Leaving a scope
drops its remaining owners. Reusing a live name or moving a value needed
by a later stage is rejected.

Structured tasks and delegating parents add `Yielded` to the step enum.
Their first request returns `Pending` once, even with the default u32
protocol. Stale or absent answers give `Waiting`. After 64 state transitions
without a result or request, `poll` saves the next stage and returns
`Yielded`. Resume with `poll(None)` on a later turn. A child has its own
budget and propagates a yield to its parent. Cancelling a yielded task
releases its current state. A loop can revisit an await with a fresh ticket.

The bound counts state transitions, not CPU instructions or wall time.
Synchronous calls and expression evaluation must return. Use Worker
isolation for untrusted code. The structured form allows 32 static awaits,
128 stages and 24 nested blocks. A direct tail transfer counts as one
static suspension point.

Parenthesized `(await request)` in a structured task can supply an operand
of an eager expression. For example, `(await a) + (await b)` issues the
second request after accepting the first reply. The first reply belongs to
the suspended task until the expression completes or the task is dropped.
Calls, casts, arithmetic, indexing and simple assignment values use this
rule. Immutable paths, numeric, boolean and character literals and received
replies can be carried forward. The task saves earlier mutable primitive
reads and explicit primitive cast results before issuing a later request.
An earlier unqualified call can also save its result when it names a
single unshadowed non-generic function declared in the same module with
an explicit primitive return type. Declaration order is immaterial.
Ordinary name resolution still applies when the function shares a name
with an intrinsic, such as `swap`. A local binding with the same name
prevents this inference.
The task calls it once, then carries the value in its state. In
`next_key(n.share()) + (await n)` the call updates `n` before the request
reads it. A stale reply does not repeat the call. Bind other earlier
calculations or calls explicitly.

For an eager compound update of a mutable numeric primitive local, the
task saves the original left operand before evaluating the right operand.
Thus `n += (await next_key(n.share()))` adds the reply to the original
value. Saving an operand counts towards the stage and polling budgets.
Bind replies separately for aliases and projected destinations. Use a
branch for a conditional request instead of suspending inside `??=`.
A mutable method receiver cannot span an argument suspension. Put conditional
requests in separate branches. Short-circuit right operands, match arms
and nested function bodies do not implicitly create suspension states.
Write `return`, `break` and `continue` as task statements. An expression
containing one of these jumps cannot be moved into the poll loop.

`loop item in values` can visit an immutable owned List parameter or
explicitly typed local List of primitive numbers, bool or char. The task
stores an index and the current copied value alongside the list. Continue
advances once. Break, cancellation and completion use ordinary owner drops.
A mutable source or a loan into the list cannot span a suspension.

`return await task countdown(n - 1);` inside countdown transfers positional
arguments to the initial state of the same task. The old frame is consumed,
the ticket counter continues, and the current poll keeps its remaining
budget. This uses constant frame depth. Non-tail recursion and mutually
recursive inline task layouts remain unsupported.

See the [control flow probe](../../benchmarks/task-flow/src/main.mb) and
[browser turns](../../benchmarks/async-session/README.md).

The [task tree](../../benchmarks/task-tree/src/main.mb) uses optional
`Agenda.drive` to run a bounded number of ready steps per host turn.

See the [guide](../../examples/guide/src/functions.mb) and the
[fixed-memory regression](../../benchmarks/async-task/src/main.mb).
