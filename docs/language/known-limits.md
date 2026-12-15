# Known language and engine limits

Status: curated user reference, December 2026 Phase F baseline. This page
describes current behavior, not future guarantees. The [language rules](rules.md)
are authoritative; the [feature inventory](feature-inventory.md) records
feature status. See the [modernization progress ledger](../compiler/architecture-modernization/progress.md)
for triaged findings, and the [work packages](../compiler/architecture-modernization/work-packages.md)
for scheduled work. A diagnostic code can have other causes; inspect its
message and source location. Do not assume a reported failure is reproduced
on current main.

## Intentional rules and practical alternatives

| Situation | Current rule / alternative |
| --- | --- |
| SE002 on parameter access or binding | Write `name: borrow T`, `name: share T`; receiver mode precedes self. Use `let x := value` or `let x: T = value`. |
| SE002 on enum syntax | Write `type State [Ready, Done]` without a declaration semicolon; not pub enum. |
| SE002 "syntax nesting is too deep" | Expressions, blocks, types and patterns nest at most 256 levels (`memobits_syntax::MAX_NESTING`). Every link of an operator, call, field or `else if` chain counts one level. Split the code into `let` bindings or helper functions. |
| TE015 on a generic function in `mb analyze FILE` | Standalone file checks have no module resolution and do not specialize generics. Check the code in a project with `mb check`. |
| Missing names / extensions | Import required types or qualified modules; direct module imports activate their public extensions, while selective imports do not. Queue, IntSet, IntMap, Map and Set are available from the embedded Core source when unshadowed. KeyIdentity, KeySet and KeyMap require an explicit collections source dependency. Use pub fields for cross-module access. |
| List or Box storage | `List<T>` and `Box<T>` are in Core. Fixed mode uses a reusable bounded pool; known reachable `with_capacity` and Box requests are estimated when `fixed_heap_pages` is omitted. Later growth or unknown allocations can still exhaust it. |
| Wrong error type | `T ! E` requires Error or an Error-derived type; a plain enum is not sufficient. See outcome rules in decisions. |
| TE017 on call arguments | Use explicit borrow/share conversions where needed. Bind temporary aggregate values first when the current borrowing/receiver gate requires a named place; direct call-result borrows are supported for Strings, Lists, Boxes, arrays, structs, tuples and enums. |
| BE001 / TE022 | A moved owner is unavailable; field/index extraction does not implicitly move non-copyable values. Read by borrow, or use supported explicit replace/pop to take an owner. |
| BE005 | Overlapping live loans are rejected. Keep shared mutation exclusive and end read loans before moving or mutating the owner. Distinct constant indices can be disjoint; dynamic indices are conservative except for the two operands of `swap`, where same-collection dynamic indices are allowed and equal runtime indices are a no-op. |
| List iteration / mutation | Non-copyable List elements are lent read-only; unbox requires an owned Box. Use a mutable place for push/pop/clear/insert/remove. |
| Numeric and text types | Use typed bounds and explicit supported numeric casts; match optional bytes before casting. Checked integer overflow traps; use checked/wrapping/saturating methods when appropriate. UTF-8 bytes are not Unicode scalars. |
| Match syntax | Assignment needs a block arm; inspect enum variants with match. Payload-free enums are automatically `Copy` and `PartialEq`; payload enums need an explicit visible `PartialEq` implementation where admitted. |
| Formatting and artifacts | Use fmt then fmt --check. Normalization alone is not a bug. Ordinary build excludes tests; use build --tests. Host imports require the matching project manifest on artifact execution. |
| Bounds on a generic type's parameter | Declare them on the type (`type Heap<T> where T: Ranked { ... } extend { ... }`); each instantiation selects the implementation visible where it is named, so a private `extend Job of Ranked` in the using module works. A `where T: Ranked` on a method that bounds the type's own `T` is resolved in the declaring module instead, and a caller's private implementation is not found (TE007). |
| User-defined collection keys | The explicit collections source package provides `KeyIdentity.key_id(borrow self) -> u32`, `KeySet<T>` and `KeyMap<K,V>`. Equal IDs define identity; this is not general equality or hashing. `KeyMap.take` removes and returns the stored pair. `KeyMap.read` lends the stored value to a `borrow fn(borrow V) -> R` reader for the duration of the call; there is no escaping reference, mutable lookup or borrowed `get`. See the [collection handoff](../compiler/architecture-modernization/core-and-collections.md#next-steps). |
| Console imports in modules | `extern fn` declarations must live in the root module. Other modules call root wrappers (`pub fn put(v: u32) { write_scalar(v); }`, then `use main::put;`); a circular `use` between the root and a child module is accepted. |
| Reassigning `Box<T>?` and `try` results | `head = f(head)` on a mutable `Box<T>?` and destructuring a heap-owning struct returned by `try ... else` are supported. The FW-07 bounded-memory regressions cover both forms. |

## Engine and tooling boundaries

- Heap-owning records and aggregate references have shape-specific transport,
  layout and forwarding restrictions. LE900 may describe backend limits even
  after type analysis succeeds. The historical String-only wording covered
  List and Box too; see [owned heap implementation](../compiler/owned-heap-foundation.md).
- External package and Component interfaces are bounded, versioned contracts,
  not unrestricted export of every internal type. See [package dependencies](package-dependencies.md)
  and the [Component contract](component-model-contract.md) for admitted
  parameters, results, nesting limits and cleanup.
- The CLI host profile supports write_i32, read_scalar, write_scalar, write_str and read_line.
  The EOF sentinel of read_scalar is 0x110000; read_line returns None at EOF and
  needs the alloc layer. Without it, use `read_into` / `read_line_into` with a
  `share array<u8, N>`; the bytes are not validated by the host, and `buffer.view_str(start, end)`
  validates a range and borrows it as a `string`. A view cannot be returned from a
  function yet (`from` sources must be `string` parameters). Text input and write_str check UTF-8. Other host capabilities
  are not implied by Wasm support. See the [CLI reference](../../crates/memobits-cli/README.md).
- The editor server has bounded navigation/completion and diagnostics; see
  [LSP](lsp.md). Check current formatter rules in [formatting](formatting.md).

## Remaining triaged gaps and deferred investigations

| Finding group | Status and next action |
| --- | --- |
| F08/F09 | Audited in FW-04a (progress ledger): valid `List` F08 shapes pass on `main`. F09 is fixed: whole-struct `borrow`/`share` forwarding from a parameter (directly or through an element/field chain) builds; F32 is fixed in FW-04b. |
| F32 | Fixed in FW-04b: dynamic same-collection `swap(items[i], items[j])` is supported for Lists and arrays; equal runtime indices are a no-op. Other overlapping loans still fail `BE005`. |
| F04 | Partial: scalar fields of an owned struct or tuple returned by a call or constructed as a literal can be read directly. Heap-owning temporary structs also support owned, `borrow`, and `share` receiver methods; their owners are released after the call or an early exit in an argument. User methods and read-only String/List operations support temporary `Box` call results. Explicit `.borrow()` or `.share()` of a temporary aggregate value or a supported projection is supported as a direct internal call argument. Nested fields, indexing and read-only operations can project through temporary aggregate call results; array literals and repetitions can also be indexed, as can owned aggregate results from `if`, `match`, and block expressions. Temporary List owners and List fields also support mutating methods. An owned field can move out through a temporary owner chain whose levels are reference-free structs or tuples, `Box` levels of such structs (at any depth, e.g. `make().inner.name` with `inner: Box<Item>`), and one index of a temporary List (direct or a List field of a temporary owner, e.g. `bag().items[i].name`); an owned element can move from such a temporary List by index. Fixed-array elements cannot move out of a temporary array (the IR has no array element extraction, so this needs a new instruction with validator, ownership and Wasm support). Stored temporary references and escaping borrowed views remain gated; no decision admits them. |
| BE005 | Audited 2026-12-15: no defect found, so no ownership rule changed. Field-precise paths already make distinct fields disjoint below Box, struct, tuple, constant List/array indices and dynamic List indices (`xs[i].a` vs `xs[j].b`), and sibling reads inside one call (`f(s.a.share(), s.b.len())`) pass. The remaining rejections are intentional rules: the same place or a prefix of it (`s` vs `s.a`, `f(xs[0].share(), xs.len())`); uncertain dynamic indices outside `swap` (`f(xs[i].share(), xs[j].share())`, `xs[i]` vs `xs[0]`); different variants of one enum sharing payload storage, including reassigning the enum while a payload binding is live; List mutation or iteration-time mutation while an element or iteration loan is live; whole-owner loans covering every field; and closures, which capture whole variables rather than fields. Regression matrix: `be005_audit_matrix_for_list_box_and_closure_projections` in `memobits-analysis/tests/disjoint_loans.rs`. |
| F38 | Project builds, runs, tests, checks, ownership checks, and LSP report ownership errors in functions that do not depend on a declaration or body with a type error. A body error skips only that body; a declaration error (signature, field, variant, extension header, interface, constant or import) also skips every declaration and body that refers to it, without further diagnostics. Dependency is approximated by name, so an unrelated function that uses the same name is skipped too. Diagnostic IR must validate and no artifact is emitted. Name-resolution and syntax errors, and type errors without a source location, still stop the check before ownership analysis. |
| F39 | Fixed: owned tuples from a call, `try`, `?`, `if`, `match`, block or tuple literal destructure directly. A field or index projection (`record.pair`, `make().pair`) is not a destructuring source; bind the whole owner first. Separately, a block whose tail moves a block-local heap owner (`{ let x := pair(); x }`) still fails IR validation (TE018) for any binding, not only destructuring. A tuple that owns a String, List or Box directly (or through a nested tuple) can also hold String-owning records, destructure them into separate owners and move whole through owned calls. A tuple whose only heap owners are records, such as `(Record, u32)`, is still TE017 when destructured or passed by value. |
| F40 | Leading untyped numeric match arms can infer context from later typed expressions, including generic calls, pattern bindings, blocks and arithmetic. Ambiguous expressions retain their default; deeply nested inference is bounded and can use an explicit result type or suffix. |

F31 is closed. The compiler supports nominal nested owners beside a `List` and
plain nested structs beside an optional `Box`. A derived `Error` with an owned
`string` field can also be returned by value. See the [aggregates](../../examples/guide/src/aggregates.mb)
and [outcomes](../../examples/guide/src/enums_outcomes.mb) guide tests.

Previously reported defects F25 (borrowed match on `List`-payload enums), F26
(consuming match on recursive `List`-payload enums), and F34 (cross-module
anonymous enum alias qualified variants) have been fixed with regression tests;
F29 and F37 were closed in FW-01c and FW-02a.

For a new report include the source, manifest, exact compiler commit,
command, full diagnostics, expected behavior and a minimal reproduction.
Distinguish an intentional restriction, an unshipped accepted feature,
and an actual defect. Avoid disabling borrow or backend validation to
work around a reported gap.

## Open boundaries

Moved from the roadmap on 2026-12-15.

- Borrowed String Option results are available for internal functions with an
  explicit `from` source, including function-value calls and branch joins.
  Nested Option chains preserve the source loan in source and core Wasm.
  Library Components copy borrowed views into owned WIT options, including
  nested chains, with canonical cleanup. Binary package core Wasm calls use
  versioned source metadata and rehome nested Option descriptors to the
  caller's original String, including record fields, fixed arrays, and a
  selected custom enum payload. Untyped raw Wasm conventions remain open.
- Additional WIT host capabilities and broader Component Model support remain
  open beyond the shipped scalar, string, list, record, enum, array and outcome
  slices.
- MEM-01 is partially implemented. Core collections and explicit source-package
  KeyIdentity, KeySet and KeyMap are available, but the original cross-boundary
  allocation and ownership acceptance criteria remain to be verified. L21's
  user key identity projection does not establish general equality or hashing.
