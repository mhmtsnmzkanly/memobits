# Known language and engine limits

Status: curated user reference, December 2026 Phase F baseline. This page
describes current behavior, not future guarantees. The [language decisions](decisions.md)
are authoritative; the [feature inventory](feature-inventory.md) records
feature status. See the [modernization progress ledger](../compiler/architecture-modernization/progress.md)
and [ownership slice audit](../compiler/architecture-modernization/audit/ownership-slice.md)
for triaged findings, and the [work packages](../compiler/architecture-modernization/work-packages.md)
for scheduled work. A diagnostic code can have other causes; inspect its
message and source location. Do not assume a reported failure is reproduced
on current main.

## Intentional rules and practical alternatives

| Situation | Current rule / alternative |
| --- | --- |
| SE002 on parameter access or binding | Write `name: borrow T`, `name: share T`; receiver mode precedes self. Use `let x := value` or `let x: T = value`. |
| SE002 on enum syntax | Write `type State [Ready, Done]` without a declaration semicolon; not pub enum. |
| Missing names / extensions | Import each required type or qualified module; direct module imports activate its public extensions. Selective imports do not. Use pub fields for cross-module access. |
| List or Box not found (NE003/ME012) | Import `alloc::List` or `alloc::Box`; `[build] alloc = false` disables the heap and alloc imports. |
| Wrong error type | `T ! E` requires Error or an Error-derived type; a plain enum is not sufficient. See outcome rules in decisions. |
| TE017 on call arguments | Use explicit borrow/share conversions where needed. Bind temporary aggregate values first when the current borrowing/receiver gate requires a named place; some direct String/List call-result borrows are supported. |
| BE001 / TE022 | A moved owner is unavailable; field/index extraction does not implicitly move non-copyable values. Read by borrow, or use supported explicit replace/pop to take an owner. |
| BE005 | Overlapping live loans are rejected. Keep shared mutation exclusive and end read loans before moving or mutating the owner. Distinct constant indices can be disjoint; dynamic indices are conservative. |
| List iteration / mutation | Non-copyable List elements are lent read-only; unbox requires an owned Box. Use a mutable place for push/pop/clear/insert/remove. |
| Numeric and text types | Use typed bounds and explicit supported numeric casts; match optional bytes before casting. Checked integer overflow traps; use checked/wrapping/saturating methods when appropriate. UTF-8 bytes are not Unicode scalars. |
| Match syntax | Assignment needs a block arm; inspect enum variants with match. Payload-free enums are automatically `Copy` and `PartialEq`; payload enums need an explicit visible `PartialEq` implementation where admitted. |
| Formatting and artifacts | Use fmt then fmt --check. Normalization alone is not a bug. Ordinary build excludes tests; use build --tests. Host imports require the matching project manifest on artifact execution. |
| Bounds on a generic type's parameter | Declare them on the type (`type Heap<T> where T: Ranked { ... } extend { ... }`); each instantiation selects the implementation visible where it is named, so a private `extend Job of Ranked` in the using module works. A `where T: Ranked` on a method that bounds the type's own `T` is resolved in the declaring module instead, and a caller's private implementation is not found (TE007). |
| Console imports in modules | `extern fn` declarations must live in the root module. Other modules call root wrappers (`pub fn put(v: u32) { write_scalar(v); }`, then `use main::put;`); a circular `use` between the root and a child module is accepted. |
| Reassigning `Box<T>?` and `try` results | `head = f(head)` on a `var Box<T>?` and destructuring a `List`-owning struct bound from `try ... else` fail IR validation (TE018). Bind the call result to a `let` first, then assign or destructure it. |

## Accepted but not shipped at this baseline

| ID / package | Missing feature | Current alternative |
| --- | --- | --- |
| OWN-08 / FW-04 | Repeated share loan fixes; installing heap text through a forwarded share | Whole `borrow`/`share` parameters of heap-owning structs forward to helpers; pass a direct share of the caller's local to a helper that stores new heap text. |
| COL-08 / FW-04 | Same-List dynamic-index swap, equal-index no-op | Use statically disjoint places or an explicit ownership-safe alternative. |
| TOOL-07 / FW-06 | Recorded stdin sessions for interactive examples | Existing examples harness; implementation needs owner approval. |
| LANG-06 / deferred | Function-result defaults | Explicit return or tail expression. |

These accepted items are not a claim that their implementations have landed.
Update this page with verified feature changes; do not treat the planned
syntax as an executable example.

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
| F08/F09 | Audited in [ownership-slice.md](../compiler/architecture-modernization/audit/ownership-slice.md) (FW-04a): valid `List` F08 shapes pass on `main`. F09 is fixed: whole-struct `borrow`/`share` forwarding from a parameter (directly or through an element/field chain) builds; F32 remains for FW-04b. |
| F31 | Audited in [ownership-slice.md](../compiler/architecture-modernization/audit/ownership-slice.md) (FW-04a). Fixed for plain nested structs (FW-07): a nested struct holding only primitives next to a `string` or `List` field is admitted and copied with its owner. A nested struct that itself owns heap storage, `Box<T>?` beside a plain nested struct, and a derived `Error` with a `string` field returned by value still hit `LE900`. |
| F32 | Audited in [ownership-slice.md](../compiler/architecture-modernization/audit/ownership-slice.md) (FW-04a): dynamic same-`List` `swap(items[i], items[j])` hits `BE005` in `loans.rs`; approved for FW-04b without relaxing general overlapping-loan rejection. |
| F04 | Triaged: `(a * b).sum()` on primitive structs already compiles; temporary field projections, `.borrow()`, `Box`, and heap-owning temporary receivers stay intentionally gated pending OWN-01/IFACE-03. |
| F38 | Triaged (architecture task): phase-gated pipeline stops on type errors before ownership runs; requires safe per-function error isolation without analyzing invalid IR. |
| F39/F40 | Triaged (existing rules): F39 heap-owning tuple destructuring stays gated on named locals per [decisions.md](decisions.md); F40 single-pass literal match-arm inference defaults unconstrained literals to `i32` (mitigated by `LANG-13` suffixes such as `0u32`). |

Previously reported defects F25 (borrowed match on `List`-payload enums), F26
(consuming match on recursive `List`-payload enums), and F34 (cross-module
anonymous enum alias qualified variants) have been fixed with regression tests;
F29 and F37 were closed in FW-01c and FW-02a.

For a new report include the source, manifest, exact compiler commit,
command, full diagnostics, expected behavior and a minimal reproduction.
Distinguish an intentional restriction, an unshipped accepted feature,
and an actual defect. Avoid disabling borrow or backend validation to
work around a reported gap.
