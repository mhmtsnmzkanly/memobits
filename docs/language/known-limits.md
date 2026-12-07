# Known language and engine limits

Status: curated user reference, December 2026 Phase F baseline. This page
describes current behavior, not future guarantees. The [language decisions](decisions.md)
are authoritative; the [feature inventory](feature-inventory.md) records
feature status. See the [experimental findings](../findings/experimental-findings-inventory.md)
for individual reports and the [work packages](../compiler/architecture-modernization/work-packages.md)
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
| List iteration / mutation | Non-copyable List elements are lent read-only; unbox requires an owned Box. Use a mutable place for push/pop/clear. |
| Numeric and text types | Use typed bounds and explicit supported numeric casts; match optional bytes before casting. Checked integer overflow traps; use checked/wrapping/saturating methods when appropriate. UTF-8 bytes are not Unicode scalars. |
| Match syntax | Assignment needs a block arm; inspect enum variants with match. An explicit visible PartialEq implementation can support equality where admitted. |
| Formatting and artifacts | Use fmt then fmt --check. Normalization alone is not a bug. Ordinary build excludes tests; use build --tests. Host imports require the matching project manifest on artifact execution. |

## Accepted but not shipped at this baseline

| ID / package | Missing feature | Current alternative |
| --- | --- | --- |
| LANG-16 / FW-02 | Built-in is_some/is_none/is_ok/is_err | Match Some/None or Ok/Err; TE024 may be reported by field lookup. |
| LANG-13 / FW-02 | char to u32, char::from_u32, numeric suffixes | Keep char and integers distinct; use typed numeric bindings and supported scalar/text operations. |
| LANG-15 / FW-02 | Module constant arrays | Initialize a local array; scalar module constants work. |
| COL-08 / FW-02 | List remove/insert | Rebuild using existing List operations if appropriate. |
| LANG-11 / FW-03 | Associated functions without self in extend | Module-level constructor/helper function. |
| LANG-10 / FW-03 | Automatic Copy and PartialEq for payload-free enums | Match, lend by borrow, or use explicit admitted implementations. |
| LANG-12 / FW-03 | Direct string literal to borrow string | Bind the literal to a local owner then borrow it. |
| OWN-08 / FW-04 | Whole-struct forwarding and repeated share loan fixes | Pass supported individual fields; see reported gaps below. |
| COL-08 / FW-04 | Same-List dynamic-index swap, equal-index no-op | Use statically disjoint places or an explicit ownership-safe alternative. |
| LANG-09 / FW-05 | loop if condition | loop with an early break before the body. |
| LANG-14 / FW-05 | Postfix expression ? | try ... else with explicit compatible return. The type operator T? already exists. |
| TOOL-04 / FW-06 | write_str host output | Existing write_scalar and write_i32; integer output is labeled. |
| TOOL-06 / FW-06 | Remaining formatter fixed-point fixes | Report fmt followed by fmt --check failures with minimal source. |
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
- The CLI host profile supports write_i32, read_scalar and write_scalar.
  The EOF sentinel is 0x110000; text input checks UTF-8. Other host capabilities
  are not implied by Wasm support. See the [CLI reference](../../crates/memobits-cli/README.md).
- The editor server has bounded navigation/completion and diagnostics; see
  [LSP](lsp.md). Check current formatter rules in [formatting](formatting.md).

## Reported gaps requiring reproduction or triage

| Finding group | Investigation |
| --- | --- |
| F08/F09 | BE005 repeated/disjoint share loans and LE900 whole List-owning record forwarding; FW-04 ownership audit. |
| F32 | Dynamic List swap; approved extension in FW-04, not general overlapping-loan permission. |
| F25/F26 | Recursive enum with List payload: borrowed and consuming match IR failures; check payload ownership, joins and cleanup. |
| F31 | Mixed List and plain nested record layout rejection; distinct from forwarding. |
| F04 | Temporary aggregate method receiver; stage a named owner and reproduce the exact expression. |
| F34 | Anonymous enum alias variant lookup; determine declaration/identity rule before changing it. |
| F38 | Independent type error hides later ownership diagnostic; safe phase recovery needs investigation. |
| F39/F40 | Heap-owning tuple destructuring after try, and expected type in a literal match arm; reproduce independently. |
| F29/F37 | Diagnostic ordering and missing predicate guidance, FW-01; verify the exact diagnostic candidate before claiming fixes. |

For a new report include the source, manifest, exact compiler commit,
command, full diagnostics, expected behavior and a minimal reproduction.
Distinguish an intentional restriction, an unshipped accepted feature,
and an actual defect. Avoid disabling borrow or backend validation to
work around a reported gap.
