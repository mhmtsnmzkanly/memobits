# memobits-ir

Data structures for a typed, explicit control-flow representation. A `Program`
indexes functions by `FunctionId`; each function has its own `LocalId`,
`ValueId`, and `BlockId` spaces. `CanonicalFunction` retains package, module,
and definition names separately. `parameter_locals` maps each signature
parameter to the local slot initialized on entry. An operand records whether it reads, consumes,
borrows, or shares its source. Branches carry block arguments so value-producing
expressions can join without a second type-inference pass.

`Program::validate` checks indices, definitions, edge arguments, and selected
type relationships. Entry blocks cannot have parameters, and `And`/`Or` must be
lowered as control flow so short-circuit evaluation is preserved. It does not
prove that values dominate their uses, that function bodies type-check
completely, or that ownership rules hold. Producers should return a program
only after semantic analysis succeeds. Spans on
synthetic instructions or edges can be `None`; source-originated uses retain
their original spans.

The IR includes reference-typed parameters and explicit `Borrow`, `Load`, and
`Store` instructions as a data model. Validation checks their structural types
and prevents loaded reference values from being consumed or escaping as owned
values (a loaded primitive reaches an owned position through `Copy`). It does not check loan lifetimes or implement borrow/share semantics;
the ownership gate checks reference-handle availability and loan conflicts.
The Wasm backend emits these operations for supported internal references.
General reference returns and references stored inside aggregate values remain
gated. The compiler has a bounded borrowed String Option result form with
explicit source provenance and specific record, array and enum placements;
those are represented by dedicated IR metadata, not general reference-valued
aggregate storage. See the [Component contract](../../docs/language/component-model-contract.md)
and [package ABI](../../docs/language/package-dependencies.md).

`Program::types` holds nominal user-defined types (`TypeDef`, identified by
`TypeId` and a `CanonicalType` path); `Type::Struct(TypeId)` names one. A struct is
created by `StructNew` (one consumed operand per field, declaration order) and a
field is addressed by `FieldAddr { loan, base, field, access }`, the bounds-check-free
twin of `ElementAddr` that yields a `Reference` to the field type and is read with
`Load`. Validation checks type and field indices, operand count and types, access
modes and shared loan IDs. `FieldAddr` accepts a struct owner or a `Reference` to a
struct (with at most the referent's access). Struct fields and array elements are non-Unit primitives, structs, enums, or arrays of
those at any depth; a struct that contains itself by value, directly or through arrays
and other structs, is rejected by validation. Mixed `FieldAddr` / `ElementAddr` chains
(`a[i].pts[j].x`) address nested aggregates level by level. Structs may be owned,
`borrow` or `share` parameters, function results and block parameters, and a
reference may refer to a struct; a whole-struct `Load` is invalid (fields are
addressed and loaded one by one). `Extract { base, field }` is the single way a field
leaves a struct as an owned value (whole-value destructuring): it reads a struct owner
with `Read`, or with `Consume` on the last extraction, and yields a fresh value of the
field's type. Validation requires that an aggregate extraction with a `Read` base is
followed in the same block by a consuming use (`Extract` or `Capture`) of the same base,
so the whole value is consumed exactly once and no partial move can be expressed.

`Type::Enum(TypeId)` names an enum, defined by `TypeDefKind::Enum { variants:
Vec<VariantDef { name, payload }> }` in the same type table (and id space) as structs. A
variant's index is its tag. `EnumNew { ty, variant, payload }` creates a value with one
consumed operand per payload type of that variant; validation checks the type id and kind,
the variant index, operand count, types, modes and the output type. Payload types follow
the struct field rules (non-Unit primitives, structs, enums, arrays; no references); an
empty enum, duplicate variant names and by-value recursion are rejected. Enums are
aggregates for borrow/share references, owners, parameters, results and block parameters;
a whole-enum `Load` is invalid. `EnumTag { base }` reads the tag of an enum owner (`Read`) or enum reference as a `u32`;
`VariantExtract { base, variant, field }` is the enum twin of `Extract` (same
consume-the-whole-value rule: an aggregate extraction with a `Read` base must be followed
in the block by a consuming use of the base); `TerminatorKind::Switch { tag, ty, targets,
default }` branches on a tag of enum `ty`. Validation checks the `u32` tag and enum type,
unique in-range variants, that every variant has a target or a default exists, and each
edge's block-parameter arguments. `VariantAddr { loan, base, variant, field, access }` (B3) is the enum twin of `FieldAddr`: a
reference to one payload field of an enum owner or enum reference, valid on the arm's path
(dominance is not validated); the validator checks variant and payload ranges, base mode and
access, the output `Reference` type and loan-id uniqueness. `EnumTag` also accepts a `Borrow`
mode on any enum reference.

Compiler-known outcomes use the same enum operations. `TypeDef::entry_outcome`
identifies `T ! E` and `T ?! E` (that is, `T? ! E`) instances for application entry validation and
emission. Nominal Error ancestry is tracked on struct definitions.

## Module layout

- **Core data model** (`src/ids.rs`, `src/types.rs`, `src/ops.rs`, `src/inst.rs`, `src/program.rs`): pure IR data structures and trivial type predicates, re-exported at the crate root (`src/lib.rs`).
- **Type and owner queries** (`src/owner_model.rs`, `src/type_queries.rs`): read-only queries over `Program` and `TypeDef`, including the shared `OwnerTypeModel` transport predicates.
- [Whole-owner transfer](src/owner_model.rs) checks complete record and tuple shapes through a shared type model. Arrays recurse into their element type. List and Box descriptors break inline recursion. A separate reachability check detects live heap storage. See [V2 verification](../../docs/development/owners.md).
- **Heap-string analysis** (`src/heap_strings/mod.rs`, `src/heap_strings/patterns.rs`): `Program::heap_strings()` ownership propagation and shared IR pattern recognizers. `Program::validated_heap()` returns the complete pre-erasure facts with a fresh structural check tied to the borrowed program. Ownership must still be verified separately.
- **Validation** (`src/validate/`):
  - `mod.rs`: `Program::validate` orchestration and operand/output helpers.
  - `types.rs`: type-table, signature, and type-shape validation.
  - `cfg.rs`: edge and terminator validation.
  - `inst/`: instruction validation split by feature domain (`scalar.rs`, `string.rs`, `list.rs`, `aggregate.rs`, `memory.rs`, `call.rs`).
  - `escapes.rs`: read-only provenance and escape checks. Capture destination
    scans apply only to heap locals and read-only operands. Other captures
    cannot trigger either escape diagnostic and still undergo shape checks.
    For long suffixes, a block-local index narrows destination searches to
    later consuming uses of the captured value. The original destination
    checks still decide ownership. Storage is sized by actual uses, never
    by a supplied value ID.
  - `validate/scoped_string.rs`: lexical heap-String scope validation across CFG edges.

## Adding a new IR instruction

1. Add the variant to `InstructionKind` in `src/inst.rs` (and supporting operand/mode types in `src/ops.rs` if needed).
2. Add its structural/type validation in the matching domain module under `src/validate/inst/`.
3. Handle its operand read/consume/escape behavior in `src/validate/escapes.rs` (and `src/heap_strings/` / `src/validate/scoped_string.rs` if it creates or transfers heap ownership).
4. Add focused validation tests under `tests/validation/`.

Run tests with `cargo test --offline -p memobits-ir`.

## Incremental validation

A pass pipeline borrows a fixed input with `VerificationCache`. Validate
that input first. The editor uses `VerifiedRevision` to own the latest
successful program and its global summaries. Neither proof is serialized.

Every revision recomputes heap String propagation and address-taken
targets. It checks type validity and duplicate function paths even when
local checks are reused. The borrowed pass cache requires exact function
equality at the same slot, including spans.

An owned editor revision can additionally prove that a function moved
within the same source. Its old and new outer ranges must have the same
positive length. Before any temporary translation, the verifier checks
that all local, instruction, terminator and operand ranges are nonempty
and inside the new extent. This includes edge arguments. It compares
the entire candidate with the old function at the old coordinates, then
restores the new coordinates even on a mismatch. The baseline stays
immutable. The check uses constant auxiliary space per function and a
per-revision vector of matching slots. No location from a failed check
becomes evidence for another revision.

This proof only replaces the local equality test. It cannot validate
a changed caller against a stale signature, retain old trap positions
or authorize reuse of emitted bytes. See the [signature edit checks](../../docs/development/syntax-reuse.md#editor-revisions).

On a global edit, an identical function can still reuse local checks when
its referenced types (including transitive definitions), heap facts and
function dependencies are unchanged. Direct operands, function constants
and closure constructors depend on their targets' paths, signatures,
parameter mappings and heap facts. Indirect calls compare the ordered
targets matching the call signature after removing capture parameters.
Adding an unrelated function need not invalidate existing callers.

[Structural validation](src/validate/mod.rs) checks types first. For
512 or more functions, at least 128 unchecked functions with five or more
combined locals, values and blocks can justify a second thread. Path
uniqueness is decided across the full program, including reused functions.
Each range reports duplicate paths in place and the caller joins ranges
in function order. Only one such split may be active per process. A
single available CPU, a busy validator or a failed spawn keeps work local.

Keep [function dependencies](src/program/dependencies.rs) and
[type dependencies](src/type_dependencies.rs) synchronized with new
cross-function and type queries. `VerifiedRevision::unchanged_inputs`
excludes heap facts and indirect targets for passes independent of both.
A structural proof alone cannot authorize emission.
