# FW-04a Ownership Slice Audit (`LE900` and `BE005`)

Audit target: repository `HEAD` at `b645f03` (findings baseline `eff87dc7c73e7f46ed9961c83a3128ae699698b1`, example corpus `da51430`).
Scope: Read-only audit of `LE900` (F09, F31) and `BE005` (F08, F32) across `memobits-analysis`, `memobits-ir`, `memobits-ownership`, and `memobits-wasm`.

---

## 1. Exact Files, Structs, Functions, and Line Ranges

### 1.1 `LE900` (Backend Layout & Reference Validation — F09 & F31)

- **`crates/memobits-wasm/src/lib.rs`**
  - `diagnostic(message, span)` (`51-59`): constructs `DiagnosticCode::new(Category::StaticOperation, 900)` (`LE900`).
  - `compile_target` (`200-260`): runs `program.validate()` (`217-228`), then `memobits_ownership::check_ownership(program)` (`229-232`), then `program.heap_strings()` (`250`), then `struct_layouts(&program.types)` (`254-257`, wrapping any `Err(message)` as `LE900`), then per-function `validate_string_struct_borrows` (`601`).
  - `emit_string_storage_cleanup` (`4625-4830`, `4631-4633`): immediately returns `Ok(())` when `!type_has_string_storage(types, ty)`; recursively walks `Type::Struct(id)` fields (`4804-4830`).
  - `StructNew` emission (`7103-7141`): copies `FieldStorage::Aggregate(size)` bytes and only calls `clear_moved_heap_source` when `type_has_string_storage(type_definitions, &field.ty)` is true (`7125-7140`).
- **`crates/memobits-wasm/src/layout.rs`**
  - `FieldStorage` (`6-10`), `StructLayout` (`19-37`, notably `has_string_fields: bool` at `27` and `is_flat_string_owner: bool` at `30`).
  - `type_has_string_storage(types, ty)` (`132-158`): returns `true` for `Type::String | Type::List(_) | Type::Box(_)` (`135`), non-empty `Type::Array`, and recursively for `Type::Struct` / `Type::Enum`.
  - `member_layout` (`172-218`): rejects nesting a heap-owning `Type::Struct(id)` unless it is an allowed tuple, error record, or `memobits_ir::is_string_owner_transport(types, nested)` (`194-212`, `LE900`).
  - `struct_layout_at` (`227-461`):
    - Computes `has_string_fields` (`250-252`, `355-357`) via `type_has_string_storage`.
    - Nominal struct field-combination gate (`265-285`): rejects any non-error, non-tuple heap-owning struct when `!memobits_ir::is_string_owner_transport(types, &Type::Struct(id))` and not all heap-owning fields are `"\0tuple"` transport owners -> `Err("unsupported combination of fields in a heap-owning struct")` (`284`, emitted as `LE900`).
    - Inline field layout (`305-351`): `List` fields occupy `list_descriptor::SIZE`/`ALIGN` (`312-317`); nested structs/arrays use `member_layout` -> `FieldStorage::Aggregate(size)` (`214`).
  - `type_layout` (`484-515`): rejects `array<Struct, N>` (`496-506`) when `layout.has_string_fields() && !layout.is_tuple && !layout.is_flat_string_owner` -> `LE900` (`503-505`).
- **`crates/memobits-wasm/src/validation.rs`**
  - `validate_string_struct_borrows(program, function, structs, uses, errors)` (`4-489`):
    - `is_function_wrapper` (`16-21`), `is_string_struct` (`22`: `structs[id.0 as usize].has_string_fields() && !is_function_wrapper(id)`), `is_string_owner` (`25`: `memobits_ir::is_string_owner_transport`), `is_string_struct_ref` (`26-27`).
    - Signature gate (`29-42`): rejects non-transport owned heap-owning structs in signatures (`LE900`).
    - `lent_elements` (`55-88`): admits `Access::Borrow` non-parameter locals assigned exclusively from `ElementAddr`/`FieldAddr`/`VariantAddr`.
    - Local-binding gate (`90-106`): rejects storing a whole `borrow`/`share` reference to any `is_string_struct` in a local (`LE900`: `"whole borrows of heap-owning structs cannot be stored in local bindings"`).
    - `type_owns_string_storage` (`150-198`): returns `true` for `String`, `List(_)`, `Box(_)`, and aggregates containing them; returns `false` for `Type::Reference { .. }` (`196`).
    - `rooted_at_named_owner` (`199-274`) & `is_projection_chain` (`321-349`) & `projected_struct_refs` (`350-375`): allows `FieldAddr`/`ElementAddr` projections on `borrow`/`share` parameters.
    - `single_use_chain` (`381-413`) & call/closure argument check (`431-488`):
      - `447-453`: sets `forwarded_parameter = true` if a call/capture argument is `Source::Local(local)` of type `is_string_struct_ref`.
      - `464-474`: admits `Value` chains (`Borrow`/`ElementAddr`/`FieldAddr`) ONLY if rooted at an owned `type_owns_string_storage` local or `lent_elements` local — explicitly rejecting chains rooted at `borrow`/`share` parameters (`460-461`).
      - `477-488`: emits `LE900`: `"a whole borrow or share of a heap-owning struct requires a named owner and direct use as an internal call argument"`.
- **`crates/memobits-ir/src/scoped_string.rs`** (shared transport predicate used by `analysis`, `ir`, and `wasm`):
  - `OwnerFieldShape` (`1082-1093`), `OwnerTyView` (`1098-1113`), `OwnerStructDef` (`1116-1119`), `OwnerTypeModel` (`1123-1127`).
  - `is_nominal_string_owner` (`1134-1136`), `admitted` (`1138-1166`), `field_shape` (`1168-1188`).
  - `IrOwnerModel` (`1191-1231`), `is_string_owner_transport` (`1235-1245`).
  - `owns_list_aggregate` (`1316-1345`) and `Program::heap_strings` (`31-58`).
- **`crates/memobits-analysis/src/types.rs` & `lower.rs`** (mirrored `OwnerTypeModel` adapters & checks):
  - `types.rs`: `TyOwnerModel` (`11152-11182`), `struct_has_unsupported_nested_string_owner` (`1771-1783`), `admitted_string_owner_struct` (`1787-1789`), `check_call_argument_mode` (`4375-4384`).
  - `lower.rs`: `FactOwnerModel` (`873-919`), `is_flat_string_owner_struct_type` (`921-926`), `is_string_transport_owner` (`1385-1387`), `ExprKind::Struct` (`4220-4303`).

### 1.2 `BE005` (Ownership, Liveness, Place & Lowering — F08 & F32)

- **`crates/memobits-ownership/src/lib.rs`**
  - `check_ownership` (`16-22`): runs `check_moves` (`28-46`, producing `BE001`/`BE003`/`BE004`) and, when `program.validate().is_ok()`, `check_loans` (`411-461` in `loans.rs`, producing `BE002`/`BE003`/`BE004`/`BE005`/`BE006`).
- **`crates/memobits-ownership/src/loans.rs`** (the sole producer of `BE005` in the workspace):
  - Data structures: `LoanKey` (`10-14`), `Root` (`16-24`), `Step` (`29-36`), `Place` (`40-53`), `Provenance` (`81-91`), `LoanInfo` (`93-104`), `Liveness` (`106-111`), `Conflict` (`115-124`).
  - Place overlap: `steps_may_overlap` (`60-67`), `places_may_overlap` (`69-79`).
  - Diagnostics: `conflict_diagnostic` (`149-166`), `address_action` (`171-196`), `feeds_swap` (`201-224`), `place_name` (`244-301`), `Explain` (`304-405`).
  - Liveness: `mark_instruction_uses` (`700-711`), `instruction_operands` (`713-804`), `kill_instruction_def` (`806-817`), `map_edge_liveness` (`819-837`), `compute_block_entry` (`839-877`), `liveness` (`879-978`).
  - Provenance & constants: `is_borrow_option` (`623-679`), `roots_for_owner` (`998-1020`), `address_provenance` (`1026-1090`), `intermediate_addresses` (`1096-1147`), `constants` (`1150-1169`), `transfer_provenance` (`1185-1330`), `provenance` (`1332-1411`), `active_loans` (`1413-1439`).
  - Conflict checking: `check_function` (`463-562`), `check_terminator` (`1471-1555`), `check_transport` (`1559-1586`), `parent_closure` (`1592-1608`), `active_conflict` (`1623-1649`), `first_overlap` (`1652-1656`), `check_reference_read` (`1667-1688`), `check_instruction` (`1691-2134`):
    - Address creation (`Borrow`, `StringView`, `ElementAddr`, `FieldAddr`, `VariantAddr`) (`1724-1812`, `repeated_site` at `1774-1787`, `feeds_swap` label at `1801-1808`).
    - `SwapPlaces` (`1970-1992`).
    - `ListPush` / `ListPop` / `ListClear` (`2040-2064`).
    - Generic non-reference owner operand check (`2083-2120`).
    - `Call` dispatch (`2122-2133`) -> `check_call` (`2154-2237`).
- **`crates/memobits-analysis/src/types.rs`**, **`lower.rs`**, **`lower/calls.rs`**:
  - `.borrow()` / `.share()` typing: `reference_conversion` (`types.rs:4921-5178`), `check_call_argument_mode` (`types.rs:4242-4482`), dispatch (`types.rs:8582-8589`).
  - `.borrow()` / `.share()` lowering: `Builder::borrow` (`lower.rs:1551-1569`), `lower_place` (`lower.rs:2658-2696`), `address_chain` (`lower.rs:2700-2728`), `ExprKind::Call` `.borrow`/`.share` (`lower.rs:4189-4216`), `lower_call` (`calls.rs:6-86`), `lower_call_argument` (`calls.rs:105-193`, specifically `148-166`), `lower_selected_call` (`calls.rs:195-274`).
  - `swap` typing & lowering: `replacement_place` (`types.rs:3876-3960`), `place_type_supported` (`types.rs:3961-3984`), `explicit_swap` (`types.rs:4034-4073`), dispatch (`types.rs:8527-8533`), `lower_swap` (`lower.rs:3045-3052`).
  - Loops, `pop`, `match`/`try`: `use_iteration_loans` (`lower.rs:1589-1597`), `finish` (`lower.rs:1599-1602`), `list_place` (`lower.rs:1900-1917`), `list_target` (`lower.rs:1920-1939`), `lower_loop` / `lower_loop_body` (`lower.rs:3183-3209`), `lower_for_each` (`lower.rs:3371-3499`), `pop` (`lower.rs:4115-4123`), `lower_match` (`lower.rs:4325-4501`), parser `try` -> `ExprKind::Match` desugaring (`crates/memobits-syntax/src/lib.rs:2190-2241`).
- **`crates/memobits-wasm/src/lib.rs`** & **`crates/memobits-ir/src/lib.rs`**:
  - `SwapPlaces` IR validation (`memobits-ir/src/lib.rs:3484-3521`).
  - `SwapPlaces` Wasm emission (`memobits-wasm/src/lib.rs:7642-7703`): bytewise scratch exchange (`scratch = *left; *left = *right; *right = scratch`) using pre-evaluated frame-local addresses from `ElementAddr`.

---

## 2. Root Cause Analysis

### 2.1 F09: Whole-Struct `borrow`/`share` of Structs Containing `List` Fields (`ascii-flow-04`, `boids-01`, `btree-tx-01`, `genetic-vm-01`)

- **Shapes affected:** Both all-`List` structs (e.g. `FlowGraph { nodes: List<Node>, edges: List<Edge> }`, `Tree { keys: List<u64>, vals: List<u64> }`) and mixed `List` + scalar structs (e.g. `Population { individuals: List<Individual>, generation: u32 }`, `Flock { boids: List<Boid>, ... }`).
- **Mechanism:**
  1. `layout.rs:132-158` (`type_has_string_storage`) classifies `Type::List(_)` (and `Box(_)`, `String`) as heap-owning, setting `StructLayout::has_string_fields = true` (`layout.rs:355-357`) for every struct containing a `List` field.
  2. In `crates/memobits-wasm/src/validation.rs:22-27`, `is_string_struct` matches *every* non-closure struct with `has_string_fields() == true`.
  3. Because `is_nominal_string_owner` (`scoped_string.rs:1134-1166`) *does* admit all-`List` and `List`+scalar nominal structs (since `IrOwnerModel::view` maps `Type::List(_)` -> `OwnerTyView::String` at `scoped_string.rs:1197`), `struct_layout_at` (`layout.rs:265-285`) passes for these shapes.
  4. However, **`validate_string_struct_borrows` (`validation.rs:4-489`) still rejects forwarding and local handle bindings for every `is_string_struct`:**
     - **Forwarding a `borrow`/`share` parameter to an internal helper (`fn f(g: share FlowGraph) { helper(g); }` or `helper(g.share())`):**
       - `lower_call_argument` (`calls.rs:148-166`) emits `Borrow { owner: Local(g), access: Share }` -> `Value(v0)` and passes `v0` to `Call`.
       - In `validation.rs:447-453`, any direct `Source::Local(g)` reference argument sets `forwarded_parameter = true`.
       - In `validation.rs:457-475`, any `Value(v0)` chain is only added to `allowed` if its root `Source::Local(local)` satisfies `type_owns_string_storage` (`150-198`, which returns `false` for `Type::Reference { .. }`) or is in `lent_elements` (`55-88`, which explicitly excludes `parameter_locals`).
       - `v0` is also not in `projected_struct_refs` (`321-375`) because it is consumed by `Call`, not `FieldAddr`/`ElementAddr`/`Borrow`.
       - Result: `validation.rs:477-488` emits **`LE900`**: `"a whole borrow or share of a heap-owning struct requires a named owner and direct use as an internal call argument"`. (Pinned in `crates/memobits-cli/tests/cli_cases/strings.rs:1141-1145`.)
     - **Binding a whole `borrow`/`share` reference to a local (`let r := g.borrow();` / `var r := g.share();`):**
       - `validation.rs:90-106` rejects any local of type `is_string_struct_ref` not in `lent_elements` or `parameter_locals` -> **`LE900`**: `"whole borrows of heap-owning structs cannot be stored in local bindings"`.
- **Why this gate is artificial:** In Wasm emission (`memobits-wasm/src/lib.rs`), every struct parameter of mode `borrow`/`share` is already just a 32-bit frame address (`i32`), and `memobits-ownership/src/loans.rs` already tracks parameter reborrows (`LoanKey::Parameter(i)`, `Root::Parameter(i)`) identically whether the pointee is a primitive, `List`, plain struct, or `List`-containing struct.

### 2.2 F31: Mixed `List` + Plain Nested Struct Field (`snake-06`, `LE900`)

**Follow-up status:** The plain nested case described below is fixed. A nested
heap-owning nominal struct beside a `List` field was reproduced and verified
through source and Wasm in
`crates/memobits-cli/tests/d2_nested_owner_transport.rs`. The audit's old
statement that nested heap-owning structs remain rejected is stale for that
shape. The guide also verifies a plain nested struct beside `Box<T>?` and
returning a derived `Error` with a `string` field by value.

- **Shape:** `type Point { x: i32, y: i32 }` + `type SnakeGame { body: List<Point>, food: Point }`.
- **Root Cause:**
  1. `SnakeGame` has `has_string_fields == true` (`layout.rs:250-252`) because `body: List<Point>` owns heap storage.
  2. `struct_layout_at` (`layout.rs:265-285`) rejects any non-error, non-tuple heap-owning struct unless `memobits_ir::is_string_owner_transport(types, &Type::Struct(id))` is true (or all heap-owning fields are transport tuples).
  3. `is_string_owner_transport` delegates to `is_nominal_string_owner(&IrOwnerModel(types), id)` (`scoped_string.rs:1243`, mirrored by `FactOwnerModel` in `lower.rs:875-926` and `TyOwnerModel` in `types.rs:11152-11182`).
  4. In `IrOwnerModel::view` (`scoped_string.rs:1195-1216`), non-heap `Type::Enum(_)` and non-heap `"\0tuple"` structs map to `OwnerTyView::Primitive`, but a non-heap **nominal** `Type::Struct(id)` (`Point`) maps to `OwnerTyView::Struct(id.0)`. `field_shape` (`1178`) only admits `Struct(child)` when `admitted(child)` is true (`owns == true`), so `Point` falls through to `OwnerFieldShape::Other` (`1186`) and `admitted(SnakeGame)` returns `false`.
  5. Result: `struct_layout_at` fails at `layout.rs:284` with **`LE900`**: `"unsupported combination of fields in a heap-owning struct"`. (Pinned in `crates/memobits-cli/tests/d2_nested_owner_transport.rs:321-331`.)
- **Downstream readiness:** Wasm layout/codegen (`layout.rs:214` `FieldStorage::Aggregate(size)`, `lib.rs:4631-4633` `emit_string_storage_cleanup`, `lib.rs:7112-7140` `StructNew`), IR `validate_operand_escapes`, and ABI predicates already handle plain nested structs inside heap-owning structs without heap cleanup or clearing.

### 2.3 F08 Variants: Forwarded `share` & Repeated Calls in Loops (`ascii-flow-03`, `btree-tx-01..04`, `regex-dfa-03`)

Traced on `HEAD` (`b645f03`, where `crates/memobits-ownership/` has been unchanged since `0d4123e`):
- Temporary `ValueId`s produced by `InstructionKind::Borrow { access: Access::Share, .. }` for call arguments are killed at the `Borrow` definition (`kill_instruction_def`) and die at `Call` (`mark_instruction_uses`), so they are not live across loop backedges or subsequent statements.
- `transfer_provenance` on `InstructionKind::Call` (`loans.rs:1303-1324`) only forwards argument provenance into non-reference returns when `is_borrow_option` (`623-679`) is true. `T ! E`, tuples, and scalars yield `Provenance::default()`.
- Therefore, on `HEAD`:
  1. **Same-function `share` forwarding (`ascii-flow-03`, `btree-tx-01`):** Passes for `List`/scalar parameters; hits **`LE900`** (not `BE005`) for heap-owning structs via F09 (`validation.rs:447-488`).
  2. **Borrow loop followed by `share` call (`btree-tx-02`):** Passes on `HEAD` (`disjoint_loans.rs:224-229`) because `iterable_loan` ends when `lower_loop_body` exits.
  3. **`match`/`pop` loop with `share` (`btree-tx-03`):** Passes on `HEAD` (`kill_instruction_def` kills hidden `list element` before `Assign`; `Option<T>` copy has `Provenance::default()`).
  4. **Multiple disjoint `share` parameters in a loop (`btree-tx-04`):** Passes on `HEAD` (`Root::Parameter(0)` vs `Root::Parameter(1)` are disjoint).
  5. **Outcome-returning call with `try`/`match` then loop (`regex-dfa-03`):** Passes on `HEAD` (`T ! E` does not satisfy `is_borrow_option`).
- **FW-04b action:** Add automated regression tests for all five F08 shapes (both `List` and heap-owning struct variants) so F08 + F09 stay locked down together.

### 2.4 F32: `swap(items[i], items[j])` with Dynamic Indices on the Same `List` (`snake-07`, `BE005`)

- `lower_swap` (`lower.rs:3045-3052`) emits two `ElementAddr { access: Access::Share }` instructions (`v_left`, `v_right`) followed by `SwapPlaces { left: v_left, right: v_right }`.
- `address_provenance` (`loans.rs:1058-1073`) maps dynamic indices to `Step::Dynamic`, and `steps_may_overlap` (`60-67`) reports `(Step::Dynamic, Step::Dynamic) => true`.
- When checking `v_right`, `v_left`'s `LoanKey::Site` is live in `active_before`, triggering `BE005` (`1791-1808`, with the `feeds_swap` disjointness label) and again at `SwapPlaces` (`1970-1992`).
- Wasm `SwapPlaces` emission (`memobits-wasm/src/lib.rs:7642-7703`) performs bytewise scratch exchange on the two pre-evaluated, bounds-checked addresses, which is naturally a safe no-op when `i == j` with no leak or double-free.

---

## 3. Key Invariants That Must Be Preserved (FW-04b Guardrails)

1. **True overlapping loans (`BE005`):**
   - Two `Share` loans (or `Share` + `Borrow`/read/write/move/end-scope) on the same local, same field, same constant index (`xs[0]`), overlapping prefix/suffix (`s` vs `s.a`, `xs` vs `xs[i]`), or overlapping enum variants must remain rejected (`BE005`).
   - Passing two dynamic indices to an ordinary multi-parameter call `f(xs[i].share(), xs[j].share())` or holding two live `.share()` handles MUST remain rejected (`BE005`). Only `SwapPlaces` with dynamic-index `ElementAddr` pairs may exempt self-overlap between its own `left` and `right` places, while still checking `active_conflict` against all *other* active loans and preserving `BE005` for `swap(items[0], items[0])` and `swap(s, s)` (`r1_replace_swap.rs:407-420`).
2. **Use-after-move (`BE001`) and handle transport (`BE002`, `BE004`, `BE006`):**
   - `check_moves`, `check_transport`, immutable handle `BE004`, and returned-reference `BE006` remain unchanged.
3. **Aliasing through two paths:**
   - `check_call` continues rejecting `f(a.share(), a.share())`, `f(a.share(), a.borrow())`, `f(s.a.share(), s.share())`, and `f(xs[i].share(), xs[j].share())`.
4. **Independent gate separation & heap safety (F09 & F31):**
   - `Program::validate()` and `memobits_ownership::check_ownership()` remain independent gates.
   - F09 forwarding must not allow whole-struct `borrow`/`share` references to escape in returns/structs/enums or bypass `rooted_at_named_owner` for temporaries.
   - F31 plain-nested-struct admission must not admit recursive by-value structs (`TE026`) or treat plain-only structs as heap owners.

---

## 4. Minimal Reproducer Snippets

### 4.1 F09 (`LE900`): Whole-struct `borrow`/`share` forwarding of `List`-containing structs

```mb
use alloc::List;
type Tree { keys: List<u64>, vals: List<u64> }
fn touch(t: share Tree) { t.keys.push(1); }
fn forward(t: share Tree) { touch(t); }
fn main() {
    var t := Tree { keys: [], vals: [] };
    forward(t.share());
}
```

```mb
use alloc::List;
type Population { items: List<u32>, generation: u32 }
fn count(p: borrow Population) -> u32 { p.items.len() + p.generation }
fn step(p: share Population) -> u32 {
    p.generation += 1;
    count(p.borrow())
}
fn main() -> u32 {
    var pop := Population { items: [], generation: 0 };
    step(pop.share())
}
```

### 4.2 F31 (`LE900`): Mixed `List` + plain nested struct field

```mb
use alloc::List;
type Point { x: i32, y: i32 }
type SnakeGame { body: List<Point>, food: Point }
fn main() -> i32 {
    var body: List<Point> = [];
    body.push(Point { x: 1, y: 2 });
    let g := SnakeGame { body: body, food: Point { x: 3, y: 4 } };
    g.food.x
}
```

### 4.3 F08 Variants (Candidate Reproduction Matrix for FW-04b)

1. Same-function `share` forwarding (`List` passes today; `List`-containing struct hits F09 `LE900`).
2. Borrow loop followed by `share` call (`loop x in xs { ... } append(xs.share(), sum);`).
3. `match`/`pop` loop with `share` call (`match log.pop() { Some(v) => apply(arena.share(), v), None => break }`).
4. Multiple disjoint `share` parameters in a loop (`loop i in 0u32..3 { step(a.share(), b.share(), i); }`).
5. Outcome-returning call with `try`/`match` then loop (`try add_node(nodes.share(), i) else err { return Err(err); }`).

### 4.4 F32 (`BE005`): `swap(items[i], items[j])` with dynamic indices on one `List`

```mb
use alloc::List;
fn main() -> u32 {
    var items: List<u32> = [10, 20, 30];
    let i: u32 = 0;
    let j: u32 = 2;
    swap(items[i], items[j]);
    items[0]
}
```

### 4.5 Negative Reproducers (Must Remain Rejected in FW-04b)

- `f(xs.share(), xs.share())`, `f(xs[i].share(), xs[j].share())`, `f(xs.share(), xs.len())` (`BE005`)
- `swap(items[0], items[0])`, `swap(s, s)`, `var r := items[0].borrow(); swap(items[i], items[j]); r + 0` (`BE005`)
- `let a := xs; xs.len();` (`BE001`)
- `loop x in xs { xs.push(x); }` (`BE005`)
- `let h := xs.share(); push_val(h, 1);` (`BE004`)
- `type Rec { next: Rec, items: List<u32> }` (`TE026`)
