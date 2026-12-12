# Core migration inventory

This inventory tracks the integer, String and List migrations and the next boundaries.
The [Core contract](../../../crates/memobits-core/README.md) describes how to
extend it. The [goal](CORE_GOAL.md) lists planned work.

## Current integer path

All 34 integer method names are defined in the [registry](../../../crates/memobits-core/src/registry.rs).
The checker in [types.rs](../../../crates/memobits-analysis/src/types.rs)
selects a method after considering user extensions and records it in
`ExpressionFact.core_method`. The [static evaluator](../../../crates/memobits-analysis/src/constants.rs)
and [lowerer](../../../crates/memobits-analysis/src/lower.rs) consume that choice.
The evaluator uses the input width even if the expression returns u32.
All receivers are read as integer values. No method in this group allocates
guest memory or imports a host function.

| Family | Count | Result | Emission boundary |
| --- | ---: | --- | --- |
| Population, leading and trailing bit counts | 6 | u32 | Unary Core operation, [bit_count.rs](../../../crates/memobits-core/src/bit_count.rs) |
| Rotations | 2 | Receiver | Binary Core operation, [rotate.rs](../../../crates/memobits-core/src/rotate.rs) |
| Bitwise methods | 3 | Receiver | Binary Core operation shared with primitive operators, [lib.rs](../../../crates/memobits-core/src/lib.rs) |
| Wrapping | 6 | Receiver | Unary and binary Core operations in [wrapping.rs](../../../crates/memobits-core/src/wrapping.rs) |
| Saturating | 3 | Receiver | Typed arithmetic in [overflow.rs](../../../crates/memobits-core/src/overflow.rs) |
| Checked | 8 | Optional receiver | Core emits flag and payload, [numerics.rs](../../../crates/memobits-wasm/src/numerics.rs) stores them |
| Overflowing | 4 | Receiver and flag | Tuple construction and flag calculation during lowering |
| Absolute value and power | 2 | Receiver | Core emits checks, backend supplies trap locations |

The IR verifier rejects malformed inline receivers, argument counts, operand
types and result types. The backend only sees typed operation identities.
Primitive 8-, 16- and 32-bit addition, subtraction and multiplication use
[arithmetic.rs](../../../crates/memobits-core/src/arithmetic.rs) to widen
operands and check bounds. Source-located traps remain backend callbacks.
The separate 64-bit, float and nominal operator paths retain their behavior.

## String operations

The [String catalog](../../../crates/memobits-core/src/string.rs) covers
12 methods. Analysis resolves a name once, respects extension precedence,
and records the selected String operation after separating `List.len()`.
Lowering keeps temporary owners live until the read completes. It keeps a
loan on the named source of a view. The explicit concatenation destination
and mutation paths stay in analysis.

The [descriptor](../../../crates/memobits-core/src/string_descriptor.rs)
defines Wasm32 address, UTF-8 byte length and allocation header fields.
`StringLen` reads the second field. A literal has a zero allocation header.
`concat`, `push_str`, `slice`, `to_utf8_string` and runtime string
interpolation allocate from the guest heap in both memory modes. With
`[build] alloc = false`, they use the fixed reusable pool and trap on
exhaustion; they do not emit `memory.grow`. The host interface and memory
limits are unchanged.

## List operations

The [common descriptor](../../../crates/memobits-core/src/descriptor.rs)
uses the same field offsets for String and List. A List counts elements.
[Core List helpers](../../../crates/memobits-core/src/list_descriptor.rs)
emit initialization, length, capacity, slot append, reserve and shrink.
Capacity uses the allocation size divided by the element width, or the
length for zero-width elements. An empty unallocated owner has zero capacity.

[Module encoding](../../../crates/memobits-wasm/src/module_encode.rs)
supplies allocation and release function indices, header size, the capacity
reader and the address-space ceiling. It includes helpers only when needed.
The allocator, runtime memory limits, element ownership and cleanup remain
in their existing layers. Core Lists work without imports and retain legacy imports. Fixed-mode
modules reserve a bounded reusable pool when needed. See the
[fixed List example](../../../examples/topics/fixed-list/README.md).

## Other boundaries

- The [intrinsic catalog](../../../crates/memobits-core/src/intrinsics.rs)
  defines seven built-ins shared by syntax and analysis. The type checker
  retains specialized ownership and type rules. Core emits the Unicode
  scalar check for `char::from_u32`. The backend writes the validity tag
  and payload for `InstructionKind::CharFromU32`.
- Growth is selected through `CompileOptions.fixed_heap_pages`. The default
  is `None`. Rust callers using struct literals must supply this field or
  use `..Default::default()`. Existing element ownership checks remain in
  analysis. No new platform namespaces are enabled.

## Regression references

- [G6 numerical tests](../../../crates/memobits-cli/tests/g6_numerics.rs)
  cover widths, signedness, evaluation order, diagnostics and static checks.
- [Backend tests](../../../crates/memobits-wasm/tests/backend.rs) and
  [trap reports](../../../crates/memobits-cli/tests/trap_reports_cli.rs)
  check runtime overflow and diagnostic locations.
- [Guide](../../../examples/guide/src/numbers.mb) exercises the public syntax.


## Rust integration changes

The internal IR now carries typed Core operations. Rust consumers matching
former per-method enum variants need to match the Core, Checked or Saturating
variants instead. The syntax numeric module re-exports its previous public
functions, including `rotate` and `bit_count`. Guest imports do not change.
