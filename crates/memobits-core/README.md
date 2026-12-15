# memobits-core

This Rust crate supplies integer, String and List operations to the compiler. It has no
dependency on syntax, typed IR, the runtime or a host. Only the backend
requires the optional `wasm-encoder` feature. The guest receives ordinary
Wasm instructions with no dynamic registry or separate Core binary.

## Embedded Memobits source

The [source catalog](src/source.rs) embeds all public types and interfaces
from [collections](packages/collections/README.md) and
[byte I/O](packages/byte_io/README.md). The resolver loads the basic
collections, custom-key collections and byte helpers independently on demand.
Each uses ordinary Memobits type checking, ownership checks and code generation.
Rebuild the compiler after editing the package sources. Existing applications
using only Core names need no manifest changes. For an explicit source
dependency, update its path relative to the consuming manifest to point into
`crates/memobits-core/packages/`. Keep the imports for that dependency on
both sides of a module boundary to preserve nominal identity.

## Extension contract

1. Register the spelling once in [CoreRegistry](src/registry.rs). Today the
   registry covers integer methods with a read-only receiver and at most one
   integer argument. All are allocation-free. The signature specifies signed
   restrictions, parameter type, result shape and allocation requirement.
2. The type checker honors existing user method precedence, then saves its
   choice on the expression fact. Static checks and lowering consume that
   identity. Neither dispatches on a method name. Only scalar results fold.
3. For a new operation with the existing scalar shapes, implement its
   [CoreOperation](src/lib.rs) using a typed action. Specify the parameter and
   result, constant evaluation and emission together. Add the action to
   `Method::Inline`. IR can carry this operation in either unary or binary
   form. The verifier checks receiver, arity, operand and result types.
4. [EmitContext](src/lib.rs) exposes a Wasm function, the input integer
   kind and operand locals. Leave one result on the stack. The backend
   stores that result and owns source locations, frame layout and traps.
   Preserve receiver-before-argument evaluation and capture each operand once.
5. Test the operation at every supported width, including negative values,
   wrong types, invalid arity, constant expressions and standalone execution.
   Update the [runnable guide](../../examples/guide/README.md) for language
   behavior changes.

For example, `(1u8).leading_zeros()` selects a zero-argument count action.
The checker records a u32 result. Folding uses the **u8 receiver** and returns
7. The emitter masks the low eight bits, counts leading zeros in an i32, and
subtracts 24. The result type never determines the input width.

## Boundaries

Bit counts, rotations, bitwise operations and wrapping methods use the
complete inline path. [Saturating and checked operations](src/overflow.rs)
use scratch locals supplied by the backend. The backend owns the option
frame and the type checker owns the tuple type for overflowing results.
Lowering assembles the overflow flag with typed operations.
[Integer power](src/power.rs) and absolute value accept trap callbacks.
[Narrow arithmetic](src/arithmetic.rs) accepts a trap callback
for primitive addition, subtraction and multiplication. Nominal operator
overloads still use the selected function. Adding a new result representation,
memory effect or host operation needs explicit support at the relevant boundary.

See the [migration inventory](../../docs/compiler/architecture-modernization/core-and-collections.md#operation-inventory)
for locations and regression cases.

## Built-in functions

The [intrinsic catalog](src/intrinsics.rs) supplies names, call forms and
arity for seven built-ins. Analysis enforces type, borrowing and ownership
rules. Keep these calls separate from read-only integer methods. For example,
Core emits the Unicode scalar predicate for `char::from_u32` while the
backend stores the optional result using the compiler's memory layout.

## Strings

[StringMethod](src/string.rs) defines the 12 built-in calls handled by
the String reader, their argument counts, first argument kind and allocation
requirements. Resolve these after considering user methods. Record the
selected operation on the expression so lowering can use its identity.
Keep mutation, loan tracking and temporary cleanup in analysis.

The [Wasm32 descriptor](src/descriptor.rs) shares the byte layout
between literal encoding and generated field access. It contains a data
pointer, UTF-8 byte length and allocation header pointer, each four bytes.
The backend supplies the receiver address before Core emits the field load.

## Lists

[Core List helpers](src/list_descriptor.rs) share the descriptor layout with
Strings. Length counts elements. The backend passes a `Heap` value during
compilation to bind reserve and release functions, the capacity field reader
and memory layout. Generated code contains direct calls. Append reserves one
uninitialized slot and leaves element initialization to the caller. The shared
reserve helper reports success as a bool without publishing a replacement
descriptor on failure; `reserve` turns refusal into a guest trap, while
`try_reserve` returns it to the caller. Keep the allocator and the decision to
admit growth separate from element operations.
