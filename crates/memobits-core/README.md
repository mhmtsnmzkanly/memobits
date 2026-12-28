# memobits-core

This Rust crate supplies integer, floating-point, String and List operations to the compiler. It has no
dependency on syntax, typed IR, the runtime or a host. Only the backend
requires the optional `wasm-encoder` feature. The guest receives ordinary
Wasm instructions with no dynamic registry or separate Core binary.

## Host declarations

The [Rust signature table](src/host.rs) describes the console operations
available to the compiler. Project selection uses their parameter and result
types. The Wasm backend uses their operation identities. The optional
`serde` feature keeps host value types deserializable for project clients.
The [native provider](../memobits-host/README.md) handles I/O on the runner
side. Core never reads host streams or decides which permissions to grant.

## Generic Core operations

The Rust [catalog](src/library/mod.rs) supplies [collections](collections.md)
and [fixed-buffer byte I/O](byte-io.md). Basic collections, custom keys and
byte operations load independently when selected. The [syntax adapter](../memobits-syntax/src/core_library.rs)
constructs generic declarations directly. Its diagnostic labels are never
parsed. Type inference, interface selection, loans, cleanup and Wasm emission
use the same passes as user methods. No Memobits source or package manifest
is embedded or read for these operations.

Edit [collection policies](src/library/collections.rs) or [byte formats](src/library/bytes.rs)
and rebuild the CLI. Core names need no imports. When migrating from an
explicit dependency, remove its manifest entry and imports together across
all modules. Independently supplied packages retain distinct type identities.
The CLI tests keep frozen pre-migration packages for compatibility checks.

## Portable algorithms

The [portable package](portable/README.md) is an optional source dependency.
It specializes algorithms through ordinary calls and provides policy-based
hash tables, incremental JSON, binary cursors, integer text, typed error
context, geometry, statistics and UTC calculations. Qualify exports with
the chosen dependency alias. Add the separate [Unicode package](unicode/README.md)
for clusters, normalization, full case conversion and folding. See the
[Core integration checks](../../docs/development/core.md) for fixed-heap and
host coverage. The Rust crate reads neither source package at runtime.

[Float operations](src/float.rs) lower to width-specific Wasm instructions
and produce either the input type or a boolean. They do not use the integer
registry or call the host.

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

See the [operation inventory](../../docs/compiler/core.md#operation-inventory)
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
