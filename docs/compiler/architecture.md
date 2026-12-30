# Memobits Architecture and Developer Guide

This guide follows the current implementation from source to execution.
See [Core](core.md) for operation contracts, [research](research.md) for
measured tradeoffs and [verification](verification.md) for regression checks.

## A first example

```memobits
pub fn main() -> u32 {
    let text := "mé".concat("mo");
    text.len()
}
```

This program joins two pieces of text and returns the length of the result.
The result is `5` because `len()` counts UTF-8 bytes. The letter `é` takes
two bytes, and `m`, `m` and `o` take one each.

### What happens before the program runs

1. **Read the code.** The compiler recognizes a function, a local variable and
   two method calls. The tree it builds to record this structure is called the
   *abstract syntax tree*, or AST.
2. **Work out what the code means.** The compiler finds the entry function
   declared in the project file. It checks that `concat` takes text and
   produces text, that `text` refers to the new local variable, and that the
   result of `len()` fits the declared return type `u32`.
3. **Turn that meaning into steps.** The compiler rewrites the function into
   an *intermediate representation*, or IR. For this example, the steps are
   roughly “create the joined text, read its length, release the text, return
   the length.” The compiler checks how the function uses and transfers
   ownership of its values.
4. **Write a Wasm module.** The compiler turns those steps into WebAssembly
   instructions. The module includes the original literal bytes, code for
   joining them, and a function named `main` that the runner can call.

### What happens when it runs

The Wasm engine calls `main`. The original text already lives in the
module's memory. To create `"mémo"`, the program reserves space in that
same memory and copies the bytes into it. It reads the length, releases the
space used by the joined text, and returns `5`. The CLI prints the result.

The allocator runs inside the Wasm module. The program can reserve space
without calling a host function. The selected host's `allocator` setting controls
whether guest memory can grow. With `allocator = "fixed"`, concatenation uses
a reusable pool whose size is fixed at instantiation. If the program
called the console instead, the module would declare a **host import**
and the runner would have to supply it. A **Component** can add a typed
external interface, for example by saying that callers receive an unsigned
32-bit result.

### Where a new feature starts

Consider how `text.find("mo")` gets the starting byte position. The parser
already understands `value.method(argument)`. Type checking recognizes the
string method and checks its argument and result. Lowering records a string
search in the IR, and the Wasm backend emits the byte comparison.

The walkthrough below reproduces the example and inspects its Wasm output.
Use [Where to implement a feature](#where-to-implement-a-feature) to look up
the affected source files. The [language rules](../language/rules.md)
define language rules, and the [roadmap](../roadmap.md) records available slices.

## Compilation and execution at a glance

```mermaid
flowchart TD
    A["project.toml and .mb files"] --> B["Project loading and module discovery"]
    B --> C["Parsing and name resolution"]
    C --> D["Type checking and typed facts"]
    D --> E["Lowering to typed control-flow IR and IR validation"]
    E --> F["Ownership checks"]
    F --> G["Wasm layout, ABI, and code generation"]
    G --> H["Core Wasm bytes"]
    H --> I["Wasmi via mb run or mb test"]
    H --> J["Wasmtime via mb run --engine wasmtime"]
    H --> K["Component encoding with typed interface"]
    K --> L["Wasmtime Component execution via mb run"]
```

Source execution compiles to Wasm bytes in memory and passes those bytes to the
runtime. Standalone execution reads the bytes from a file. Application,
library, and test targets select different roots and exports. The library's
exports come from `[exports]`, the application's entry from the selected host, and
the test target discovers `test fn` declarations across the project. A source
module selected for compilation can be checked in full even when its functions
are absent from the emitted call graph.

## Walkthrough from source to result

Run the following from the repository root. The scratch project uses the
default build settings and creates a string whose UTF-8 representation has
five bytes. The source result type is `u32`.

```sh
cargo build -p memobits-cli
mb=target/debug/mb
scratch=$(mktemp -d)
mkdir "$scratch/src"
cat > "$scratch/project.toml" <<'TOML'
[package]
name = "architecture-walkthrough"

[host.cli]
entry = "main::main"
TOML
cat > "$scratch/src/main.mb" <<'MB'
pub fn main() -> u32 {
    let text := "mé".concat("mo");
    text.len()
}
MB

"$mb" project --project "$scratch/project.toml"
"$mb" syntax "$scratch/src/main.mb"
"$mb" resolve --project "$scratch/project.toml"
"$mb" analyze-project --project "$scratch/project.toml"
"$mb" ownership-project --project "$scratch/project.toml"
"$mb" check --project "$scratch/project.toml"
"$mb" build --core --project "$scratch/project.toml" --output "$scratch/text.wasm"
"$mb" run --project "$scratch/project.toml"
"$mb" run "$scratch/text.wasm"
"$mb" run --engine wasmtime "$scratch/text.wasm"
```

The last three commands print `Result: u32(5)`, `Result: i32(5)` and
`Result: i32(5)`, respectively. Wasm uses an `i32` carrier for this return
value. Source execution can display its signedness from the Memobits function
signature. For a standalone scalar export the display uses the Wasm type.
Option and outcome entries use a separate adapter and metadata contract
described below.

### Shared compiler entry points

The CLI and editor use [memobits-compiler](../../crates/memobits-compiler/README.md)
for package resolution, checked programs and WebAssembly emission. The
caller prepares dependencies and presents diagnostics. The editor supplies
open documents as source overrides. CLI builds retain export selection,
metadata, packaging and runtime selection.

### Project loading, syntax, and resolution

For [static resources](../language/static-resources.md), resolution uses
the declaring package root and expands unshadowed calls in reachable
file-backed modules after removing excluded tests. Text enters the normal
literal path. Binary payloads use shared immutable buffers through syntax
and typed IR. The emitter pools equal text and binary contents by byte value.
Only length and checked byte reads accept the opaque binary descriptor.
A static address stays internal to the instance and needs no owner cleanup.

1. `memobits-project` reads the manifest and discovers source modules. The
   default source root is `src`, so the file `src/main.mb` supplies module
   `main`. The configured `main::main` selects the function in that module.
2. `memobits-syntax` parses tokens into a source-spanned AST. The example has
   a local declaration initialized by a call whose callee is a field-shaped
   expression. The second call is the block's tail expression. This structure
   is available through the parser API. The `mb syntax` command reports parse
   success or diagnostics.
3. `memobits-resolve` builds the selected module graph and resolves names,
   imports and visibility. It supplies `core::ops`, Rust-defined collections
   and byte operations and legacy `alloc::List` and `alloc::Box` names in both memory
   modes. Method selection also depends on type information, so resolution
   alone establishes only part of a method call's meaning.

[Project loading](../../crates/memobits-project/README.md) ·
[Syntax](../../crates/memobits-syntax/README.md) ·
[Resolution](../../crates/memobits-resolve/README.md)

### Types, lowering, and validation

Type checking in `memobits-analysis` assigns types to expressions and locals
and records semantic facts such as selected calls, variants, and projections.
In this case it recognizes the intrinsic string methods, checks the string
operands, infers `text: string`, and checks the `u32` tail against the
declared result. `analyze-project` checks types across the reachable modules.
`analyze FILE` is useful for isolated type and loop-control diagnostics.

Lowering turns those facts into a `memobits-ir::Program`. Functions contain
typed locals and blocks. Blocks contain instructions and end in terminators
such as a return or a branch. An operand can read or consume a source.
Projection and reference operations retain information used by the ownership
checker and Wasm emitter. The following sketch uses real instruction names
where shown and omits operand IDs, spans and bookkeeping.

```text
main() -> u32
    materialize the static string values "mé" and "mo"
    InitConcatString(target: text, strings: ["mé", "mo"])
    length = StringLen(source: read text)
    clean up the owned text local on exit
    return length
```

`lower_resolved` validates its output before returning it. The Wasm backend
also validates the IR it receives and checks ownership before emitting code.
IR validation checks representation invariants such as instruction types and
control-flow edges. Ownership checking reasons about moves and loans across
those edges. A new IR instruction that reads a place, moves an owner or writes
through a loan needs the corresponding effects represented for both checks.

The example's concatenation initializes an owner. Reading its length leaves
that owner live. Normal exit releases it. Lowering, ownership checking and
backend cleanup together implement that behavior. A trap can end execution
before the guest runs its normal cleanup. The runtime discards the trapped
instance.

`ownership-project` checks the supported typed IR for ownership errors.
`check` exercises the build path through backend gates and additionally
checks modules and tests across the project. For IR investigation, start in
`lower_resolved`, inspect the resulting `Program` in a focused Rust test or
debugger, and use `Program::validate` to isolate representation errors. The
documented CLI inspection commands report diagnostics and summaries.

[Analysis](../../crates/memobits-analysis/README.md) ·
[Typed IR](typed-ir.md) ·
[Ownership validation](../../crates/memobits-ownership/README.md) ·
[Lowering source](../../crates/memobits-analysis/src/lower.rs)

### Wasm layout and emitted code

The backend lowers values to Wasm locals, linear-memory representations and
helper calls according to their layout. It accounts for function values,
reachable code, static data and needed heap support. Scalar `u32` uses an
`i32`. Strings use guest-memory descriptors carrying a byte address, length
and ownership information. The backend places literal bytes and descriptors
in static data, emits the allocation and copy operations for concatenation,
and reads the length from the result descriptor.

The shortened WAT below shows sections from the walkthrough artifact. The
function body and data payload are abbreviated. Module indices, memory
limits, addresses and helper bodies describe this build and can change with
backend settings or implementation changes.

```wat
(module
  (type (;0;) (func (result i32)))
  ;; Other function types omitted.
  (memory (;0;) 17 65535)
  ;; Mutable globals for stack, trap and heap bookkeeping omitted.
  (export "main" (func 0))
  (export "__mb_stack_overflow" (global 1))
  (export "__mb_trap" (global 2))
  (func (;0;) (type 0) (result i32)
    ;; Concatenate, read the length, release the owner, return the length.
    ...)
  ;; Guest helper functions omitted. The allocator uses memory.grow.
  (data (;0;) (i32.const 1048592)
    "..." ;; Descriptors and UTF-8 bytes for "mé" and "mo".
  ))
```

To inspect the full artifact with a separate Wasm inspection tool, use
`wasm-tools print "$scratch/text.wasm"`. The walkthrough module has zero
imports, one memory, a data segment and the entry plus runtime bookkeeping
exports shown above. The compiler can also attach custom sections for
Memobits entry metadata and trap source locations. Core Wasm type validation
and Memobits ABI validation check different invariants. A structurally valid
Wasm module can still violate the entry or host contract.

[Wasm backend](#backend-reference) ·
[Guest heap](#guest-allocator) ·
[Artifact output and ABI](#artifact-output) ·
[Backend entry points](../../crates/memobits-wasm/src/lib.rs)

### Runtime engines and entry adapters

The core runtime loads the module, validates supported imports, supplies
authorized host functions, instantiates the module and invokes the selected
export. It uses fuel and trap information to report execution failures.
Source runs and tests use Wasmi. Component runs use Wasmtime when that CLI
feature is enabled. Each source-level test runs in a fresh instance. The CLI
formats runtime values and diagnostics.

A supported option or outcome application entry needs more than a scalar
carrier. The Wasm backend emits an entry adapter with the expected
representation, and `memobits-entry-abi` defines the private metadata used
by the runtime decoder. An entry representation change belongs in the
producer, metadata contract and consumers together. Verify successful and
failing variants as well as malformed metadata.

For supported outcome entries, `main` returns the address and size of a
caller-owned cell in `__mb_entry_memory_v1`. The [decoder](../../crates/memobits-runtime/src/entry.rs)
interprets it using the private `memobits.entry` section. Scalar nested
options support up to 32 levels. `T ?! E` is an optional success inside
a result. Preserve the distinction between absence and an error. Use the
[Component contract](../language/component-model-contract.md) for WIT exports.

[Runtime](../../crates/memobits-runtime/README.md) ·
[CLI](../../crates/memobits-cli/README.md) ·
[Entry ABI](../../crates/memobits-entry-abi/src/lib.rs)

## Guest memory, host capabilities, and Components

The [manifest](../../crates/memobits-project/README.md) selects the entry,
memory policy and permission requests for a host. At startup the runner
checks required permissions against the grants and keeps the decision
fixed for that execution. Denied optional calls return an error value.

These boundaries apply independently. A Core Wasm module can contain an
allocator, require a host import, or do both. A Component adds a typed external
interface around its embedded modules.

| Case | What changes | Where to investigate |
| --- | --- | --- |
| Fixed guest memory with `allocator = "fixed"` | Literal reads do not allocate. Concatenation, List growth and Box construction can allocate within a reusable fixed pool. The module cannot grow its memory. | [Memory policy](../language/rules.md#11-memory-and-platform-layers), [fixed-pool tests](../../crates/memobits-cli/tests/alloc_layer.rs). |
| Core Wasm with guest allocation | The walkthrough embeds the allocator and uses guest linear memory. It needs zero host function imports. | Backend heap, string descriptors and cleanup. |
| Declared host capability | Console imports support integer output and Unicode scalar input/output. Standalone execution checks the embedded requests and explicit grants before linking. | Manifest validation, extern resolution, emitted import, runtime linker. |
| WebAssembly Component | The embedded module is adapted to Component types. The walkthrough exposes a scalar `u32` result while its internal string remains guest state. | CLI Component encoder, Component contract, Wasmtime Component runtime. |

```sh
"$mb" build --core --project examples/topics/core-only/project.toml --output "$scratch/core.wasm"
"$mb" run "$scratch/core.wasm"
"$mb" build --core --project examples/topics/host-capability/project.toml --output "$scratch/host.wasm"
"$mb" run "$scratch/host.wasm" --allow console
"$mb" build --project "$scratch/project.toml" --output "$scratch/text-component.wasm"
"$mb" run "$scratch/text-component.wasm"
```

The core-only example prints `Result: Ok(i32(57911))`. The host example
prints `Host i32: 42` followed by `Result: i32(7)`. The Component walkthrough
currently prints `Result: i32(5)` through the CLI. Its unsigned external
interface can be inspected independently of that display. An internal type
being compilable leaves its external representation as a separate design
decision. WIT `string`, for example, requires a contract for validation,
allocation, transfer and post-return cleanup.

[Core-only example](../../examples/topics/core-only/README.md) ·
[Host capability example](../../examples/topics/host-capability/README.md) ·
[Component example](../../examples/topics/component/README.md) ·
[Component contract](../language/component-model-contract.md)

## Backend reference

Current details of the Wasm backend: value representation, traps, memory
layout, the guest allocator, host import wrappers and artifact output. The
[typed IR](typed-ir.md) and [guest allocator](#guest-allocator)
describe the stages around it.

### Control flow and values

An explicit program-counter dispatcher loop can encode arbitrary IR control
flow, including graphs that are not reducible to nested source constructs.
For 2 through 512 blocks, nested Wasm labels let forward edges exit
directly to their destinations. An argument-free forward arm can use
`br_if`. The other arm performs its own assignments only when selected.
When entry is zero, the backend checks every terminator, including
switch defaults, for backward or self edges to nonzero blocks. With no
such targets, dispatch always starts at zero. With one such target,
`br_if` distinguishes it from zero. Other structured graphs use
`br_table` with a trapping default. Larger graphs retain a comparison
chain to bound nesting.
A [single-entry loop](optimizer-dispatch.md#single-entry-loops) with
an adjacent body and argument-free edges can branch back directly
without entering the dispatcher on each iteration.
Short-circuit expressions retain their existing branches. Scalar edge
arguments are staged on the operand stack before updating target block
parameters. Sequential copies would corrupt swaps and some loop backedges.

Primitive representations use Wasm integer or floating-point types. Supported
function values use table indices and signature-checked indirect calls. Unit
calls have no Wasm result; the IR uses an internal zero where a value slot is
required. Unsupported IR must never be silently reinterpreted.

### Numeric representation

bitwise operators (and `bit_and`, `bit_xor`, `bit_or`) and the shifts exist for
all eight widths (`memobits-wasm/src/numerics.rs`):

- Wrapping `add`, `sub`, `mul` use the native instruction and re-normalize the
  8- and 16-bit results (mask or sign-extend). `wrapping_neg` is `0 - x`.
- Saturating `add`, `sub`, `mul` compute the exact result in `i64` for the
  narrow widths and clamp it; the 64-bit widths use the same overflow tests as
  the trapping operators and select the minimum or maximum.
- Checked operations produce the scalar option `T?` in a frame cell. The
  overflow flag is the option tag (Some = 0, None = 1); a zero divisor, the
  signed `MIN / -1`, and a shift count at or above the width are `None`.
  `MIN % -1` is `Some(0)`. `checked_neg` is `0 - x`.
- Shifts take a `u32` count. `<<` and `>>` trap when the count is at or above
  the width (a constant count is a compile error); `wrapping_shl`/`wrapping_shr`
  mask the count with `width - 1`; `checked_shl`/`checked_shr` return `None`.
  `<<` discards the high bits (re-normalized for narrow widths) and `>>` is
  arithmetic for signed types (`shr_s`) and zero-filling for unsigned types.

### Function values

A function value is one `i64`: the low 32 bits are its slot in the module's
function table, the high 32 bits an environment pointer (always 0 until closures
exist). Before encoding, the backend erases every function type to `u64`
(`function_values.rs`), so locals, fields, array and List elements, enum
payloads and call arguments need no special case. The heap-ownership facts are
computed on the typed program first, because they follow a call through a
function value to every address-taken function of the same signature.

The table has one slot per function that is used as a value and reachable, plus
slot 0, which stays empty; an active element segment at offset 1 fills the rest.
A function used as a value is `i64.const <slot>`. A call through a value pushes
the arguments (and the hidden result pointer of an aggregate result), checks
`slot - 1 < slots` (otherwise trap reason 13, below), and `call_indirect`s with the
Wasm type of the callee's signature (signatures are deduplicated with the
functions' own types). Modules without function values have no table or element
section. Function values cannot be exported or returned by the entry function.

#### Owned closures

Every function type is represented as a wrapper struct `{ call, env }` (a
tuple-like IR struct named after the signature; the representation does not
depend on any other code, and `fn` and `var fn` of one signature share it):
`call` is the function value above, `env` a `Box` (empty, no heap, for a function
name, a literal without captures and a frame closure) of a
compiler-made enum with one variant per closure literal (plus `Plain`). The
variant holds the captured values. `ClosureOwned` builds `call` for a box: the
environment word is the address of the enum value inside the heap block (box
block + content offset). The table thunk of an owned closure computes each
capture address as `env + payload offset of the variant field` and calls the
lifted function with those addresses (a frame closure's thunk loads addresses
from its frame record instead). Release is ordinary struct/enum/box release: no
special code. Whether a closure may change its environment is a type property
(`var fn`) checked at compile time, so the slot word carries no flag and
indirect calls have no extra mask or trap. Modules without function values are
unchanged.

### Trap reporting

Every checked failure (integer overflow, division by zero, array bounds, input
range checks) must name its reason and source location instead of surfacing as a
bare `unreachable`.

**Record.** The module exports one mutable `i32` global, `__mb_trap` (global 2
when the module has frames, otherwise its only global). Immediately before a
checked trap, generated code stores `(location_id << 8) | reason_code` into it
and executes `unreachable`; that is one `i32.const` plus one `global.set` per
check site, inside the already-failing branch, so the success path is unchanged.
Location id 0 means unknown; ids are allocated per trapping instruction in
program order, starting at 1 (at most 2^23 - 1).

| Code | Reason | Message |
|---|---|---|
| 1 | Add | integer overflow in addition |
| 2 | Subtract | integer overflow in subtraction |
| 3 | Multiply | integer overflow in multiplication |
| 4 | Negate | integer overflow in negation |
| 5 | Division | native division site, see below |
| 6 | Remainder | native division site, see below |
| 7 | DivisionOverflow | integer overflow in division (narrow `MIN / -1`) |
| 8 | IndexOutOfBounds | array index out of bounds |
| 9 | ArgumentRange | argument out of range for its parameter type |
| 10 | HeapAllocation | guest heap allocation failed |
| 11 | ShiftCount | shift count must be less than the bit width |
| 12 | AssertionFailed | assertion failed (`assert(false)`) |
| 13 | InvalidFunction | call through an invalid function value (outside the function table) |

Codes 5 and 6 are stored *before* a native Wasm division, which traps by itself.
The host refines them by the native trap kind: divide-by-zero gives "division by
zero" or "remainder by zero"; integer overflow gives "integer overflow in
division". After an `unreachable` trap these two codes are ignored (they may be
left over from an earlier successful division). Stack exhaustion keeps its own
flag, `__mb_stack_overflow`, and `RE008`.

**Location table.** The backend returns the span of each location id
(`compile_traced` -> `Compiled::trap_sites`; `compile_with` drops them). It has
no source text, so the driver resolves spans to file, line, column, caret width
and the source line, and appends them as a Wasm custom section named
`memobits.traps`: UTF-8 text, first line `memobits-traps 1`, then one line per
id (id = line number - 1): `file<TAB>line<TAB>column<TAB>width<TAB>text`. The
section is embedded by default for both `mb build` and source `mb run`.
The stored line text lets the runner report locations without source files.
`memobits-runtime` reads `__mb_trap` after a trap and returns
`RunError::Checked { reason, location }`; the CLI renders it as `RE007` with a
caret snippet. Without a location table, checked traps fall back to the
generic trap message.

`mb build --split-debug` detaches trap tables after final packaging and
writes a separate `.debug` file bound to the published Wasm digest.
The [native runner](../../crates/memobits-runner/README.md#detached-trap-locations)
checks the artifact locator before restoring tables in memory. Both
native run commands and `mb test FILE.wasm` require an explicit
`--debug-file PATH` to restore locations. Bundled packages retain their
original bytes.

The `file` field is the source directory's name plus the module path
(`math::vector` is `src/math/vector.mb`), never the builder's absolute path, so an
artifact does not reveal the build directory through this field. The size
of the table depends on the number of checks and the length of their source
lines. Use `mb size FILE.wasm` to inspect the actual custom sections.
`mb build --core --strip` omits the root table without writing a debug file.

### Memory layout and stack

The target memory layout places 16 reserved bytes first, followed by the
configured stack, static data, and the heap. Address zero is unused.
`static_data_start(stack_size)` in `crates/memobits-wasm/src/lib.rs` marks the
first address after the stack. The private [outcome entry adapter](#runtime-engines-and-entry-adapters)
places its caller-owned return cell there. Reachable String literal data
follows that cell, or starts just after the stack when the cell is absent.
The checked static layout planner places these regions and rounds the
final end up to 64 KiB pages. The
[guest allocator](#guest-allocator) places growable storage
after the literal data.

The stack size is the host setting `stack_size` (bytes, default 1 MiB,
a multiple of 16 between 4 KiB and 256 MiB), passed to the backend as
`CompileOptions::stack_size` (`compile` uses the default; `compile_with` takes
options). Frames grow upward, 16-byte aligned, with the stack pointer in
global 0. There is no per-function frame limit: a frame larger than the
configured stack is an LE900 diagnostic naming the frame size and the stack
size, with a hint to raise `stack_size`; layout arithmetic is checked.
The prologue compares the unsigned base with the last valid base computed
from the limit and frame size before adding the size. A fresh dispatcher
local already holds zero, so only a nonzero entry needs initialization.
Entering a frame that does not fit sets the exported flag global
`__mb_stack_overflow` and traps with `unreachable` before the stack pointer is
touched; `memobits-runtime` reports that as `RunError::StackOverflow`
(`RE008`). Storage placement is a backend decision; language rules, IR and
ownership do not depend on it. Memory, flag and layout remain experimental ABI.

### Fixed array checks and cell transfers

Within a single basic block, the Wasm emitter can reuse a successful
unsigned array check on the same register for an equal or longer array.
It keeps the first check on every loop iteration and retains trap site
numbering. Assignments (including fused destinations), calls, stores and
unrecognized operations discard the fact. Debug probes, memory-backed
indices and dynamic List lengths do not use this shortcut.

For inline array copies, incoming array cells and aggregate List element
moves, widths of 1, 2, 4 and 8 bytes use one unaligned load followed by
one store. This reads the full source before any write, including on
overlap. Other widths and variable-length shifts retain `memory.copy`.
The lifetime of an element and the cleanup of its contents are unchanged.

For a primitive List push in a block ending with an unconditional jump
to itself or an earlier block, the non-debug emitter can use a direct
slot when the element width is a power of two. The unsigned length
must be strictly less than the whole-element capacity. This proves the
increment and byte offset fit the existing block. Missing and full
blocks still go through the regular append helper, including its
allocation failure path. Aggregate moves and cleanup remain unchanged.

A non-debug [single-entry loop](optimizer-dispatch.md#single-entry-loops)
can prefill a numeric List when the header compares two plain `u32`
locals with `<` and the body only binds the range variable, increments
the cursor by one and pushes an invariant value. The emitter matches
the exact captures and assignments. An indexed value, an address-taken
cursor, another effect or a different control flow retains scalar code.

For a nonempty range the candidate prefix has `end - cursor - 1`
elements. Compare the current length plus this count in `i64` with
whole-element capacity. On success, initialize only the spare suffix,
publish its length and set the cursor to `end - 1`. The last scalar
iteration defines the final locals and values. An empty prefix or a
failed guard leaves the original loop and its allocation sites intact.

The fast path uses `memory.fill` for literal zero and invariant byte
values. Invariant 16-bit and 32-bit integer locals use a counted store
loop with the capacity check outside it, preserving every byte of each
value. Signed and unsigned elements use the same storage widths.
The allocation policy, descriptor layout and disposal rules are unchanged.
Instruction fuel costs may differ with the emitted code.

### Guest allocator

[`string_heap.rs`](../../crates/memobits-wasm/src/string_heap.rs) holds the private allocator shared by String,
List and Box. A block is an 8-byte header (`capacity` at offset 0, `next` at
offset 4) followed by `capacity` payload bytes; a descriptor's data pointer is
`block + 8`. `next` is only meaningful while the block is on a free list, which
is why the iterative release worklists (see below) may borrow it while the
block is still allocated; `capacity` is never touched by them.

Free blocks live in segregated size classes. A small static table (bitmap word
plus one list head per class, `TABLE_BYTES` = 216 bytes, reserved beside the
other static regions and zero-initialised by fresh memory) holds 52 classes:
exact four-byte steps from 4 to 32 bytes, then four classes per octave
(40, 48, 56, 64, 80, 96, ... up to 65,536 bytes). A request up to 65,536
bytes rounds up to its class size and pops the head of the lowest
non-empty class at or above it (one `ctz` over the bitmap). Small blocks
retain exact class capacities. Small release recomputes the class from
the capacity and pushes the block in O(1).

Larger free blocks share a first-fit list (`FREE_GLOBAL`, global 4).
A small request with no fitting class can also take its head. On either
path, the allocator splits a fitting large block only when the remainder
after the aligned payload and a new 8-byte header exceeds 65,536 bytes.
The new tail goes to the front of the large list. Smaller remainders
stay in the granted capacity. For example, a 160,008-byte free block
can satisfy two 80,000-byte requests without extending the heap.

Large release handles an empty list and a single neighbor directly. On
longer lists, each nonterminal node stores conservative lower and upper
address bounds for its list suffix in the first eight bytes of its free
payload. The header and the 216-byte class table keep their original sizes.
Removing a node can leave a wider estimate. Splitting copies the original
head's bounds to the new head before writing the tail header, which can
overlap the old upper bound for a four-byte request. A singleton needs
only its actual header.

A strict gap between the released range and those bounds rules out all
neighbors. Otherwise release still examines at most the first eight
large free blocks in list order. Cached addresses are never dereferenced
or used to prove adjacency. Only matching endpoints from actual headers
allow a merge. The lower address becomes the combined start and the
internal header becomes usable payload. Each comparison uses the updated
range. This keeps release work bounded. Allocation still has worst-case
linear search. No live data moves and only linked free blocks are probed.
Small classes do not merge, including small prefixes carved from a
large block. Previously skipped or deeper neighbors may remain separate.
Total free space therefore does not guarantee a successful request.

A failed reservation returns zero without changing free lists or the
cursor. Fallible operations such as `try_reserve` report refusal to the
caller. Infallible operations such as `push` trap on refusal.
Heap extension combines the header and alignment bias in 64-bit arithmetic
before checking the end address. Fixed mode never grows memory.
Programs that never use the heap emit no allocator. Heap programs include
the 216-byte table and allocator code.

### Host import wrappers

A body-less `memobits:console` import is called through a generated wrapper
function when its guest signature differs from the host's core signature. The
wrappers live in one ordered list (`HostWrapper` in `lib.rs`) because their
bodies must follow their function-section entries. `write_str` unpacks a String
descriptor into `(ptr, len)`; `read_into` / `read_line_into` pass an array
address and its declared length. `read_line` is the only import that maps to two
raw imports: `read_line_len() -> i32` and `read_line_copy(ptr, len)`. Its wrapper
receives the caller's hidden result pointer, asks for the length, reserves a
block with the allocator's reservation helper (a failed reservation traps), has
the host copy the line into `block + 8`, and writes the `string?` cell (tag `0`
is `Some`, `1` is `None`, descriptor at the payload offset). Because one IR
function owns two import indices, every later function index shifts by one;
`read_line_imports` carries that shift through the helper indices.
`Program::heap_strings` treats the `read_line` import as a heap source, so a
bound `Some(line)` is released at scope exit.

### Owner cleanup

The [ownership checker](../../crates/memobits-ownership/README.md) tracks
moves and live loans. The Wasm backend emits cleanup for owned strings,
Lists, Boxes and their containing values. A move transfers the release
obligation. Borrowed views and static literal bytes do not own the storage.

The [shared owner model](../../crates/memobits-ir/src/owner_model.rs)
classifies a complete inline shape as plain, owning or unsupported.
Analysis, lowering and IR validation supply type adapters. The backend
stores the result on each record layout so signature and extraction
checks agree. A zero-length array contributes no live slots. A List
or Box ends inline traversal at its descriptor. The allocator still
needs the element type to release live contents.

An owned slot is initialized in source order. Before a later operand
can exit, lowering records its cleanup obligation in a lexical local.
After transfer the old descriptor no longer owns a block. The IR tracks
exclusive reborrows back to the original owner or incoming parameter.
A mutable by-value parameter owns its own value. A local reference is
an address and never acquires a release obligation for the referent.
See the [tests and remaining limits](../development/owners.md).

- Check the active variant before walking an enum payload. For records
  and arrays, distinguish whole-owner transfer from an in-place field or
  element read. Test replacements with [owned fields](../../examples/guide/src/ownership.mb).
- A List can move its elements to a larger block. Release the previous
  storage without destroying transferred elements. A failed reservation
  must leave the original owner usable for fallible operations.
- Exercise early exits, overwritten values and refused allocations with
  [repeated calls](../../crates/memobits-cli/tests/fw07_memory_stability.rs).
  A stable page count alone cannot establish that all owners were released.

### Recursive owner release

A type that reaches itself through a `List` or `Box` element needs a finite
release walk. Even acyclic types can generate exponential code when each
level holds two Lists of the preceding type. The [cleanup planner](../../crates/memobits-wasm/src/recursive.rs)
shares cyclic walks and repeated owner subgraphs whose expansion would visit
more than 16 nominal nodes. It stops counting at that threshold. Zero-length
arrays have no cleanup edges. This cutoff only selects code generation.

For each selected type the emitter appends two private `(i32) -> ()` helpers
after the thunks. Both take the address of the value. One releases its live
owners. The other clears only the source descriptors after a move. Scratch
depth is memoized within a walk, and a helper uses its own scratch locals.
The compiled-body cache includes the ordered helper types and their base
function index when present. Optional float formatters and thunks can move
those indices even if an owner's own body and signature stay the same.

A release helper defers any List or Box position whose element reaches a
helper. It pushes the item onto an intrusive worklist with a global head per
container and element type. These heads follow the fixed globals and any
training counters. Box items link through the block header's free-list word.
List items link through the descriptor's data word. Only the outer release
site calls the shared `() -> ()` drain function, which processes pending items
in a loop. Calls between helpers follow acyclic inline fields, so the call
depth is independent of the number of runtime nodes. No extra heap storage
is used. A module without an allocator skips traversal of heap contents,
including when clearing an empty List with recursive elements.

The [Wasm tests](../../crates/memobits-wasm/src/tests.rs) check emitted size
growth, validate the modules and inspect live blocks after moving and
releasing shared subgraphs. The [Box tests](../../crates/memobits-cli/tests/h4_box.rs)
exercise iterative release of deep recursive values.

A `Box` is a one-pointer cell (`box_cell.rs`, 4 bytes): the address of a block
holding one value at `CONTENT_OFFSET` (8), or 0 when empty.

### Host calls

The same allocator serves `host::cli::args::get` and `host::cli::env::get`. The
[input bridge](../../crates/memobits-runtime/src/inputs.rs) repeats each
lookup against an immutable snapshot when copying. An intervening call
from a dependency cannot replace a pending result.

Follow `read_line` from the [text I/O example](../../examples/apps/text-io/README.md)
through these boundaries.

1. [Core](../../crates/memobits-core/src/host.rs) describes a single source
   operation returning `string?`. [Project selection](../../crates/memobits-project/src/hosts.rs)
   makes it available to a CLI target that requests console access.
   The [resolver](../../crates/memobits-resolve/src/permissions.rs)
   constructs the virtual `host::cli::io` module and applies the same
   [Core permission checks](../../crates/memobits-core/src/library/permissions.rs)
   to optional calls through module and function imports.
2. The [backend](../../crates/memobits-wasm/src/host_imports.rs) recognizes
   the operation and emits the length and copy imports. Guest code
   reserves string storage between the calls. Direct and qualified
   calls share one physical import for each operation. Their
   adapters retain the caller's ownership mode.
3. The [runner](../../crates/memobits-runner/src/lib.rs) resolves required
   and optional access at startup. The engines validate physical imports
   and link the authorized callbacks or denied stubs.
4. The [host provider](../../crates/memobits-host/README.md) reads UTF-8
   from stdin and checks the destination before copying the pending line.
   Two executions cannot consume each other's pending bytes.

The standalone runner does not link the compiler. The compiler does not
embed Memobits source files for host operations.

### Shared export ABI

The [compiler](../../crates/memobits-compiler/src/lib.rs) sends an
application entry or library export table to
[`compile_core`](../../crates/memobits-wasm/src/lib.rs). The selected
`ExportAbi` determines which helpers the module must expose. Bare
emission, package transport and Component wrapping share validation,
ownership checks, function emission and trap-site tracking.

`ExportPlan` inspects a signature before emission and again at the Component
boundary. It selects memory and release hooks for owned aggregates, borrowed
package arguments and outcome error text. Source resolution identifies nominal
variants. Each encoder computes its physical offsets. The Component adapter
limits flattened input to 16 slots, counting pointers and lengths separately.

The [ABI module](../../crates/memobits-wasm/src/abi.rs) maps each primitive
to its metadata tag, Core slot and WIT type. For example, `i8` and `u32`
share an i32 slot while retaining distinct tags and interface types. Unit
has no exported result slot. The entry writer and Component verifier also
share error field classification and ordered enum descriptors. Physical
offsets and canonical cleanup remain the responsibility of each adapter.

The [packager](../../crates/memobits-cli/src/project_commands.rs) either
finishes the standalone module or passes its Core bytes to the
[Component encoder](../../crates/memobits-cli/src/component.rs). The
encoder lowers imports, instantiates modules and lifts exports. WIT text
alone cannot do this. Select memory and allocator exports before Core
emission so that the wrapper has the hooks it needs. The two paths may
therefore produce different embedded Core bytes for the same source.

Host profiles select available services. The `cli` profile supplies the
console service via `host::cli::io`. The freestanding `core` profile
disallows host calls. Selecting a Core Wasm file format does not remove
a CLI application's permissions. The [host comparison](embedded-hosts.md#host-boundary)
lists native and web providers. A grant applies only to a requested service.

### Aggregate application results

The [layout codec](../../crates/memobits-entry-abi/src/aggregate.rs) uses
the entry version followed by family 6 and a bounded JSON layout in
`memobits.entry`. It records byte widths, field offsets and tag sizes.
The runner validates the layout before calling the entry, checks each active
value against guest memory, then releases the store. Component results use
canonical lifting and post-return. Both runners apply the same
[result limits](../language/component-model-contract.md#application-result-limits).

### Isolated package transfers

The Core [transfer helper](../../crates/memobits-runtime/src/transfer.rs)
tracks temporary allocations within one call. Wasmi and Wasmtime keep the
store, allocator functions, memory access and native errors. The helper
asks an adapter to free either nested contents or a specific block. Before
entry the bridge owns pending inputs. After entry the callee owns transferred
payloads, including on a trap. A borrowed result keeps its input alive until
the adapter has tried to redirect the view into caller storage.

Both Core engines check the block and payload extent against post-reserve
memory before adding a block to cleanup. Owned data also requires sufficient
capacity. Copies enter the pending set before the caller releases its source.
The [preparation boundary](refactor/README.md#package-transfers) covers argument copies,
layout calculations, and result and view allocation.

Core outcome metadata and the Component error record adapter use
`outcome_enum` for nonempty enums with at most one common non-unit primitive
payload type. Record and array contexts still select additional encodings,
including supported borrowed options. See the [acceptance matrix and failure
order](refactor/README.md#package-transfers).

### Artifact output

The [artifact header](../language/artifact-header.md) encodes the selected
host and dependency identities with postcard. The JSON locator supplies
relative paths for external dependencies. Entry and package ABI metadata
remain separate. The CLI shares the [loader](../../crates/memobits-runner/src/lib.rs)
with `mb-runtime`, which can run prebuilt artifacts without the compiler.

A failed stage returns diagnostics without replacing an existing artifact.
Output is written to a temporary file in the destination directory and
renamed after a successful write; temporary files are removed after failures.
Relative explicit output paths are interpreted from the invoking directory.
Default paths stay inside the project's build output directory and never use
unchecked package metadata as path segments.

Application output exposes the selected package entry as `main`. Library
output uses the external aliases from the manifest export table, starts
resolution from those exports and never adds an application entry. Core Wasm
library outcome exports use a private `(ptr, size)` result wrapper and a
separate 16-byte-aligned return cell per export, which the next call of the
same export reuses: a host must copy or finish reading a result before calling
that export again. Package ABI metadata v12 describes the private aggregate and
borrowed-result forms; it is not a stable external ABI (see
[package dependencies](../language/package-dependencies.md)). Component output
and its limits, including the 16 flattened canonical parameters, are in the
[Component contract](../language/component-model-contract.md).

Verification inspects exported names and validates the generated bytes, not
only that a file exists. Failure tests seed a previous artifact and prove its
bytes stay unchanged after a failed build. Repeated builds of the same input
must produce identical bytes. No crash-durable or transactional installation
of several artifacts is promised.

### Borrow and share representation

A temporary `borrow` or `share` argument starts its loan when it is evaluated,
so later arguments cannot conflict with it before the call ends. A stored
handle keeps its loan alive through its last reachable use, across joins and
loops. Read-only loans can coexist; an exclusive `share` conflicts with any
other access to an overlapping place. A `share` must write back to the original
owner, so references are addresses of owner cells in reentrant frames, and
loads and stores use the declared source type with checked numeric semantics.
The backend follows the static access proof and never replaces it. Exports
with reference parameters stay unsupported until an ABI decision exists.

## Where to implement a feature

Start with the user-visible contract. Write down the accepted types, the
result and failure behavior, evaluation order, any ownership transfer, and
where the feature is visible. Change the stages that own those decisions.

| Change | Start here | Follow the change through |
| --- | --- | --- |
| New token, literal or grammar form | [memobits-syntax](../../crates/memobits-syntax/src/lib.rs) | Update resolver traversal for new names, semantic checking and lowering for new behavior, and formatter handling for source forms. Verify parse failures and source spans. |
| Imports, visibility, module activation | [memobits-resolve](../../crates/memobits-resolve/src/lib.rs) | Check symbols across modules, direct imports, ambiguity, privacy and how analysis receives the resolved identities. Manifest changes start in [memobits-project](../../crates/memobits-project/README.md). |
| Built-in method or operator | [Type checking](../../crates/memobits-analysis/src/types.rs) and [lowering](../../crates/memobits-analysis/src/lower.rs) | Decide receiver access, result type and evaluation order. Reuse existing IR if it expresses those semantics. Add backend emission and ownership effects where the operation actually differs. |
| New value representation or control-flow operation | [memobits-ir](../../crates/memobits-ir/src/lib.rs) | Update validation, lowering, ownership effects, Wasm layout or instructions, and cleanup on joins and exits. |
| Move, borrowing or aliasing rule | [memobits-ownership](../../crates/memobits-ownership/src/lib.rs) | Trace lowered places and read/consume effects first. Verify accepted and rejected programs across branches, loops, projections and live loans. Review backend cleanup if owner lifetime changes. |
| String calls and List storage | [String catalog](../../crates/memobits-core/src/string.rs), [shared descriptor](../../crates/memobits-core/src/descriptor.rs), [List helpers](../../crates/memobits-core/src/list_descriptor.rs) | Check UTF-8 byte lengths, element counts, ownership, capacity, cleanup and generated helper selection. |
| Integer method names, signatures, folding and inline emission | [Core registry](../../crates/memobits-core/src/registry.rs) | Follow the [Core contracts](../../crates/memobits-core/README.md). Test scalar widths, diagnostic codes and emitted Wasm. |
| Guest layout, backend-specific arithmetic or allocation | [memobits-wasm](../../crates/memobits-wasm/src/lib.rs) | Verify the Wasm representation, trap behavior, normal cleanup and repeated execution. Put allocator changes in the guest backend. |
| External entry or export ABI | [Backend](../../crates/memobits-wasm/src/lib.rs), [entry metadata](../../crates/memobits-entry-abi/src/lib.rs) or [Component encoder](../../crates/memobits-cli/src/component.rs) | Update the relevant runtime decoder or Component adapter. Verify existing artifacts where compatibility is required and rejected signatures at the boundary. |
| Host capability | [Host calls](#host-calls) and [native provider](../../crates/memobits-host/README.md) | Carry the exact signature through declaration, resolving and linking. Check missing authorization, mismatched imports and supported engines. Coordinate CLI edits where the affected paths meet. |
| Command behavior or diagnostics | [CLI](../../crates/memobits-cli/src/main.rs) or [memobits-diagnostics](../../crates/memobits-diagnostics/src/lib.rs) | Keep semantic checks in their owning stage. Verify diagnostic locations, output and exit behavior through the normal command. |

### Example of scoping text search and splitting

`text.find(needle) -> u32?` uses existing receiver-call grammar. Its contract
selects the first UTF-8 byte offset, returns `None` on a miss, and matches
an empty needle at offset zero. Lowering keeps the receiver loan live while
evaluating the needle and uses a read-only IR instruction for the search.
Wasm emission compares bytes and reuses the option layout for the result.
The search itself needs no guest heap allocation.

Splitting adds a separate choice. Returning offsets allows callers to decide
when to copy. Returning owned substrings introduces allocation and cleanup,
including on partial failure. Returning borrowed views requires a lifetime
and move contract. The CSV fixture can expose which design simplifies actual
callers. WIT and runtime changes become relevant when the feature crosses an
external interface or requests host services.

[Text operations](core.md#string-operations) ·
[UTF-8 examples](../../examples/guide/src/text.mb)

## Verification for a feature change

1. Exercise the failing or missing behavior through the normal entry point.
   Use the closest parser, analysis, ownership or backend test to isolate the
   stage when the failure is unclear.
2. Verify successful execution and the failure paths that the contract
   introduces. For ownership or allocation changes, include normal exit,
   early return, replacement and repeated use when applicable. For an
   external contract, include signature and metadata rejection.
3. Add or update the matching guide module under `examples/guide/src/` with
   a `test fn` and one `assert` per fact. Keep the guide entry returning
   `Ok(42)`. Update its documented test count from an actual run and verify
   the documented source and standalone Wasm commands. For multi-module or
   CLI setup, link to the existing runnable example and explain its limits.
4. Compare source and standalone Core Wasm execution where both apply.
   Exercise Wasmtime and the Component path when the change affects their
   supported artifact contracts. Check documented links and commands.
5. Run the relevant crate or integration tests, then use
   `cargo test --workspace` and `cargo clippy --workspace --all-targets`
   for workspace verification. Use the equivalence tool when comparing
   preserved behavior against a baseline.

[Repository guidance](../../AGENTS.md) ·
[Runnable guide and commands](../../examples/guide/README.md) ·
[Documented example tests](../../crates/memobits-cli/tests/examples_documented.rs) ·
[Equivalence tool](tools/README.md)
