# Memobits Architecture and Developer Guide

For the proposed incremental compiler refactoring program, see the
[modernization execution plan](architecture-modernization/README.md).
This guide describes the current implementation, not the target architecture.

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

That reservation is what **`alloc`** enables. Memobits puts the allocator
inside the Wasm module, so this program can allocate without asking the
outside environment for a function. If the program called the console
instead, the module would declare a **host import**, and the runner would
have to supply it. A **Component** can add a typed external interface, for
example by saying that callers receive an unsigned 32-bit result.

### Where a new feature starts

Consider how `text.find("mo")` gets the starting byte position. The parser
already understands `value.method(argument)`. Type checking recognizes the
string method and checks its argument and result. Lowering records a string
search in the IR, and the Wasm backend emits the byte comparison.

The walkthrough below reproduces the example and inspects its Wasm output.
Use [Where to implement a feature](#where-to-implement-a-feature) to look up
the affected source files. The [accepted decisions](../language/decisions.md)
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
    H --> J["Wasmtime via mb exec"]
    H --> K["Component encoding with typed interface"]
    K --> L["Wasmtime Component execution via mb exec"]
```

Source execution compiles to Wasm bytes in memory and passes those bytes to the
runtime. Standalone execution reads the bytes from a file. Application,
library, and test targets select different roots and exports. The library's
exports come from `[export]`, the application's entry from `[package]`, and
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
"$mb" build --project "$scratch/project.toml" --output "$scratch/text.wasm"
"$mb" run --project "$scratch/project.toml"
"$mb" run "$scratch/text.wasm"
"$mb" exec "$scratch/text.wasm"
```

The last three commands print `Result: u32(5)`, `Result: i32(5)` and
`Result: i32(5)`, respectively. Wasm uses an `i32` carrier for this return
value. Source execution can display its signedness from the Memobits function
signature. For a standalone scalar export the display uses the Wasm type.
Option and outcome entries use a separate adapter and metadata contract
described below.

### Project loading, syntax, and resolution

1. `memobits-project` reads the manifest and discovers source modules. The
   default source root is `src`, so the file `src/main.mb` supplies module
   `main`. The configured `main::main` selects the function in that module.
2. `memobits-syntax` parses tokens into a source-spanned AST. The example has
   a local declaration initialized by a call whose callee is a field-shaped
   expression. The second call is the block's tail expression. This structure
   is available through the parser API. The `mb syntax` command reports parse
   success or diagnostics.
3. `memobits-resolve` builds the selected module graph and resolves names,
   imports and visibility. It supplies compiler-defined modules such as
   `core::ops` and, when enabled, `alloc`. Method selection also depends on
   type information, so inspecting resolution alone will only establish part
   of a method call's meaning.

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
[Ownership validation](ownership-validation.md) ·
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

[Wasm backend](wasm-backend.md) ·
[Guest heap](owned-heap-foundation.md) ·
[Artifact output and ABI](artifact-output.md) ·
[Backend entry points](../../crates/memobits-wasm/src/lib.rs)

### Runtime engines and entry adapters

The core runtime loads the module, validates supported imports, supplies
authorized host functions, instantiates the module and invokes the selected
export. It uses fuel and trap information to report execution failures.
`mb run` and `mb test` use Wasmi. `mb exec` uses Wasmtime when that CLI
feature is enabled. Each source-level test runs in a fresh instance. The CLI
formats runtime values and diagnostics.

A supported option or outcome application entry needs more than a scalar
carrier. The Wasm backend emits an entry adapter with the expected
representation, and `memobits-entry-abi` defines the private metadata used
by the runtime decoder. An entry representation change belongs in the
producer, metadata contract and consumers together. Verify successful and
failing variants as well as malformed metadata.

[Runtime](../../crates/memobits-runtime/README.md) ·
[CLI](../../crates/memobits-cli/README.md) ·
[Outcome entry adapter](features/outcome-implementation.md#application-entry-adapter)

## Guest memory, host capabilities, and Components

The [host profile manifest design](../ideas/host-profiles.md) is a historical
proposal for a future schema. The commands below use the implemented manifest,
documented in the [project reference](../../crates/memobits-project/README.md).

These boundaries apply independently. A Core Wasm module can contain an
allocator, require a host import, or do both. A Component adds a typed external
interface around its embedded modules.

| Case | What changes | Where to investigate |
| --- | --- | --- |
| Core-only project with `[build] alloc = false` | Literal strings and byte reads remain available. Concatenation remains gated. The example uses 17 fixed pages. List programs can reserve additional fixed pages at build time. | Project options, analysis allocation gates, backend memory settings. |
| Core Wasm with guest allocation | The walkthrough embeds the allocator and uses guest linear memory. It needs zero host function imports. | Backend heap, string descriptors and cleanup. |
| Declared host capability | Console imports support integer output and Unicode scalar input/output. Standalone execution uses the manifest to authorize and link each capability. | Manifest validation, extern resolution, emitted import, runtime linker. |
| WebAssembly Component | The embedded module is adapted to Component types. The walkthrough exposes a scalar `u32` result while its internal string remains guest state. | CLI Component encoder, Component contract, Wasmtime Component runtime. |

```sh
"$mb" build --project examples/topics/core-only/project.toml --output "$scratch/core.wasm"
"$mb" run "$scratch/core.wasm"
"$mb" build --project examples/topics/host-capability/project.toml --output "$scratch/host.wasm"
"$mb" run "$scratch/host.wasm" --project examples/topics/host-capability/project.toml
"$mb" build --component --project "$scratch/project.toml" --output "$scratch/text-component.wasm"
"$mb" exec "$scratch/text-component.wasm"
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
| Host capability | [Host profile and manifest](../../crates/memobits-project/README.md) and [runtime](../../crates/memobits-runtime/src/lib.rs) | Carry the exact signature through declaration, resolving and linking. Check missing authorization, mismatched imports and supported engines. Coordinate CLI edits where the affected paths meet. |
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

[Current text priorities](../roadmap.md) ·
[UTF-8 text design](features/utf8-text-slice.md)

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
