# Memobits Developer Masterclass

> **Agent learning resource.** Start here for worked examples and development workflows. The [language rules](../language/rules.md) define accepted behavior. Check the [runnable guide](../../examples/guide/README.md) for tested examples and the [validation ledger](#validation-ledger-and-known-gaps) for the scope of past checks.

## Metadata and scope

| Field | Value |
|---|---|
| Repository | `https://github.com/mhmtsnmzkanly/memobits` |
| Branch inspected | `main` |
| Review baseline | `d1faeba3dacf26debfbbee0924ed5faa19723984` plus the working tree changes to named argument evaluation |
| Memobits language version | No independent language version is declared in the inspected source. |
| CLI crate version | `0.1.0` (`crates/memobits-cli/Cargo.toml`); the CLI has no `--version` command. |
| Last targeted review | 2026-12-15, `feat/worklist-language` at `3aa81a7` plus B13 steps 8–9 |
| Scope | Current source language, compiler pipeline, CLI, Core operations, embedded collection source, project manifests, Wasm/Component execution and bounded CLI host. |
| Known unverified areas | No non-CLI host profile, general-purpose filesystem/network APIs, stable cross-language package ABI, or complete set of possible type/ownership/backend combinations. Component and package boundaries are explicitly bounded. Exact examples below are identified as executed or unverified in the validation ledger at the end. |

## Contents

Part I — Building Applications with Memobits

- [How to use this class](#how-to-use-this-class)
- [Maturity and evidence](#maturity-and-evidence)
- [Memobits mental model](#memobits-mental-model)
- [Project and command-line workflow](#project-and-command-line-workflow)
- [Language fundamentals](#language-fundamentals)
- [Types, functions, and abstraction](#types-functions-and-abstraction)
- [Ownership, borrowing, and memory](#ownership-borrowing-and-memory)
- [Errors and outcomes](#errors-and-outcomes)
- [Core and standard library reference](#core-and-standard-library-reference)
- [Modules, packages, and host capabilities](#modules-packages-and-host-capabilities)
- [Diagnostics, limits, and debugging](#diagnostics-limits-and-debugging)
- [Small working patterns](#small-working-patterns)
- [Complete application: terminal task list](#complete-application-terminal-task-list)
- [How an AI Agent Should Develop Applications in Memobits](#how-an-ai-agent-should-develop-applications-in-memobits)
- [Validation ledger and known gaps](#validation-ledger-and-known-gaps)

Part II — Developing Memobits Itself

- [Contributor onboarding](#contributor-onboarding)
- [Maintenance and source map](#maintenance-and-source-map)

## Part I — Building Applications with Memobits

## How to use this class

Read the maturity labels first, then the mental model and workflow before writing code. Use the API tables as a capability check before adding a helper, collection, memory abstraction, string routine, or host bridge. The compiler is the final authority for a particular program: a feature can be implemented yet constrained by its use site, target, host, allocation mode, or Wasm boundary.

Code blocks marked **Runnable pattern** use current Memobits syntax and are based on repository guide or example tests. A **Project example** includes the file path, manifest, and cross-file setup. A snippet marked **Illustrative** explains a boundary but is not claimed to compile independently. The validation ledger records what was actually run while preparing this document; repository examples that informed a passage are not thereby claimed to have been re-run.

## Maturity and evidence

Use these labels consistently:

| Label | Meaning here |
|---|---|
| `Stable` | Implemented, exercised by maintained tests/examples, and appropriate for ordinary application code within the described scope. This is a repository maturity judgment, not an external ABI guarantee. |
| `Experimental` | Works in a bounded implementation slice, but has important compatibility or boundary restrictions. |
| `Partial` | Only described shapes/use cases are available. |
| `Deprecated` | Kept for compatibility, but new code should use the stated replacement. |
| `Unsupported` | The compiler/runner does not provide this for normal use. |
| `Unverified` | The inspected evidence cannot establish behavior. |

Do not collapse four separate questions: does the parser/type checker accept it; does ownership/lowering/backend support this exact shape; does the runtime execute it; does the selected host supply its imports? A successful `check` addresses compiler stages but does not run guest behavior. A Wasm artifact may compile and still need an import that only the matching project host supplies.

At this revision, ordinary functions, modules, records, enums, arrays, outcomes, Core collections, lexical references, generics and function values are `Stable` for their documented language-level use. Owned closures, recursive `Box` structures, fixed-memory allocation, source dependencies, binary packages, host imports and Component exports are `Partial` or `Experimental` at their respective boundaries. Do not treat a successful example in one supported shape as proof of unrestricted support.

| Area | Maturity | Boundary |
|---|---|---|
| Core syntax, functions, modules, records, enums, arrays, patterns, numeric operators, outcomes | `Stable` | The language feature is tested; specific expressions still pass type, ownership and backend gates. |
| Core `List<T>`, `Box<T>`, String/UTF-8 operations, ownership/borrowing | `Stable` | Implemented in Core and available with alloc enabled or fixed pool; bounded views/temporary projections have restrictions. |
| Generics, const parameters, interfaces, function values | `Stable` | Supported through compiler specialization/evidence limits; generic polymorphism is not an external ABI. |
| Capturing closures | `Partial` | Both short-lived borrowed and owned forms exist, with distinct escape/capture rules; fixed-memory environments consume pool space. |
| Fixed-memory profile | `Partial` | Growth is disabled and pool reuse is implemented, but estimates do not guarantee dynamic allocation fits. |
| CLI host profile / console | `Partial` | Only the typed `memobits:console` operations listed below are end-to-end supported; Component parity is narrower. |
| LSP | `Partial` | Diagnostics/navigation/completion are bounded; rename, formatting, semantic tokens and full workspace resolution are not provided. |
| Source dependency graph | `Stable` for local source use | Local source dependencies have a constrained manifest and package identity model. |
| Embedded Core collections and `libraries/collections` | `Stable` for documented local use | Core `Queue`, `IntSet`, `IntMap`, `Map`, and `Set` are compiler-provided; `KeyIdentity`, `KeySet`, and `KeyMap` are explicit source-package imports. Similar API purpose does not make their type identities interchangeable. |
| Binary package ABI and Component Model exports | `Experimental` | Private/versioned adapters cover explicitly listed shapes; not a stable general external ABI. |
| Web/browser, filesystem, network, arbitrary WASI, native execution | `Unsupported` | No end-to-end host/runtime integration is shipped in the inspected repository. |
| `use alloc::List` / `use alloc::Box` spellings | `Deprecated` compatibility | List and Box are Core; prefer direct unqualified Core types. |
| ABI behavior beyond documented supported shapes | `Unverified` | Do not infer support from public visibility, successful type checking, or Wasm output alone. |

## Memobits mental model

Memobits is a statically checked language that compiles project source to WebAssembly. The CLI's source runner compiles then runs Wasm; it is not an interpreter over source syntax. The pipeline loads a manifest and modules, parses, resolves names and imports, checks types and flow, lowers to typed IR, validates IR and ownership, lays out memory and emits validated Wasm. Components add a typed boundary adapter around supported Wasm shapes.

Several familiar-language assumptions are unsafe:

* **Bindings use `let` and `var`.** `let` is immutable; `var` allows assignment. `:=` infers a binding's type, while `: T =` states it. There is no implicit reassignment of a `let`.
* **Aggregates have one owner.** Passing an owned string, List, Box, or owning record transfers it. Primitive scalars copy. To retain access at the caller, pass an explicit `borrow` or `share` view.
* **`borrow` is read-only; `share` is exclusive mutable access.** `share` is not a thread-safe shared pointer. Conflicting live loans are rejected. Loans normally end after their last use.
* **Strings are owned UTF-8 bytes.** `string.len()` counts bytes; scalar operations use byte offsets and return decoded Unicode scalar values. `String`, `Char`, `Option<T>`, `Result<T,E>`, and `Array<T,N>` are not current spellings.
* **`List<T>` is a Core collection.** It is not an alloc-only type, though storage can exhaust the configured guest heap. Array is `array<T, N>` and has fixed length encoded in its type.
* **Calls and method resolution are type-directed.** Extensions are in scope through a direct module import. Selective import of a type or function alone does not activate that module's extension methods.
* **Errors are values or traps.** `Err(e)` and `None` are ordinary control values. A checked arithmetic failure, assertion, bounds error, invalid host input, or exhausted allocation can trap; `try` does not catch traps.
* **The host is explicit.** Wasm support does not imply browser DOM, WASI, filesystem, sockets, or arbitrary process access. The shipped host slice is the declared CLI console capability set.

### Minimal program

```memobits
fn main() -> i32 ! Error {
    Ok(42)
}
```

With `[package] name = "hello"` and `entry = "main::main"`, this is a source application. The runner renders the value as `Result: Ok(i32(42))`; it does not use the result as the process exit code.

## Project and command-line workflow

### Build the CLI and discover commands

From the repository checkout:

```sh
cargo build -p memobits-cli --bin mb
target/debug/mb --help
```

The binary is named `mb`. The Cargo package is version `0.1.0`; do not assume `mb --version` exists. The CLI is available by adding `target/debug` to `PATH` or by using its full path. A normal build enables the Wasmtime feature; a build with `--no-default-features` omits `mb exec`.

Create a project by making a directory with `project.toml` and a `src/` directory. The repository does not currently have a `new` or `init` command. Minimal manifest:

```toml
[package]
name = "hello"
entry = "main::main"
```

```text
hello/
├── project.toml
└── src/
    └── main.mb
```

`src` defaults to `./src`; `main.mb` provides module `main`. The entry is `module::function`. Applications need an entry; a library instead declares `[export]` aliases. `version` is optional metadata, not a compiler/language version. Unknown or missing manifest fields are errors.

### Manifest build and host settings

```toml
[package]
name = "example"
version = "0.1.0"
entry = "main::main"
src = "src"

[build]
alloc = true
stack_size = 1048576

[host]
profile = "cli"

[[host.imports]]
module = "memobits:console"
name = "write_str"
params = ["string"]
result = "unit"
```

`stack_size` defaults to 1 MiB, must be 4 KiB through 256 MiB and a multiple of 16 (`PE007`). `alloc = true` is the default and allows Wasm memory growth. With `alloc = false`, memory is fixed and generated code has no `memory.grow`; owned strings, lists, boxes, and closure environments can use a reusable pool. `fixed_heap_pages` optionally limits that pool (1–65,534 pages; each page 64 KiB, with total memory no more than 65,535 pages including stack/static data). An omitted fixed pool is estimated from known reachable allocations, but dynamic growth may still run out. Source dependencies inherit the root memory policy; incompatible settings and growable binary dependencies in a fixed build are rejected.

### Exact CLI command purposes

| Command | Input and effect | Use it for |
|---|---|---|
| `mb project [--project PATH]` | Reads manifest and prints metadata/module inventory; no parse or compile. | Confirm manifest discovery. |
| `mb syntax FILE` | Parses one file only. | Isolate grammar errors. |
| `mb resolve [--project PATH] [--lib]` | Parses reachable module graph and checks names, imports and visibility; no types/ownership. | Diagnose module graph/name errors. |
| `mb analyze FILE` | Standalone type and loop-control subset; imports need project resolution. | Inspect local type issues. |
| `mb analyze-project [--project PATH] [--lib]` | Type checks reachable modules; no ownership proof. | Isolate type checker. |
| `mb ownership FILE` / `mb ownership-project ...` | Checks supported typed IR moves and loans. | Focus ownership diagnostics after type analysis. Success only covers its implemented subset. |
| `mb check [--project PATH] [--lib] [--locked]` | Runs build stages, writes no artifact; checks all project modules and tests, including unreachable modules. | Validate the full project without artifact output. |
| `mb build [--project PATH] [--lib] [--component] [--strip] [--locked] [--output PATH]` | Compiles the selected app/library to Wasm. Defaults beside manifest to `target/memobits/app.wasm` or `library.wasm`. `--strip` removes trap-location metadata. | Produce an executable artifact. |
| `mb build --tests ...` | Builds a test artifact, default `target/memobits/tests.wasm`. Cannot combine with `--lib` or `--component`. | Inspect/package test functions. |
| `mb run [--project PATH] [--locked] [fuel options]` | Compiles source entry then runs through Wasmi. | Fast source workflow and host-compatible source run. |
| `mb run FILE.wasm [--entry NAME] [--project PATH] [fuel options]` | Runs core Wasm through Wasmi. | Run generated or supplied core Wasm. |
| `mb exec FILE.wasm ...` | Runs core Wasm or supported Component through Wasmtime. | Compare with a second engine; execute components. Requires Wasmtime-enabled CLI. |
| `mb test [--project PATH] [fuel options] [FILTER]` | Compiles all tests and runs each in a fresh Wasmi instance. Filter matches qualified `module::test` name substring. | Execute project tests. |
| `mb test FILE.wasm ...` | Runs a test artifact. | Execute prebuilt tests. |
| `mb fmt [--check] [--project PATH \| FILE...]` | Formats project sources or explicit files; `--check` lists changes and exits nonzero without writing. | Normalize formatting / verify clean format. |
| `mb lock [--check] [--project PATH]` | Writes or checks `memobits.lock`. | Pin source/binary dependency graph. |
| `mb lsp` | Starts LSP over stdio. | Editor diagnostics/navigation/completion. |

The commands are not interchangeable. In particular, `check` writes no module and checks more source files than ordinary app `build`/`run`; `build` does not execute; `run` compiles source then uses Wasmi; `exec` takes an artifact and uses Wasmtime; `test` compiles tests and executes them in isolated instances. Normal `build`/`run` exclude tests. `check --tests` checks tests; `build --tests` emits them.

Run with a positive fuel limit (default 10,000,000,000) using `--fuel N`, or explicitly remove it with `--no-fuel-limit`; they cannot be combined. The runner returns exit 1 on compilation/runtime/test failure; successful program result values are printed, not converted to process status. For host-imported artifacts pass `--project project.toml` so the runner uses the manifest's declarations/capabilities. Do not run an imported artifact without the matching host contract and expect imports to be guessed.

### A disciplined first project check

```sh
mb project
mb resolve
mb check
mb fmt
mb fmt --check
mb test
mb run
mb build --output app.wasm
mb run app.wasm
mb exec app.wasm
```

Typical successful simple scalar result is `Result: i32(5)` for core Wasm; source results preserve source signedness where available. Output can differ at the rendering boundary (for example source `u32(5)` versus Wasm carrier `i32(5)`). Use exact outputs only for the matching source signature and command.

### Compiler stages and architecture

The normal pipeline is project loading/module discovery → lexing/parsing → module/name resolution → type and control-flow analysis → typed intermediate representation → IR validation and ownership checks → Wasm layout/backend validation → core Wasm emission. The compiler checks types, moves and loans before output. Source execution compiles to Wasm in memory and passes it to Wasmi; it is not a different source interpreter. The backend/runtime currently target WebAssembly. `mb exec` uses Wasmtime and can run supported Components; `mb run` and `mb test` use Wasmi. Compiler IR is internal and not a stable extension API. Incremental compilation/cache and optimizing code generation are not currently promised.

## Language fundamentals

### Bindings, assignment, and expressions

**Concept/purpose.** Bindings name local values; immutable-by-default helps the checker reason about writes and ownership. A block's last expression is its result unless it ends in a statement/semicolon or control exit.

**Syntax and runnable pattern:**

```memobits
fn total() -> i32 {
    let base := 40;
    var answer: i32 = base;
    answer += 2;
    answer
}
```

Use `let x := expr;` for inference, `let x: T = expr;` for an explicit immutable type, and `var` for assignment. A semicolon turns an expression into a statement; `return expr;`, `break;`, and `continue;` are explicit exits. A valueless `return;` is supported for Unit functions and for functions declaring `defaults expr`; the latter evaluates its default on valueless return. Avoid C-style assumptions: assignment is not a value expression and type annotations use `:`.

**Mistakes and diagnostics.** Assigning a `let` is `TE004`. `let x: T := ...` is invalid; use either inference `:=` or explicit `=`, not both. An incompatible initializer/branch is `TE002`. Make a minimal one-function file and run `mb syntax FILE` then `mb analyze FILE` to separate syntax from type issues.

### Functions, parameters, and control flow

Declare a function with `fn name(arg: T, other: borrow U) -> R { ... }`. Omit `-> R` for Unit. An owned parameter takes an aggregate, `borrow T` reads through a loan, and `share T` mutates through an exclusive loan. Internal named functions and methods can use tail results.

[Direct function calls](../language/rules.md#8-functions-and-closures) accept positional arguments followed by named arguments. Supply each parameter once or omit it if it has a default such as `c: i32 = 3`. In the [guide's ordered pair test](../../examples/guide/src/functions.mb), `ordered_pair(b: first, a: second)` evaluates the expression for `b` before the one for `a` and uses the default for `c`. Use positional arguments for methods and function values. A function's `defaults` expression supplies a missing return value.

`if condition { value } else { other }` is an expression when both branches yield compatible values. `loop { ... }`, `loop if condition { ... }`, `loop i in start..end { ... }` (half-open), and `..=` (inclusive) are available. Range bounds and the optional positive step share an integer type and are evaluated once, left to right, before iteration. `loop i in 1..9 step 3 reversed { ... }` visits 7, 4, 1. Either modifier may appear alone. `let r: Range<i32> = 1..6;` stores a half-open range. Use `RangeInclusive<u8>` for `254..=255`. Iteration snapshots the `start` and `end` fields and leaves the range available. See [stepped_ranges](../../examples/guide/src/numbers.mb) and [the CLI regression tests](../../crates/memobits-cli/tests/g3_ranges.rs). `break` outside a loop reports `TE020` and `continue` reports `TE021`.

`match value { Pattern => expr, ... }` handles enums, outcomes, structs and supported primitive literals. Use a wildcard/binding when needed. Boolean matches must cover both values; other infinite literal domains need `_` or a binding. Guards (`pattern if condition => ...`) are checked but guarded arms do not establish exhaustiveness. Assignment inside a match arm needs a block. Pattern match is not an unrestricted destructuring/move facility: respect the ownership rules below.

**Guidance.** Prefer exhaustive enum matching for state and outcome logic; use `if` for a simple predicate. Avoid encoding failure as sentinel integers when `T?` or `T ! E` communicates it. Run `mb check` after each change because a parser-accepted expression can fail later type, ownership, or Wasm gates.

### Constants, literals, and patterns

Module constants use an explicit type: `const MAX: u32 = 8;` or `pub const MAX: u32 = 8;`. Supported compile-time values are integer/floating primitives, bool, char and string, from literals/constants and admitted operators; calls, blocks, arrays other than supported const arrays, `if`, `match`, and interpolation of runtime values are not general constant expressions. `u32` constants may size arrays and generic const parameters. Cycles are `LE004`; unsupported constant expressions `LE005`; static overflow/division/shift failures use `LE001`–`LE003`. Constants are in the value namespace and imported/qualified like other public names.

Integer literals default to `i32` when unconstrained (untyped bitwise expressions default `u32`); float literals default to `f64`. Decimal, `0x`, `0b`, `0o`, and underscores are supported. Numeric suffixes such as `42u32`, `0xFF_u8` and `1.5f32` (also `1.5f`) select a type. A literal with an impossible contextual range is rejected.

Primitive match patterns support integer, bool, char, string, constants, alternatives `p | q`, and guards. Floats can be matched only by wildcard/binding, not a float literal; float constants are not patterns. Enum variants take precedence over a same-named constant. Alternative patterns must bind the same names/types.

## Types, functions, and abstraction

### Built-in and user-defined types

`i8/i16/i32/i64`, `u8/u16/u32/u64`, `f32/f64`, `bool`, `char`, `Unit`, lowercase `string`, tuples `(A, B)`, fixed arrays `array<T, N>`, Lists `List<T>`, records, enums, optional/result forms, Box and function types are supported in described contexts. `char` is one Unicode scalar and distinct from `u32`; `char as u32` extracts a code point and `char::from_u32(n) -> char?` validates a code point.

A [contextual record](../../crates/memobits-cli/tests/contextual_records.rs) such as `let p: Point = { x: 4, y: 2 };` uses its expected struct type. Omitting the annotation in `let p := { x: 4, y: 2 };` creates an anonymous record. Empty braces form a block.

Struct syntax: `type Point { x: i32, y: i32 }`; construction initializes every field: `Point { x: 4, y: 2 }`. A field such as `y: i32 = 2` may be omitted. Explicit fields run first in written order, then omitted defaults run in declaration order in the declaring module. Each instance owns its own results. See [field_defaults](../../examples/guide/src/aggregates.mb) and [order tests](../../crates/memobits-cli/tests/field_defaults.rs). Fields and declarations are private by default; write `pub` for cross-module access. Type aliases use `type Row = array<i32, 3>;`. Empty records are constructible. Anonymous records/enums are supported in bounded type contexts; use named nominal types for public APIs and application data models. Reordered fields retain shape; nominal types retain identity.

A bodyless declaration such as `type Token;` creates a distinct nominal type. Construct its single value with `Token()`, then move or borrow it like a struct. Empty structs use braces. See [bodyless_values](../../examples/guide/src/aggregates.mb) and [constructor tests](../../crates/memobits-cli/tests/bodyless_values.rs).

Enum syntax: `type Status [Ready, Running(i32), Failed(string)]` (no trailing declaration semicolon). Select with `Status::Ready`, construct payload with `Status::Running(3)`, destructure with `match`. An expected enum permits a bare unit name such as `let s: Status = Ready;`. Use the qualified name without context or when a local shadows it. See [unit variant tests](../../crates/memobits-cli/tests/contextual_units.rs). Payload-free enums are automatically `Copy` and `PartialEq`. Payload enums move by value; equality requires a suitable visible `PartialEq` implementation. Enum payload ownership follows normal aggregate rules.

### Generics, const generics, interfaces and extensions

Generic functions and nominal types support type parameters, `const N: u32`, and bounds:

```memobits
fn first_or<T>(values: array<T, 2>, fallback: T) -> T where T: CopyLike {
    values[0]
}
```

This is an **Illustrative** shape only: there is no built-in `CopyLike` interface; define and implement the bound before using such code. A verified guide pattern uses `fn identity<T>(value: T) -> T { value }`; const generic arrays such as `array<T, N>` and `[value; N]` are supported for copyable `value`. Generic specializations are resolved at use sites and capped at 256; unresolved inference, missing/ambiguous bound evidence, and the cap produce `TE002`/`TE007`. Explicit arguments use Memobits syntax `f<T, 4>(...)`, without Rust-style `::<`. The argument list supplies type and const arguments in declaration order. Bounds on a generic type are declared on that type; associated type projections `T::Name` and nested projections are supported within bounded generic uses.

Interfaces declare method requirements and associated types; `extend Type of Interface { ... }` supplies evidence. Inherent methods use `extend Type { ... }`; `Self` means the extended instantiated type inside an extension. `fn new(...) -> Self` without a receiver is an associated function, called `Type::new(...)`; it is not a method. An interface method requires a receiver. The built-in `core::ops` interfaces support operator overloads on nominal user types (table below). Primitive operators keep built-in behavior; `&&`, `||`, assignment `=`, and complement `~` are not overloadable. Methods and interface implementations are visibility/scope sensitive. Directly import the module that defines a public extension to activate it; a selective symbol import does not do so.

Use interfaces when generic code must operate on different user-defined types through one required contract. For a single data type with helper behavior, use inherent methods. Use const parameters for shape/size known in the type (`array<T, N>`), not runtime-sized storage.

### Functions as values and closures

Function types use `fn(T) -> R`, with parameter modes included (for example `fn(borrow T) -> i32`); omitted result means Unit. Function names are values when context fixes their type. Anonymous syntax includes `fn(x: i32) -> i32 => x + 1`, block bodies, and inferred `fn(x) => ...` in an expected function type. Function values are move-only, have no equality, and cannot be exported or returned as the application entry result (`LE900`).

Capturing anonymous functions can be second-class: read captures borrow; mutation needs an exclusive share capture of a `var` or share parameter. Such closures are limited to direct `borrow fn`/`share fn` call arguments or an immutable local that is only called/passed onward. They cannot be freely returned, stored, or moved into an owned function position. Owned closures are supported in owned `fn(...)` positions such as annotated bindings, fields, results, and collection elements; captured aggregates move into the environment. A mutating owned closure has type `var fn(...)` and can only be called through a mutable place. With fixed memory the environment uses the fixed pool. A closure cannot capture a `borrow`/`share` parameter. Use a named function when captures are unnecessary; use a short-lived borrowed closure for an immediate algorithm callback; use owned closure storage only when lifetime and allocation behavior are intended.

**Common errors.** `TE017` marks unsupported closure escape/capture/type contexts; `TE004` means calling a mutating closure through an immutable binding; `BE001` means a captured owned value moved. Simplify the callback to a named function or keep a capturing closure local to its call site.

### Numeric operations and casts

Integer `+ - * / %`, unary minus, and compound assignments are checked: static invalid operations use `LE001`/`LE002`, dynamic overflow/division by zero traps (`RE007`). `MIN % -1` returns zero. Floater arithmetic follows IEEE-754. Bit operations `& | ^ << >>` and compound forms work across integer widths; shift count is `u32`, and out-of-width shifts are `LE003` statically or trap at runtime. `~x` is integer complement. Signed `>>` sign-extends.

`as` explicitly casts any numeric pair among integer widths and `f32/f64`; narrowing integer casts keep low bits, float-to-integer truncates toward zero and saturates (NaN to zero), and float conversions round. Only `char as u32` is a supported char cast. Never cast a byte buffer to text without UTF-8 validation.

Integer methods (receiver consumed by value) include `bit_and`, `bit_or`, `bit_xor`; `wrapping_add/sub/mul/neg/shl/shr`; `saturating_add/sub/mul`; `checked_add/sub/mul/div/rem/neg/shl/shr` (return `T?`); `overflowing_add/sub/mul/neg` (return `(T, bool)`); `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros`, `leading_ones`, `trailing_ones`, `rotate_left/right`, `pow(u32)`, and signed-only `abs`. Checked arithmetic is useful for untrusted sizes and counters; wrapping arithmetic is appropriate only where modular behavior is intended.

### Operator interfaces

Import `core::ops` and implement with `extend MyType of Interface`. Arithmetic/bitwise operator interfaces use associated `Rhs` and `Output`, e.g. `Add::add(self, rhs: Rhs) -> Output`; comparisons use `PartialEq::eq(borrow self, rhs: Rhs) -> bool`, `PartialOrd` has `lt/le/gt/ge`; compound assignments use `share self` and Unit result (`AddAssign`, `SubAssign`, `MulAssign`, `DivAssign`, `RemAssign`, bitwise/shift assignment variants). Interfaces listed by the implementation: `Add`, `Sub`, `Mul`, `Div`, `Rem`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Shr`, `Neg`, `PartialEq`, `PartialOrd`, and the matching assignment interfaces. See the API contract in this document's maintenance map if exact required method names are needed; do not invent a `Not` interface for `~`.

## Ownership, borrowing, and memory

### The model in practice

Every heap-owning aggregate has one active owner. Moving an owner transfers responsibility; it does not deep-copy the allocation. Primitive values (`i*`, `u*`, float, bool, char and payload-free enums) copy. Strings, Lists, Boxes, owning records/tuples/arrays/enums, and function values move by default. Scope exit, reassignment, `drop`, container removal/clear, and early returns release the owned contents exactly once.

```memobits
type Note { text: string }

fn length(note: borrow Note) -> u32 { note.text.len() }
fn rename(note: share Note) { note.text = "updated"; }

fn example() -> u32 {
    var note := Note { text: "draft" };
    let before := length(note.borrow());
    rename(note.share());
    before + note.text.len()
}
```

This pattern is valid: `borrow` is read-only while the call runs; `share` is exclusive mutable access; the caller keeps the owner and sees field replacement. The sample relies on replacing an owned String field, which releases the prior field content. A loan cannot overlap an owner move or conflicting mutation.

Owned function parameters consume aggregates. If the caller needs to keep one, use `borrow` for read access or `share` for mutation. Read parameter syntax is `value: borrow T`; receiver syntax is `fn inspect(borrow self)`. Make a `var` binding before `.share()`. `.borrow()` / `.share()` are explicit ownership conversions, not arbitrary pointer constructors. `copy()` is only for copyable primitives; aggregate `.copy()` fails `TE017`.

Borrowing extends the lifetime of the owner; it does not own data. Shared read loans may coexist. A `share` loan excludes other reads/writes/moves for its live period. The analyzer uses last use where it can; structure code to keep loans short and avoid storing a reference longer than needed. References cannot freely escape: for returned borrowed string views, a function must specify `from` a supported string parameter. The byte-buffer `view_str` result cannot currently be returned through a function. No general lifetime parameters exist.

### Moves, projections, and collections

Do not read an owned field or non-copyable element as if it copied out. Field/index projections can be used in place for reads, borrows, methods, and matches, but moving an owner from a live parent is generally rejected (`TE022`). To take or replace an element explicitly, use `List.pop`, `List.remove`, `replace(place, value)`, or swap; `replace` returns the old owner. A List's indexing is bounds checked. Loop iteration copies primitive elements but lends non-copyable elements read-only, so mutating/moving the List while that loan is live fails.

Nested lists are supported and recursively release contents. `outer.push(inner)` transfers the inner list; `outer.pop()` returns its owner. The Core `List<T>` and `Box<T>` operate under either growable or fixed memory. Fixed memory makes allocation failure a runtime pool limit: reserve early, inspect capacity, use `try_reserve`/`try_push` where graceful refusal matters, and keep an error path. `Box` stores one owner in a heap block and enables recursive types; its destruction is iterative (the recursive user's construction itself still consumes stack).

### Loan and move errors, and repairs

* **Moved owner (`BE001`) or projection move (`TE022`).** After `let b := a;`, `a` is no longer usable if it was an owner. Pass `a.borrow()`/`a.share()` instead when ownership should stay. To take an element use `pop`/`remove` or `replace`.
* **`BE005` overlapping loan:** end the earlier loan's last use before mutating/moving the owner. Do not keep a read view live across a `share` call. For dynamic same-List/array indices, prefer `swap(a[i], a[j])`, which has a special checked implementation; equal runtime indices are a no-op. It does not make arbitrary overlapping loans valid.
* **`TE017` on call argument/receiver (`SE002` in invalid declaration grammar):** put the mode after the colon (`item: borrow T`, `item: share T`) and convert at call site. Use a named binding where an unsupported temporary-borrow shape is involved. Direct internal borrows of supported aggregate call results exist, but do not assume every temporary or nested projection can escape.
* **`BE005` after iteration:** a loop over non-copyable elements holds read-only element loans; collect indices first or use a while/range loop with mutation after each read's final use.
* **`TE026` recursive type:** direct recursion has infinite inline size. Add `Box<Self>` (or a supported optional/List indirection) where the recursive edge is intentional.

Minimal reproduction strategy: reduce to one owner, one conflicting operation, and one function; keep the exact manifest, compiler commit, command, complete diagnostic, and expected behavior. First establish syntax with `mb syntax`, then project resolution/type checking, and inspect ownership only after type errors are gone.

## Errors and outcomes

`T?` means `Some(T)` or `None`; `T ! E` means `Ok(T)` or `Err(E)`; `T ?! E` is optional success inside a result (`Result<Option<T>, E>` shape), so `Ok(None)` differs from `Err(e)`. Constructors are `Some(v)`, `None`, `Ok(v)`, `Err(e)`. `Option<T>`, `Result<T,E>`, `Attempt<T,E>` are removed legacy spellings and produce `TE001` with replacement guidance.

[Optional chaining](../language/rules.md#5-evaluation-order-and-expressions) requires an optional receiver. In the [guide](../../examples/guide/src/enums_outcomes.mb), `empty?.leaf?.add(bump(9))` skips `bump` and yields `None` if either receiver is absent. Each access evaluates its receiver once. A successful access wraps a plain result in `Some` and passes an optional result through unchanged.

Use `a ?? b ?? fallback()` for the first present payload. The [coalescing tests](../../crates/memobits-cli/tests/coalescing.rs) cover evaluation order and propagation. Write `n ?? -1` with spaces to select a negative fallback. An attached `n?? + 1` propagates twice before adding.

The built-in `Error` has a public `code: u32` field. A derived error such as `type ParseError: Error { pub line: u32 }` inherits it. Initialize both fields with `ParseError { code: 1, line: 7 }`. An ordinary enum cannot serve as `E`. `Utf8Error` is compiler-provided with `code` and optional `offset`.

Outcome predicates `is_some`, `is_none`, `is_ok`, `is_err` borrow and do not move. `match` reads or consumes according to the matched place and bindings. `try expr else { fallback }` unwraps an optional/result in an expression; on failure the handler must yield the success type or diverge. `try expr else error { ... }` binds the owned error (only for `Result`). `try value;` as a statement discards a failure; `target = try expr;` installs success and leaves target unchanged on failure. Postfix `?` propagates `None` or `Err(e)` when compatible with the enclosing return outcome. It does not catch runtime traps. Use explicit `match` when the fallback differs by variant or when preserving `Ok(None)` matters.

## Core and standard library reference

### Built-in free operations and ownership

| Operation | Effect / ownership |
|---|---|
| `assert(bool)` | Unit; traps `RE007` with source location on false. Works in ordinary functions and tests. |
| `drop(owner)` | Consumes an owned named `string`, `List<T>`, or `Box<T>` local/parameter and releases now. Active loan is `BE005`. A `var` slot may be reinitialized. |
| `replace(place, value)` | Requires writable place and same `T`; evaluates new value first, installs it bitwise, returns previous owner unreleased for caller to use/drop. Works on local, share parameter, fields, arrays, List elements, nested places and through Box. |
| `swap(a, b)` | Exchanges writable places of same type without copying heap storage. Same-collection dynamic array/List indices supported; equal indices are no-op. Other overlaps remain `BE005`. |
| `Box(value)` / `unbox(box)` | Core single-owner heap indirection. Constructor moves `value`; `unbox` consumes box and returns content. Heap exhaustion can trap. `use alloc::Box` is `Deprecated` compatibility syntax; Box is Core. |
| `value.borrow()` / `value.share()` | Create a read-only or exclusive mutable loan from an appropriate named owner/place. Box dereferences for content borrow/share. |
| `value.copy()` | Explicit copy only for non-Unit primitive values; aggregate copies are rejected. |

User-defined same-named identifiers can shadow built-ins. Do not name project helpers `replace`, `swap`, `drop`, `assert`, `Box`, or `unbox` unless shadowing is deliberate.

### Strings, characters, UTF-8

`string` is an owned UTF-8 byte sequence. Quoted literals support `\n`, `\r`, `\t`, `\\`, `\"` and interpolation; backticks preserve raw newlines/escapes and do not interpolate (double a backtick to escape it). `loop ch in value` iterates Unicode scalars, holding a read loan. `len()` is bytes, not characters. `char` is exactly one Unicode scalar.

| String operation | Signature and behavior |
|---|---|
| `len` | `borrow self -> u32`, UTF-8 byte count. |
| `is_char_boundary` | `(u32) -> bool`, true at scalar starts or end. |
| `byte_at` | `(u32) -> u8?`, raw byte. |
| `scalar_at` | `(u32) -> u32?`, decode at byte offset; continuation/out-of-range yields None. |
| `next_scalar` | `(u32) -> (u32,u32)?`, scalar and next byte offset. |
| `starts_with`, `ends_with` | borrowed string argument, exact byte/UTF-8 prefix/suffix. |
| `find` | borrowed needle, first byte offset `u32?`; empty needle is `Some(0)`. |
| `split_next` | `(borrow string delimiter, u32 start) -> (u32,u32,bool)?`; reports field end, next byte start, and whether a following field exists; preserves empty fields; start must be a scalar boundary. |
| `view` | `(start,end) -> (borrow string)?`; half-open valid UTF-8 byte range. Owner must be a stable named value; returned references can only escape via supported `from` string parameters. |
| `slice` | `(start,end) -> string?`; validates boundaries and copies into owned String; allocation can fail by trap in fixed pool. |
| `concat` | `(borrow string suffix) -> string`; creates new owner. |
| `push_str` | `share self, borrow string suffix -> Unit`; appends in place, may grow/trap. Does not forward through Box. |

There is no String `is_empty`, `contains`, or `chars`: use `s.len() == 0`, `s.find(needle).is_some()`, and `loop ch in s`. String interpolation accepts single-line expressions yielding an integer, float, bool, char or string. `"{n + 1:04} {label.len()}"` evaluates each expression once in order. Use locals for quoted strings and expressions containing braces. See [expression tests](../../crates/memobits-cli/tests/g4_interpolation.rs). Braces can be escaped `{{`/`}}`; alignment/width, integer base and float precision forms are supported within bounded widths. Interpolation of runtime values allocates; constant-only interpolation can fold to a static literal.

Fixed byte arrays `array<u8, N>` have `validate_utf8(length: i32) -> i32 ! Utf8Error`, `view_str(start,end) -> (borrow string)?`, and `to_utf8_string(length) -> string ! Utf8Error`. Validation covers the selected byte range and rejects invalid/truncated UTF-8. Views allocate nothing; the byte array cannot be mutated while a view lives. A buffer read from host is raw bytes until validated. `view_str` view cannot yet be returned from a function.

### Core `List<T>` and fixed arrays

In an expected List position, `let values: List<i32> = [1, ..pair, ..3..=5];`
evaluates each source once from left to right. Use
`let squares: List<i32> = [loop n in 1..9 step 2 { n * n }];`
to transform a sequence. A `continue` skips insertion and `break` ends
construction. The ordinary iteration rules apply. Reading a collection
does not transfer its non-copy elements to the new List.


`List<T>` is an owned, dynamic contiguous sequence in Core (`Stable` language feature). Empty `[]` needs contextual `List<T>` type and no storage until growth. It admits primitive and owned types including strings, records, tuples, enums, arrays, nested Lists, and supported function values. It owns elements and releases them on clear/drop/reassignment/scope exit.

| API | Signature / semantics |
|---|---|
| `List::with_capacity(n)` | `u32 -> List<T>`; expected type needed; allocates room, traps on failure. |
| `len`, `capacity` | borrowed receiver -> `u32`. `capacity` is allocated slots. |
| `reserve(n)` | share receiver, ensure `len+n`, does not change length; may trap. |
| `try_reserve(n)` | share receiver -> bool; false means unchanged collection. |
| `shrink()` | share receiver; discard unused capacity; empty List becomes capacity 0. |
| `get(i)` | borrow receiver -> `T?`; primitive elements only. Use `items[i]` in place for owners. |
| `contains(v)`, `index_of(v)` | borrow receiver; primitive element types only. First index or None. |
| `push(v)` | share receiver; moves `v` in. |
| `try_push(v)` | share receiver -> `T?`; None on append, Some(original value) on allocation refusal; collection unchanged if rejected. |
| `pop()` | share receiver -> `T?`; moves last element out; capacity retained. |
| `insert(i,v)` | share receiver; `i <= len`, shifts right, otherwise bounds trap. |
| `remove(i)` | share receiver -> `T`; requires `i < len`, shifts left and returns owner. |
| `clear()` | share receiver; drops all elements but retains storage. |
| `items[i]` | bounds-checked place; primitives copy; owned elements remain in place; assignment releases replaced owner. |
| `loop item in items` | primitive copy or read-only loan for non-copyable item. |

Use `List` instead of hand-writing a dynamic array. It does not provide a general hash map or arbitrary iterator protocol. `get`/`contains`/`index_of` are intentionally primitive-only; key behavior belongs to the collections source package or an application-specific supported abstraction. `is_empty` is absent; compare `len()` with zero.

`array<T, N>` is fixed-size, homogeneous and inline; `N` is a `u32` literal/constant/const parameter. Use `[value; N]` only when `value` is copyable (repeat evaluates it N times); non-copyable elements require individually built/moved values. There is no `.len()`; N is part of the type. Indexing constant out of range is a type error, dynamic out of range traps. `contains`/`index_of` support numeric/bool element arrays. Arrays are appropriate for bounded buffers, tuples of uniform known length, and fixed protocol records; use List for runtime growth.

### Box, outcomes, and numeric methods

`Box<T>` is a Core single-owner heap pointer (one pointer word) and works with `alloc=true/false`. Use it for a recursive owned structure or indirection; do not recreate a box type. `Box` cannot contain `borrow`/`share` references, Unit, or gated reference payloads. Field access, assignment, indexing, methods, matches, `replace`, `swap`, and supported borrow/share coerce through a named box. `push_str`/`concat` do not forward through Box; `view` needs stable owner. Recursive Box drop uses iterative release.

Outcome APIs: `.is_some()`, `.is_none()`, `.is_ok()`, `.is_err()` borrow and preserve the value. `Option`/`Result` are suffix type constructors and match constructors are in [Errors and outcomes](#errors-and-outcomes). Error fields should be public if an external boundary needs them.

Numeric method inventory: bitwise helpers; checked/wrapping/saturating/overflowing arithmetic; checked shifts; rotations; bit counts; power; signed absolute value. Exact methods and behavior are in [Numeric operations and casts](#numeric-operations-and-casts). Prefer these built-ins to hand-written overflow logic.

For binary data, import [byte_io](../../libraries/byte_io/README.md)
with `use byte_io;` and `use byte_io::{ByteView, ByteCursor};`.
For a four-byte array, write `let view: ByteView<4> = ByteView::all();`,
then `var cursor := view.cursor();`. A call such as
`cursor.read_u16_be(data.borrow())` returns an optional value.
A failed read or write leaves the position unchanged.

### Embedded Core collections and external `containers`

Memobits has two collection mechanisms. The compiler embeds the Core collection
module as `$core_collections`; `Queue`, `IntSet`, `IntMap`, `Map`, and `Set`
are available without declaring a dependency or writing a `use` statement.
They are convenient built-in source types, not names imported from the
`containers` package. A minimal Core example is:

```memobits
test fn embedded_core_collections() {
    var queue: Queue<i32> = Queue::new();
    queue.enqueue(7);
    let first := match queue.dequeue() {
        Some(value) => value,
        None => -1,
    };
    assert(first == 7);

    var ids := IntSet::new();
    assert(ids.insert(7));
    assert(ids.contains(7));
}
```

The external source package at `libraries/collections` provides the
`KeyIdentity`, `KeySet<T>`, and `KeyMap<K,V>` abstractions for records keyed by
a stable `u32` identity. These require a local source dependency and explicit
named imports. The `import` list selects package exports; `use containers;`
also makes public extensions from the module available to method resolution.
For an application directory whose sibling `libraries` directory contains
this repository's package, the manifest and source begin as follows:

```toml
[dependencies.containers]
type = "source"
src = "../libraries/collections"
import = ["api::KeyIdentity", "api::KeySet", "api::KeyMap"]
```

```memobits
use containers;
use containers::{KeyIdentity, KeySet, KeyMap};

type User { id: u32, revision: u32 }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}

fn main() -> i32 {
    var users: KeySet<User> = KeySet::new();
    assert(users.insert(User { id: 7, revision: 1 }));
    assert(!users.insert(User { id: 7, revision: 2 }));
    var by_user: KeyMap<User, i32> = KeyMap::new();
    by_user.put(User { id: 7, revision: 2 }, 42);
    let query := User { id: 7, revision: 0 };
    let score := by_user.read(query.borrow(), fn(value) => value.copy());
    assert(score.is_some());
    let taken := by_user.take(query.borrow());
    assert(taken.is_some());
    42
}
```

Choose one source for a collection on both sides of a module boundary.
A package-loaded `Queue` and an embedded `Queue` are distinct types, even
when their source is identical. Maps and sets scan entries linearly.

| Collection | Key operations and ownership |
|---|---|
| `Queue<T>` | `try_enqueue` returns `None` on success or `Some(value)` on refusal. `dequeue` removes the first item and shifts the others. |
| `IntSet`, `IntMap<V>` | Keys are `u32`. Set `try_insert` returns `Some(true)` for insertion, `Some(false)` for a duplicate or `None` on refusal. Map `try_put` returns the rejected value or `None` after insertion or replacement. Only `IntMap<i32>` has `get_or`. |
| `Set<i32>`, `Map<i32,i32>` | Use `new_i32()` or `with_capacity_i32(n)` for signed keys. Refusal results match `IntSet` and `IntMap<i32>`. |
| `Set<string>`, `Map<string,i32>` | Use `new()` or `with_capacity(n)`. Lookup borrows the key and compares UTF-8 bytes. Set `try_insert` returns an insertion flag and the rejected key on refusal. Map `try_put` returns `Some(key)` only on refusal. Replacement keeps the stored key and returns `None`. |
| `KeySet<T>`, `KeyMap<K,V>` | Import these from the source package. Equal `KeyIdentity.key_id()` values identify one entry. `KeyMap.try_put` keeps the original key on replacement and returns the incoming pair on refusal. `try_insert_entry` can retry that pair. |

For keys such as 64-bit ticket numbers, import `KeyEquality`, `EqSet`
and `EqMap` from the same source package. Define `Other = Self` and compare
two borrowed keys with a stable equivalence relation. See the runnable
[ticket example](../../examples/guide/src/collections.mb).

Use `visit` for ordered, read-only access to queue items, set elements
or map key/value pairs. Return `false` to stop early. The callback may
update a separate accumulator. See the [ordered examples](../../examples/guide/src/core_collections.mb).

Use `KeyMap.update(query.borrow(), writer)` to change a stored value in
place. The writer takes a `share V` parameter and returns an owned, non-Unit result.
A hit yields `Some(result)`, a miss yields `None`. The exclusive loan ends
on return. Primitive fields, tuple slots and indexed elements of a named
mutable owner can be passed directly to a share parameter, as in
`increment(p.count.share())`. See the [projection tests](../../crates/memobits-cli/tests/scoped_share.rs).

`KeyMap.read(query.borrow(), reader)` lends the value to a
`borrow fn(borrow V) -> R` callback and returns `Some(result)`. A miss returns
`None` without calling the reader. The loan ends when the callback returns.
Copy a primitive with `value.copy()` inside the reader or use `take` to
remove and own the stored `(K,V)` pair. See the [collection API](../../libraries/collections/README.md)
and the [embedded](../../examples/guide/src/core_collections.mb) and
[package](../../examples/guide/src/collections.mb) examples for capacity,
duplicate and retry behavior.

### `core::ops` reference

Operator mappings supported for user nominal types: `+ Add`, `- Sub`, `* Mul`, `/ Div`, `% Rem`, `& BitAnd`, `| BitOr`, `^ BitXor`, `<< Shl`, `>> Shr`, unary `- Neg`, `==/!= PartialEq`, order comparisons `PartialOrd`, and matching compound-assignment interfaces (`AddAssign`, `SubAssign`, `MulAssign`, `DivAssign`, `RemAssign`, `BitAndAssign`, `BitOrAssign`, `BitXorAssign`, `ShlAssign`, `ShrAssign`). Arithmetic interfaces use associated `Rhs` and `Output` and a by-value operator method (`add`, `sub`, `mul`, `div`, `rem`, `bitand`, `bitor`, `bitxor`, `shl`, `shr`); Neg has `Output` and `neg`; PartialEq uses borrowed self and `eq`; PartialOrd uses borrowed self and `lt`, `le`, `gt`, `ge`; assignment methods use `share self` and Unit result. Import e.g. `use core::ops::Add;`, then `extend Type of Add { ... }`. Operator overloading for primitive types is fixed. `&&`, `||`, `=`, and `~` do not overload.

## Modules, packages, and host capabilities

### Source modules and visibility

Each `.mb` file under the configured source root is a module named by its relative path without extension (nested path segments form module paths). A module import can be `use model;`, `use model::Point;`, or grouped `use model::{Point, make};`; aliases are supported. Public names need `pub`, and a public type's fields each need their own `pub` for external reads/writes. Private items are module-local. `use module;` also brings public extensions into method resolution; selective names alone do not.

To expose a public declaration through another module, use
`pub use text::byte_length as reexported_byte_length;` as in
[`functions.mb`](../../examples/guide/src/functions.mb). The
[consumer](../../examples/guide/src/ownership.mb) calls
`functions::reexported_byte_length("abc")`. A plain `use` stays private.
See [modules and visibility](../language/rules.md#12-modules-and-visibility).

Root-level `extern fn` declarations are required for CLI console imports. A child module can use root wrappers (`pub fn put(s: borrow string) { write_str(s); }`) and imports from root. Circular `use` between root and child is accepted for this wrapper pattern. Prefer a one-directional application design when possible, with host wrappers at the edge.

### Source and binary dependencies

Each `[dependencies.NAME]` table accepts exactly `type`, `src`, `import`, and
`external`; unknown fields are rejected. `type`, `src`, and `import` are
required. `type` is `"source"` or `"binary"`; `src` identifies the local
source package directory or binary artifact. `import` is a required array of
selected exports. Use `import = []` to import every public export. `external`
is optional and defaults to `false`. The dependency table does not accept
package identity or version fields. A minimal source dependency is:

```toml
[dependencies.containers]
type = "source"
src = "../libraries/collections"
import = ["api::KeyIdentity", "api::KeySet"]
```

For all public exports, use `import = []` explicitly. Binary dependencies
select Wasm package exports and are bounded by exact ABI metadata, signatures,
hashes and ownership adapters. The dependency resolver validates package
graphs, selected exports and cycles; `mb lock` records deterministic
source/binary graph material, and `--locked` requires/checks it. Source
packages compile into the root module/artifact; binary packages can be
embedded or external sidecars. These package interfaces are `Experimental`;
do not infer that every public language type is exportable or that arbitrary
host ABI linking exists.

The empty-import form is still an explicit required field:

```toml
[dependencies.some_package]
type = "source"
src = "../some-package"
import = []
```

The private package ABI and Component ABI are versioned implementation formats, not stable public compatibility promises. Supported package boundary types include bounded scalars, outcomes, owned String/List, nominal records/enums, arrays, and some borrowed String optional results. Shape/depth/visibility/parameter-count restrictions apply. Library exports must be explicitly listed in `[export]`; `pub` alone does not export a function. At most 16 flattened canonical parameters are accepted for supported library Component exports. Do not expose closures, Box, lexical references, generics as polymorphic ABI or unsupported aggregate layouts. Verify boundary behavior using Component/package integration tests and the matching runtime.

### Host profiles and console

Language code can declare `extern fn`; this does not make an implementation exist. The current end-to-end host profile is `cli`, module `memobits:console`. The project manifest must list the exact imported capability and type; runner rejects missing, unknown, or mismatched imports. Application selection should be: CLI tools use this profile; browser applications requiring DOM/fetch/storage are not supported by a shipped web profile; host-independent computational libraries avoid extern calls.

| Capability | Source declaration | Behavior/constraint |
|---|---|---|
| `write_i32` | `extern fn write_i32(value: i32);` | Writes `Host i32: <value>` to stdout. |
| `read_scalar` | `extern fn read_scalar() -> u32;` | Reads one UTF-8 scalar; EOF sentinel `0x110000`; invalid/truncated UTF-8 errors. |
| `write_scalar` | `extern fn write_scalar(value: u32);` | Emits one Unicode scalar; invalid scalar errors. |
| `write_str` | `extern fn write_str(text: string);` (or borrow string) | Writes UTF-8 bytes without newline or guest allocation; validates bounds/UTF-8. Works with fixed-memory mode and views. |
| `read_line` | `extern fn read_line() -> string?;` | Reads owned line without CR/LF, None only at EOF; empty line is Some(""); needs alloc=true. Shares input stream with scalar read. |
| `read_into` | `extern fn read_into(buffer: share array<u8,N>) -> u32;` | One raw read into buffer; byte count, 0 EOF; no UTF-8 validation or allocation. Manifest type `bytes -> u32`. |
| `read_line_into` | `extern fn read_line_into(buffer: share array<u8,N>) -> i32;` | Line without CR/LF; byte count, -1 EOF; too-long line errors and is consumed; no UTF-8 validation/allocation. Manifest `bytes -> i32`. |

Other host services, standard input/output/error as separate streams, filesystem, network, process, GUI, browser APIs and arbitrary WASI are `Unsupported` in the inspected slice. The Component exposes WIT console imports only for the typed capabilities implemented (notably scalar console calls); `write_str` has a source/core Wasm path and fails closed in Component builds. Do not infer that the whole CLI host table automatically works in Components.

### Core Wasm, Wasmtime, and Component Model

`mb build` emits a core Wasm module by default. `mb run` and `mb test`
use Wasmi. The default CLI also provides Wasmtime for `mb exec` and
Component support for `mb build --component`. See the
[Component example](../../examples/topics/component/README.md).

The [Component contract](../language/component-model-contract.md) defines
the supported signatures and limits. These include scalar options through
32 levels, outcomes with root or supported derived errors, and selected
String, List, record, enum and fixed-array shapes. Application entries
take no arguments. Library functions require explicit export aliases.
`mb exec` invokes supported zero-argument exports. Use an external
Component host for parameterized library exports.

## Diagnostics, limits, and debugging

Diagnostics use category codes, English message, file/line/column and source caret. Preserve complete output. A code may have multiple causes; interpret message plus span rather than memorizing code alone.

| Code / family | What it commonly means | Supported correction |
|---|---|---|
| `SE002` | Invalid grammar/declaration form: wrong borrow/share placement, invalid enum declaration punctuation, unsupported context. | Use `x: borrow T`/`x: share T`; `type State [A, B]`; inspect parse location. |
| `NE001`–`NE006` | Name binding failures such as unknown/duplicate locals or parameters, unknown names/types, unknown enum variants, and duplicate record fields/variants. | Check spelling, declaration order, scope, type names, and the enum/record declaration. |
| `ME005`–`ME010` | Module graph, import, visibility, qualified-name, or cross-module declaration errors. `ME006`/`ME007` distinguish missing and private qualified items in tested cases; `ME008` includes invalid module-only imports. | Check the module path, direct dependency/import edge, selected export, and `pub` visibility. A `use package;` does not select every package export into the local name scope. |
| `TE001` | Removed/unknown type spelling (`String`, `Option`, etc.). | Use `string`, `T?`, `T ! E`, `T ?! E`, `char`, `array<T,N>`. |
| `TE002` | Type mismatch or insufficient generic inference. | Add a type annotation or numeric suffix; fix branch/initializer types. |
| `TE004` | Assignment/call requires mutable binding/place. | Use `var` or a `share` parameter; call mutating closure only through mutable slot. |
| `TE007` | Unsupported operator/bound/method, missing generic evidence, invalid projection. | Import/implement correct interface; avoid unsupported type/method combination. |
| `TE008` | Out-of-range literal, nonpositive step literal, array index, or constant size. | Correct bound and use the exact integer type. |
| `TE017` | Unsupported type or operation shape (often aggregate copy, bad List method element type, closure escape, invalid numeric operation). | Read the stated restriction; use in-place projection, List indexing/replace/pop or named function. |
| `TE020` / `TE021` | `break` / `continue` used outside a loop. | Put the control transfer inside a supported loop; these are type-analysis diagnostics, not `SE002`. |
| `TE022` | Move-out of non-copyable field/List/array element or read path requires place. | Borrow/read in place; use `replace`, `pop`, `remove`, or `unbox` when taking ownership. |
| `TE026` | Infinite-size recursive inline type. | Insert Box indirection at recursive edge. |
| `TE029` / `TE030` / `TE031` | `try` operand/pattern/exhaustiveness problem. | Use matching outcome; use `try ... else`; cover missing patterns. |
| `BE001` | Use after move or invalid ownership transfer/capture. | Pass borrow/share; reconstruct a needed value or consume once. |
| `BE005` | Overlapping live loans or mutation while a read loan is live. | Shorten loan lifetime; move mutation after last read; use supported swap for two indexed places. |
| `LE001`–`LE006` | Constant arithmetic/shift/cycle/nonconstant/array const limit. | Correct operation/range, remove cycle, use permitted static expression. |
| `LE900` | Backend/export representation gate. | Change target boundary shape or keep it internal; do not bypass backend validation. |
| `PE001`–`PE008` | Project, manifest, usage, target, build-setting or formatter project errors. | Correct path/manifest/command. `PE007` stack/build settings; `PE008` formatter could not safely rewrite. |
| `RE001`–`RE009` | Runtime/engine and entry adapter failures: Wasm validation, unsupported import, instantiation, missing export, signature mismatch, fuel exhaustion, guest trap, stack overflow, and entry ABI adaptation, respectively. | Correct the artifact/import/export contract, raise or remove the fuel limit when appropriate, and investigate the trap reason. `try` handles outcome values; it cannot catch traps. |
| `BE001`, `BE005` and other `BE*` | Ownership and loan diagnostics, including use after move and conflicting live access. | Keep ownership transfers explicit; shorten loans or use supported mutation operations. See [Ownership, borrowing, and memory](#ownership-borrowing-and-memory). |
| Other `SE*`, `TE*`, `BE*`, `NE*`, `ME*`, `LE*`, `PE*`, `RE*` | The prefix identifies syntax, type, borrow, name, module, static-operation, project, or runtime category. The diagnostics crate accepts three-digit codes from 001–999, but that does not mean every number in every group is emitted. | Read the diagnostic message/span and the owning stage. Search the exact code in source/tests before relying on a guessed description. |

There is no separate `Native` or `Memory` diagnostic prefix in the current
diagnostic category registry. Backend representation failures use `LE900`;
ownership/loan rules use `BE*`; guest execution failures use `RE*` (including
trap/allocation failures as `RE007` and stack overflow as `RE008`). Do not
infer a native execution backend: the shipped execution paths are WebAssembly.
`MW` is reserved for migration warnings by the diagnostic registry, not a
runtime or memory-error family.

Practical isolation: save a minimal project manifest and only the failing module; run `mb syntax`, `mb resolve`, `mb analyze-project`, `mb ownership-project`, and finally `mb check` as appropriate. For build/runtime issues, use a separate output path and run `mb build`, then `mb run artifact.wasm`; compare with `mb exec` only after Wasmi behavior is established. Include compiler commit, exact command, manifest, smallest source reproducer, full diagnostic and expected result in a defect report. Do not disable ownership/backend validation or replace a rejected feature with unsafe raw Wasm assumptions.

### Important restrictions and alternatives

* **SE002 parameter/receiver syntax:** mode follows colon in named params; receiver mode precedes `self`. Do not copy Rust `&T` syntax.
* **TE017 argument temporary / inference:** bind an aggregate temporary if the current use-site does not admit it; annotate ambiguous numeric/generic values. Direct call-result borrow support is not proof that borrowed values may escape.
* **BE001 / TE022:** moves invalidate the source, and projections do not implicitly move a field/index out. Use borrow for reads, List `pop`/`remove`, `replace`, or Box `unbox` for explicit take.
* **BE005:** do not mutate owner during live loan or closure/loop borrow. Reduce scope and sequence uses.
* **List operations are intentionally bounded:** `get` returns copy-only primitive; owned access is an in-place place. `contains`/`index_of` are primitive-only; use a loop over values or appropriate source collection.
* **String API is byte-conscious:** byte offsets must be UTF-8 boundaries for views/slices; use `scalar_at`/scalar loop for Unicode semantics. No `String.contains` or `chars` shortcut.
* **Type error vs host failure:** a valid extern signature may still lack a manifest capability. Declare and enable the exact CLI import, or remove host dependency.
* **Component/package restrictions:** public visibility does not equal exportability. Change the API to supported boundary shapes or keep unsupported owner types internal. Do not claim a stable ABI.
* **Fixed-memory exhaustion:** `alloc=false` is not allocation-free for String/List/Box/closures; it uses a bounded pool. Reserve/capacity/try APIs help for Lists, while many String constructors still trap on exhaustion. Pick alloc=true unless deployment requires fixed memory.

## Small working patterns

These are concise runnable patterns drawn from the executable guide's established syntax. They are intended as reusable shapes; a surrounding project still needs a manifest/entry.

### Function, record, enum and outcomes

```memobits
type Point { x: i32, y: i32 }
type State [Ready, Count(i32), Failed]
type Problem: Error { pub offset: i32? }

fn magnitude_hint(point: borrow Point) -> i32 {
    point.x + point.y
}

fn parse_count(value: i32?) -> i32 ! Problem {
    match value {
        Some(n) => Ok(n),
        None => Err(Problem { code: 1, offset: Some(1) }),
    }
}

test fn outcome_and_record() {
    let point := Point { x: 40, y: 2 };
    assert(magnitude_hint(point.borrow()) == 42);
    assert(parse_count(Some(42)).is_ok());
}
```

### Collection, UTF-8, and ownership

```memobits
fn byte_total() -> u32 {
    var values: List<u32> = List::with_capacity(2);
    values.push(40);
    values.push(2);
    values[0] + values[1]
}

fn unicode_length(value: borrow string) -> u32 {
    var count: u32 = 0;
    loop ch in value { count += 1; }
    count
}

test fn collection_and_text() {
    assert(byte_total() == 42);
    assert("é😀".len() == 6);
    assert(unicode_length("é😀") == 2);
}
```

`List::with_capacity` needs contextual type, and `List` access through index is bounds-checked. String `len` counts UTF-8 bytes while the scalar loop counts Unicode scalar values.

### Generics and closures

```memobits
fn identity<T>(value: T) -> T { value }

fn apply(value: i32, f: borrow fn(i32) -> i32) -> i32 { f(value) }

fn make_adder(amount: i32) -> fn(i32) -> i32 {
    fn(value) => value + amount
}

test fn generic_and_function_values() {
    let increment := make_adder(1);
    assert(identity(41) == 41);
    assert(apply(41, increment) == 42);
}
```

This closure example demonstrates an **owned** closure return; a capturing borrowed closure is second-class and cannot use this escape pattern. Function values are move-only. If the compiler version rejects a particular function-value loan form, use an annotated local owned value and call it directly; do not assume copying.

### Module organization

Given `src/main.mb` and `src/math.mb`, `main.mb` can `use math::add;` and call `add(40,2)`. Export a name with `pub fn add...`; a module's private helper stays private. A module that defines public extension methods should be imported directly (`use geometry;`) when methods are used; selective imports are not an extension activation shortcut. `mb resolve` verifies paths/visibility before a full `mb check`.

### CLI interaction

Host declarations belong in root module and manifest as above. A simple output function is:

```memobits
extern fn write_str(text: string);

fn main() -> i32 {
    write_str("Hello from Memobits\n");
    0
}
```

The returned `i32` is a guest result printed by `mb run`; it is not a shell exit status. For input, use `read_line() -> string?` with `alloc=true`, or a fixed `array<u8,N>` and `read_line_into` then `view_str`/`validate_utf8` in fixed memory. Verify through `mb run --project project.toml`, not by assuming console host behavior from a compiler check.

## Complete application: terminal task list

This small line-oriented task list uses only verified CLI console imports, owned Strings, Core Lists, modules, outcomes, functions and tests. It intentionally avoids filesystem persistence because no filesystem host API is shipped. Commands: `add <title>`, `done` (mark the first task complete), `list`, `quit`. This is a complete in-memory session application, not a persistent database.

### `project.toml`

```toml
[package]
name = "task-list"
entry = "main::main"

[build]
alloc = true

[host]
profile = "cli"

[[host.imports]]
module = "memobits:console"
name = "read_line"
params = []
result = "string?"

[[host.imports]]
module = "memobits:console"
name = "write_str"
params = ["string"]
result = "unit"
```

### `src/main.mb`

```memobits
extern fn read_line() -> string?;
extern fn write_str(text: borrow string);
pub fn input_line() -> string? { read_line() }

pub fn say(text: borrow string) {
    write_str(text);
}

use todo;

fn main() -> i32 ! Error {
    todo::run()
}
```

### `src/todo.mb`

```memobits
use main::input_line;
use main::say;

type Task { title: string, done: bool }

fn add(tasks: share List<Task>, title: string) {
    tasks.push(Task { title: title, done: false });
}

fn complete_first(tasks: share List<Task>) -> bool {
    if tasks.len() == 0 { return false; }
    tasks[0].done = true;
    true
}

fn print_tasks(tasks: borrow List<Task>) {
    loop i in 0..tasks.len() {
        if tasks[i].done {
            say("[x] ");
        } else {
            say("[ ] ");
        }
        say(tasks[i].title.borrow());
        say("\n");
    }
}

pub fn run() -> i32 ! Error {
    var tasks: List<Task> = [];
    say("Commands: add <title>, done, list, quit\n");
    loop {
        say("> ");
        let line := match input_line() {
            Some(input) => input,
            None => { say("\n"); break; }
        };

        if line.starts_with("add ") {
            let title := try line.slice(4, line.len()) else {
                say("Title is not on a UTF-8 boundary.\n");
                continue;
            };
            add(tasks.share(), title);
            say("Added.\n");
        } else if line.len() == 4 && line.starts_with("done") {
            if complete_first(tasks.share()) {
                say("First task completed.\n");
            } else {
                say("There are no tasks.\n");
            }
        } else if line.len() == 4 && line.starts_with("list") {
            print_tasks(tasks.borrow());
        } else if line.len() == 4 && line.starts_with("quit") {
            break;
        } else {
            say("Unknown command.\n");
        }
    }
    Ok(0)
}

test fn task_list_stores_and_completes() {
    var tasks: List<Task> = [];
    add(tasks.share(), "write tests".concat(""));
    assert(tasks.len() == 1);
    assert(!tasks[0].done);
    assert(complete_first(tasks.share()));
    assert(tasks[0].done);
    assert(tasks[0].title.len() == 11);
}

test fn completion_on_empty_list_is_safe() {
    var tasks: List<Task> = [];
    assert(!complete_first(tasks.share()));
    assert(tasks.len() == 0);
}
```

The module-level host wrappers keep extern declarations at the root; child module imports are explicitly visible. The `add` function takes a share loan to the List and an owned title, moving the title into the new Task. `print_tasks` borrows the list and reads each String in place. `slice` copies a valid UTF-8 range into the owned title; the source line can then leave scope. `complete_first` checks length before indexing. No task is moved out of the List.

### Run and verify

From the project directory, with `mb` on `PATH`:

```sh
mb project
mb resolve
mb check
mb fmt
mb fmt --check
mb test
mb run
mb build --output task-list.wasm
mb run task-list.wasm --project project.toml
mb exec task-list.wasm --project project.toml
```

Type `add Write the launch notes`, `list`, `done`, `list`, `quit`. The interaction should show the title once with `[ ]` and then `[x]`. This is an expected behavioral scenario, not a captured transcript; exact prompt interleaving is host/terminal dependent. Artifact runs pass the manifest to enable console imports. Source tests exercise storage/completion without stdin. The validation ledger below distinguishes these documented commands from commands actually executed while preparing this document.

## How an AI Agent Should Develop Applications in Memobits

### Before writing code

1. Read this masterclass completely, especially the restrictions and maintenance update rule.
2. Identify the target host profile. If the task needs an unsupported host API, do not quietly fake it; report the gap or choose an existing CLI/core-only workflow.
3. Identify standard-library functions and types needed. Check this reference before implementing a collection, string operation, conversion, memory abstraction, error path, or host bridge.
4. Choose existing structures by semantics: `array<T,N>` for fixed shape, Core `List<T>` for owned dynamic sequence, bundled containers for their limited key models, `Box<T>` for indirection, `T?`/`T ! E` for expected absence/failure.
5. Select stable language features for core logic; isolate experimental package/component/host boundaries behind small modules.
6. Design module boundaries and public names/fields; directly import extension modules where methods are used.
7. Check known compiler limits relevant to shape and target: ownership projections, callback escape, generic evidence, fixed memory, external ABI.
8. Establish commands: at minimum `mb check`, `mb test`, `mb fmt --check`, and the correct source/artifact runner. For dependencies include `mb lock` and `--locked` where reproducibility is required.

### During development

* Prefer verified Core/library operations over custom reimplementations. Do not write a dynamic array when `List<T>` works or a UTF-8 decoder when `scalar_at`/`validate_utf8` fits.
* Use actual syntax: lowercase `string`, suffix outcomes, `array<T,N>`, `let`/`var`, `name: borrow T`, `name: share T`.
* Decide whether each function owns, borrows, or mutates each input. Avoid taking ownership when only reading; make loans short and do not move fields/elements implicitly.
* Avoid unsupported language patterns and assumptions imported from Rust, C, TypeScript, Python, or familiar standard libraries.
* Build in small steps. Run `mb syntax`/`mb resolve` early for parser and import problems, then `mb check`; compile/test after adding a behavior rather than writing the entire application before feedback.
* Add source-level `test fn` checks for meaningful behavior; each test should use assertions that identify facts clearly. Run the app as well because a check does not establish I/O/runtime behavior.
* Resolve errors by reading the diagnostic and applying the supported alternative in this file. Never suppress or bypass ownership/backend errors without a proven language rule.

### At completion

1. Run relevant tests and full compiler checks.
2. Build/execute through the intended host and runtime; run a standalone artifact where that boundary matters.
3. Verify important success, empty, error, and boundary paths; use Wasmtime comparison where needed.
4. Format and confirm with `mb fmt --check`.
5. Report which commands passed and any limits or unverified paths; do not claim an unrun host/Component behavior.

### Compact checklist

- [ ] Host profile is supported and declared.
- [ ] Existing APIs and collections were checked before custom utility code.
- [ ] Types, imports, visibility, and extension activation are correct.
- [ ] Ownership mode for every heap-owning input is deliberate.
- [ ] No unsupported pattern was imported from another language.
- [ ] `mb check`, tests, formatting, and correct run/build path passed.
- [ ] Host input/output and important boundary/error paths were exercised.
- [ ] Remaining experimental or unverified behavior is reported accurately.

## Validation ledger and known gaps

For current expectations, use the [guide README](../../examples/guide/README.md).
It records the test summary and commands for checking source and standalone
Wasm. The [examples catalog](../../examples/README.md) explains how the CLI
suite checks each project's output.

### Review history

The 2026-12-15 review covered named argument evaluation, optional access,
re-exports, `drop`, collection reads and Component limits. The external
`containers` example returned `Result: i32(42)` in an isolated project.
The guide passed its source and standalone Wasm tests. Source, Wasmi and
Wasmtime runs returned `Result: Ok(i32(42))`.

The earlier validation at `b03eec0d1a6194eaaabcaf185dc3f28e4abf38b9`
on 2026-12-14 covered the examples below. The generic `first_or` fragment
remains illustrative because its bound is intentionally undefined.

| Example | Earlier result |
|---|---|
| Guide | Source and standalone tests passed. Source, Wasmi and Wasmtime runs returned `Result: Ok(i32(42))`. |
| `small_patterns` | Three tests passed and the source run returned `Result: i32(42)`. |
| `cli_interaction` | The source run printed `Hello from Memobits` and returned `Result: i32(0)`. |
| Embedded collections | The Core `Queue` and `IntSet` test passed. A source dependency with `import = []` passed project checks. |
| Task-list application | Two tests passed. Source and standalone runs handled the documented input and displayed the completed task. |

### Known limits and unverified behavior

* CLI crate version is `0.1.0`, but no independent language version is declared and `mb --version` is unsupported (`PE004`).
* “Core” is not one conventional standard-library module: core intrinsics, `core::ops`, compiler-embedded collections, and the external source collection package have distinct availability and type identities.
* No general web/browser, filesystem, network, arbitrary WASI, or native execution host is shipped. WebAssembly generation alone does not provide these capabilities.
* This revision did not run the entire Cargo workspace suite or every Component/package ABI shape. Compiler `check`, selected crate tests, and successful examples do not establish behavior for every higher-order, generic, ownership, host, or backend combination.

## Part II — Developing Memobits Itself

### Contributor onboarding

This part is for contributors changing the compiler, runtime, CLI, package
system, standard library, or language behavior. It describes the current
implementation and points to verified repository entry points. Read the root
[`AGENTS.md`](../../AGENTS.md) before changing code; repository-specific
instructions take precedence over this overview.

### Repository orientation

The Cargo workspace is declared in the root `Cargo.toml`; active Rust crates
are under `crates/`, the source collection package is under
`libraries/collections/`, runnable Memobits projects are under `examples/`,
and user-facing/architectural documentation is under `docs/`.

| Responsibility | Main implementation location |
|---|---|
| Lexing, parsing, AST, formatting syntax | `crates/memobits-syntax/` |
| Shared diagnostic categories/codes and rendering data | `crates/memobits-diagnostics/` |
| Project manifests, source discovery, host declarations | `crates/memobits-project/` |
| Module graph, imports, visibility, name resolution | `crates/memobits-resolve/` |
| Type checking, generic/interface selection, constants, lowering | `crates/memobits-analysis/` |
| Core intrinsic registries and code-generation helpers | `crates/memobits-core/` |
| Typed control-flow IR and validation | `crates/memobits-ir/` |
| Move/loan validation | `crates/memobits-ownership/` |
| Wasm memory, layout, allocator, and code generation | `crates/memobits-wasm/` |
| Entry and package boundary metadata | `crates/memobits-entry-abi/`, `crates/memobits-package-abi/` |
| Wasmi/Wasmtime engines, host bridges, traps | `crates/memobits-runtime/` |
| CLI orchestration, `mb` commands, LSP, Component adapter | `crates/memobits-cli/` |
| Embedded collection source | `crates/memobits-resolve/` templates and `libraries/collections/` |

### Compiler architecture and behavior tracing

The current architecture guide is
[`docs/compiler/architecture.md`](../compiler/architecture.md); its
“Where to implement a feature” table maps common change types to implementation
boundaries. The current source-to-execution path is:

1. `memobits-project` loads `project.toml`, project settings, dependencies,
   source modules, exports, and declared host capabilities.
2. `memobits-syntax` tokenizes and parses each source file into a spanned AST.
3. `memobits-resolve` creates the module graph and resolves names, imports,
   visibility, package identity, and embedded modules such as `$core_collections`.
4. `memobits-analysis` checks types, control flow, generic/interface evidence,
   and constant expressions. It records selected semantic facts and lowers
   checked source to `memobits-ir::Program`.
5. `memobits-ir` validates typed blocks, instructions, and control-flow
   invariants. `memobits-ownership` independently checks moves, loans, and
   cleanup obligations.
6. `memobits-wasm` lays out guest memory and emits Core Wasm plus entry
   metadata. The CLI may then encode a bounded Component adapter.
7. `memobits-runtime` validates/instantiates artifacts and supplies configured
   imports: Wasmi backs source `mb run` and `mb test`; Wasmtime backs `mb exec`
   when that feature is enabled.

These are current boundaries, not a guarantee that every subsystem owns all
related policy. For example, the Core registry, analysis typing/lowering, and
Wasm emission cooperate for intrinsics; host capability declarations are
validated in project/CLI layers and implemented by runtime engines. Trace a
reported behavior across each boundary rather than fixing it in the first
file whose name sounds relevant.

### Runtime, diagnostics, and debugging

The guest allocator and trap protocol live in `memobits-wasm`; runtime engine
bridges are in `memobits-runtime/src/wasmi_bridge.rs` and
`wasmtime_engine.rs`, with trap mapping in `traps.rs`. CLI source runners and
standalone artifact runners adapt errors into diagnostics in
`memobits-cli/src/errors.rs` and `diagnostics.rs`. Runtime codes `RE001`–`RE009`
are defined at this mapping boundary. Guest traps such as checked arithmetic,
assertion, bounds, and allocation failures are reported as `RE007`; stack
overflow maps to `RE008`. There is no native execution backend or separate
native/memory diagnostic family in the current category registry.

For a reported defect, record the exact command, manifest, source, expected
behavior, actual output, and commit. Reduce it to the smallest reproducer, then
locate the first stage whose output diverges: parse (`mb syntax`), graph/name
resolution (`mb resolve`), types (`mb analyze`/`mb analyze-project`), loans
(`mb ownership`/`mb ownership-project`), full compile (`mb check`), emitted
artifact (`mb build`), or engine execution (`mb run`/`mb exec`). Preserve the
first diagnostic and source span; later diagnostics may be consequences.
Inspect the diagnostic definition and its regression test before changing a
code or message. Do not turn an internal compiler failure into a user
diagnostic or bypass IR/ownership checks.

### Tests, examples, and developer workflow

Tests are spread across crate unit tests, crate integration tests under each
`crates/<crate>/tests/`, CLI integration tests, and complete runnable projects
under `examples/`. `crates/memobits-cli/tests/examples_documented.rs` is a
golden/parity test: it reads each example README's expected output and test
summary, then compares source and standalone Wasm execution. Update those
expected blocks whenever example behavior intentionally changes.

For a language feature, root `AGENTS.md` requires a guide regression under the
matching `examples/guide/src/` topic module as a `test fn` with `assert` (one
assert per fact); keep `examples/guide/src/main.mb` small and returning
`Ok(42)`. Features requiring multiple modules or CLI setup should point to an
existing runnable example and explain the setup/current limits in guide
comments. Update the test count in `examples/guide/README.md`, run the guide
tests, and verify the documented source and standalone Wasm paths. This is a
repository requirement for language changes, not a request to modify examples
when only revising this document.

Start with the smallest relevant checks and expand based on touched
boundaries. From the repository root, common commands are:

```sh
cargo fmt --all -- --check
cargo test --offline -p memobits-syntax
cargo test --offline -p memobits-analysis
mb test --project examples/guide/project.toml
mb fmt --check --project examples/guide/project.toml
mb build --tests --project examples/guide/project.toml --output /tmp/guide-tests.wasm
mb test /tmp/guide-tests.wasm
```

Use the crate matching the change first; parser changes need syntax tests,
type/lowering changes need analysis tests, ownership changes need ownership
tests, backend/runtime changes need their boundary tests, and CLI command
changes need CLI integration tests. Then run the relevant end-to-end example
or `cargo test --offline --workspace` when the change crosses multiple crates
or CI requires the full suite. Run `mb run --project ...`, standalone
`mb run artifact.wasm`, and `mb exec artifact.wasm` only for the execution
paths relevant to the feature. `mb fmt --check` verifies Memobits formatting;
`cargo fmt --all -- --check` verifies Rust formatting. Do not substitute one
for the other or describe selected-crate testing as whole-workspace validation.

CI tiers and routing are documented in [`.github/CI.md`](../../.github/CI.md).
Inspect `.github/workflows/` and `.github/scripts/cli-smoke.sh` for the actual
workflow details when changing CI/build behavior. Full CI has Linux, Windows,
and macOS coverage and the full compiler/example gates; the guide's test
requirements are defined by `AGENTS.md`, not inferred from a passing local
subset.

### Current implementation versus architectural plans

[`docs/compiler/architecture-modernization/README.md`](../compiler/architecture-modernization/README.md)
is an execution plan, not evidence that its proposed architecture exists.
Its `progress.md` ledger and `core-and-collections.md` record sequencing,
current handoff, and constraints for that program. Read them for a compiler
modernization task together with the root `AGENTS.md`, current architecture,
accepted language decisions, and package-specific verification gates. The
plan explicitly distinguishes shipped behavior from future work; never teach
planned registries, optimization passes, layered libraries, or new host
features as current capabilities unless implementation and tests confirm
them. The current architecture guide remains the source map for shipped
boundaries.

## Maintenance and source map

This file is the single canonical agent-facing learning resource. **Whenever a task changes Memobits language behavior, compiler capability, runtime behavior, standard library API, host integration, or CLI workflow, review and update this masterclass in the same task.** Do not create a competing masterclass or split it into another reference. Required update steps:

1. Identify affected sections in this document.
2. Inspect implementation and relevant tests, not only roadmap text.
3. Update this existing file and affected maturity labels.
4. Update syntax, signatures, ownership/host constraints, examples and source map.
5. Revalidate affected code examples through the appropriate compiler/runtime/host.
6. Update metadata commit/revision and verification date.
7. Keep changes scoped; avoid unrelated rewrites.

The following references are for maintenance/traceability; an agent learning the language should not need to open them:

| Topic | Implementation/tests/examples to inspect |
|---|---|
| Grammar/parser and diagnostics | `crates/memobits-syntax/`, `crates/memobits-diagnostics/`, parser fixtures; `mb syntax`. |
| Project manifests/module discovery | `crates/memobits-project/`, `crates/memobits-resolve/`; project and resolver tests. |
| Types, generics, interfaces, intrinsics | `crates/memobits-analysis/`, `crates/memobits-core/src/intrinsics.rs`, `core::ops` registry/tests. |
| Ownership, loans, move errors | `crates/memobits-ownership/`; ownership integration tests and `examples/guide/src/ownership.mb`. |
| Typed IR and lowering | `crates/memobits-ir/`, `crates/memobits-analysis/src/lower.rs`; IR validation tests. |
| Wasm layout/backend | `crates/memobits-wasm/`; `docs/compiler/architecture.md` (backend reference), backend tests, artifact tests. |
| Core String/List/Box/numeric APIs | `crates/memobits-core/` intrinsic registry and codegen helpers; `docs/language/builtins-and-stdlib.md`; guide `text`, `collections`, `numbers`, `core_collections`. |
| Source collections | `libraries/collections/src/api.mb`, `libraries/collections/project.toml`, guide collection tests. |
| CLI, build/test/run/fmt/lock/LSP | `crates/memobits-cli/src/main.rs`, `project_commands.rs`, `execution.rs`, `testing.rs`, `formatting.rs`, `lsp.rs`; CLI integration tests and README. |
| Wasmi/Wasmtime and traps | `crates/memobits-runtime/`, `crates/memobits-cli/src/execution.rs`; runtime integration tests. |
| CLI host capabilities | `memobits-cli` host binding and `memobits-runtime` host modules; `examples/topics/host-capability/`, fixed-buffer example and host tests. |
| Dependencies and private ABI | `crates/memobits-project/`, `crates/memobits-package-abi/`, CLI artifacts/resolver; `docs/language/package-dependencies.md`; package examples/tests. |
| Entry ABI | `crates/memobits-entry-abi/`; CLI entry adapters and `RE009` tests. |
| Component boundary | `crates/memobits-cli/src/component.rs`, entry/package ABI metadata and tests; `docs/language/component-model-contract.md`; `examples/topics/component/`. |
| Tests and formatting rules | CLI `testing.rs`/`formatting.rs`; `examples/guide/README.md`, `docs/language/formatting.md`, guide topic test modules. |

Use `docs/language/rules.md` for the binding rules and `docs/language/feature-inventory.md` / `known-limits.md` as cross-checks, but verify changed behavior against current implementation and tests. Roadmap proposals are not shipped features.
