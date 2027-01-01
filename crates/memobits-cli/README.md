# mb

Use [source inspection](../../docs/development/inspection.md) for
`mb debug`, `mb profile` and `mb coverage` on import-free projects.
Use `mb deps --why NAME` to explain a dependency by package name or alias
without refreshing its lock.

The [native platform host](../../docs/agents/native-platform-host.md) runs persistent event applications with `mb platform`.

| Command | Default engine |
| --- | --- |
| `mb run` and `mb test` | Wasmi |
| `mb run FILE.wasm` or `mb-runtime run FILE.wasm` with Core | Wasmi |
| The same artifact commands with a Component | Wasmtime |

Both runners read the encoding from the file bytes. Use `--engine wasmtime`
for a Core module or source project. Use `--engine wasmi` to require Core.
Engine selection happens once. Traps and permission errors stop the run.
The light build can produce Components but cannot run them.
For local execution in that installation, use `mb build --core` and run
the resulting Core module. Install the default pair to run a Component.

Top-level `mb --help`, `mb -h` and `mb --version` run on the initial
thread. Compiler commands retain their dedicated stack for recursive work.

`mb --version` and `mb-runtime --version` report the tool version, native
target triple, installed profile, enabled engines and supported artifact,
package and provider versions. Append `--json` to either command to obtain
one JSON object without loading a project. The `profile` field is `default`
or `light` regardless of optimization level. The optional build-time
`MEMOBITS_REVISION` value supplies a 7–64 digit hexadecimal revision.
Missing or invalid values appear as `unknown` in text and `null` in JSON.

`mb doctor` reports the compiled profile and engines, a sibling `mb-runtime`,
key Web SDK files and a Python candidate on absolute PATH entries. Web builds
need Python 3.8 or later. The command reads file metadata without executing
the runner, Python or a guest. It does not verify versions, permissions or
SDK integrity. Compare the two `--version --json` reports separately.
The report exits 0 even when optional files are missing because `mb run`
can still execute Core. Invalid arguments or failure to locate the current
executable exit 1. Use `mb doctor --help` for CLI help.

## Measuring source builds

For development only, build with
`cargo build --locked --release -p memobits-cli --features compiler-metrics`.
Set `MEMOBITS_PHASES=1` on `mb build` to append exclusive phase measurements
to stderr. Each `mb-phase` row gives the phase name, elapsed nanoseconds,
allocation requests and requested bytes. The default build has no counting
allocator or timers. Use it for independent timing comparisons. See the
[paired probe](../../benchmarks/development/application-checks/README.md#compiler-phase-measurements)
for scope boundaries and exclusions.

## Starter projects

Create each starter in a separate directory. Run the remaining commands
from that project directory.

| Create | Validate | Build |
| --- | --- | --- |
| `mb init hello` | `mb check` and `mb test` | `mb build --core` |
| `mb init --lib library` | `mb check --lib` and `mb test` | `mb build --lib --core` |
| `mb init --web notebook` | `mb check` and `mb test` | `mb build --web --output ../site` |

From the parent directory of a CLI project, pass the manifest file, for
example `mb check --project hello/project.toml` or
`mb run --project hello/project.toml`. For a manifest-free Web project
pass the directory, as in `mb check --project notebook`.

The [Web starter](../memobits-runner/web/platform/build.md) requires the
matching SDK. Keep `share/memobits/web` beside a copied `mb`. Only the
original [checkout build](../memobits-runner/web/platform/build.md#source-checkout)
can fall back to the repository SDK. Check the Web SDK line of `mb doctor`.
Preview the new site with `mb serve ../site` on loopback.
Use a fresh destination outside the project. `mb web-descriptor FILE.wasm`
checks a published Core application and prints its browser descriptor.
The corresponding JSON locator must still be available.

Open the directory containing `policy.json` and `src/main.mb` as the
language server workspace. A physical manifest takes precedence and the Web
packager will reject it. Web discovery never grants a host permission.
Source unit tests on an implicit Web project must compile without imports.
From the parent directory, use `mb check --project notebook`,
`mb test --project notebook` or `mb coverage --project notebook`.
Use [browser integration tests](../../benchmarks/development/dispatch-desk/README.md)
for calls into the host. Native manifest
requirements continue to apply to all ordinary projects.
The editor checks Core record layouts and internal record call signatures
for well-typed programs. Full code emission, stack frames and export adapters
still require the appropriate check or build.

## Standalone execution

Build the standalone runner with `cargo build --locked -p memobits-runner`.
`mb-runtime run FILE.wasm` requires a
[versioned header](../../docs/language/artifact-header.md). Both runners accept
`--allow console`, `--allow all`, `--entry NAME`, `--exit-code` and fuel options.

`cargo run -p memobits-cli --bin mb -- project [--project PATH]` loads a
`project.toml` manifest and prints its metadata and deterministic module inventory.
The override is a manifest file, resolved relative to the current directory;
source paths are resolved relative to that manifest. The command validates the dependency graph and prepares isolated source packages. It never runs the application.

`cargo run -p memobits-cli --bin mb -- resolve [--project PATH] [--lib]`
resolves reachable local modules from the selected host entry by default, or from
the manifest's exports with `--lib`. It parses those modules and checks local
imports, visibility, and names. Unreachable source files are not parsed.
Successful output lists the reachable modules in sorted order. Source errors
include diagnostic codes and source locations; project errors use the PE codes
below. Resolution does not check further semantics, types or ownership, load external dependencies,
compile, or execute code.

`mb syntax FILE` parses one source file without semantic checking.
`mb --help` documents the supported interface. `mb check [--project PATH] [--lib]`
checks resolution, types, lowering, IR and Core layout without publishing an artifact. Run `mb build` to check Component packaging. The existing `memobits` binary is unchanged.

Errors use the shared diagnostics renderer with these stable project codes:

| Code | Meaning |
| --- | --- |
| PE001 | Project filesystem I/O failure, including a missing manifest/source root |
| PE002 | TOML deserialization failure, including unknown or missing fields |
| PE003 | Manifest validation or module discovery validation failure |
| PE004 | Invalid command-line usage |
| PE005 | Unused (formerly the unsupported check command) |
| PE006 | Unsupported build target or export |
| PE007 | Invalid host memory setting, such as a `stack_size` out of range or not a multiple of 16 |
| PE008 | `mb fmt` self-check failure: the formatter could not format a file safely and left it unchanged |

The `MW` prefix is reserved for non-failing warnings, which render as
`warning[MWnnn]: message` with the same file, line, column and caret layout as
errors. The channel is wired through the parser, resolver and every source
command (warnings print to stderr as soon as the source is parsed, before any
error, and never change the exit status or suppress an error), but no warning
is currently emitted: MW001 to MW003 and the old type spellings they covered
were removed, and a removed spelling is now an error. Removed spellings fail
with TE001 and name the replacement: `Option<T>` becomes `T?`, `Result<T, E>`
becomes `T ! E`, `Attempt<T, E>` becomes `T ?! E`, `Bool` becomes `bool`,
`Char` becomes `char` and `Array<T, N>` becomes `array<T, N>`. `Bytes` no longer
exists and is an ordinary unknown type; use `array<u8, N>`. A unit test in
`memobits-syntax` keeps the channel itself covered. Running a prebuilt `.wasm`
artifact has no source and prints no warnings.

By default successful commands exit 0. Failures exit 1 and report on stderr.
Tests launch the real `mb` executable with isolated temporary directories and
require no network access: `cargo test --offline -p memobits-cli`.

`mb analyze FILE` parses and checks standalone types and loop control. It does
not perform ownership checking; standalone imports require project resolution.
Structs, enums, aliases, arrays, matches, and supported references are covered
within the implemented subset.

`mb ownership FILE` checks supported typed IR moves and loans for one source
file. `mb analyze-project` and `mb ownership-project` apply the corresponding
checks across reachable local modules after project resolution. These commands
report successful completion of their implemented subset, not a proof of safety
for every possible language feature.
The ownership commands check owned `String` transfers and internal loans.

Use `mb size FILE.wasm` for an exact byte breakdown of a Core module or
Component, including embedded modules, data, function bodies and metadata.
Add `--json` for machine-readable totals. `mb build --function-names` adds
a standard name section for private functions and runtime helpers. See the
[size report](../../docs/development/size.md) for limits and examples.

Use `mb build --optimize` to select transformations automatically on checked
IR. Eligible rewrites must exceed a [static cost threshold](../../docs/compiler/optimization-planner.md#cost-model).
Add `--explain-optimizations` for site counts, estimated savings, costs and
decisions on stderr. An exact disk hit
reports that no rules ran. Automatic selection cannot be combined with
individual passes or `--tests`. It leaves the unoptimized input available
for semantic caching. See the [planner](../../docs/compiler/optimization-planner.md)
for budgets and exclusions. The default remains unchanged.

Use `mb build --profile-generate PATH` to execute an import-free application
once under Wasmi limits and create a new profile without publishing Wasm.
Run `mb build --profile-report PATH` on the same revision to inspect a JSON
array under `functions`, ranked by call count (descending), then function
index. Each entry includes the package, module segments, name, source ID
and half-open UTF-8 byte range. The decimal string `calls` preserves the
full counter in JavaScript. This report checks the source and profile
without running the guest or writing build outputs. Counts measure visits,
not milliseconds or allocation sizes.
Use `mb build --optimize --profile-use PATH` on the same project revision.
The [training guide](../../docs/compiler/profile-guided-optimization.md)
covers limits, cost weights and a runnable example. The profile is optional.

Experimental build flags select [IR passes](../../docs/compiler/typed-ir.md).
`--fold-constants` evaluates safe operations on integer literals of the same type.
`--dead-code` prunes constant branches and chains of unused total computations in scalar
functions. `--inline-comparisons` replaces direct calls to small `i32`
comparison helpers in loops. `--fixed-indices` omits bounds checks only
for verified in-range fixed-array literals. `--return-copies` forwards a
single-use scalar local read into a return. Passes run in that order
regardless of flag order. All default to off and are unavailable with
`--tests`. Dependency builds omit the flags. Optimized code can consume
a different amount of fuel.

`mb build [--project PATH] [--lib] [--core] [--output PATH] [--cache-dir DIR]` emits a
Component by default, plus [WIT and JSON](../../docs/language/artifact-header.md#generated-wit).
Default outputs live under `target/<host>/`. The application uses
`<name>.component.wasm` and the library uses `<name>.lib.component.wasm`.
Use `--core` for `<name>.wasm` or `--lib --core` for a binary package
dependency at `<name>.lib.wasm`. Both Core modes include JSON.
`--host core` selects the freestanding profile independently of the format.
For an import-free library with private collection owners, use
`mb build --lib --core --session --project benchmarks/port-session/project.toml --output target/port.wasm`.
This emits an [instance-local session](../memobits-runner/web/state-session.md#private-collection-owners)
instead of a linkable package. Choose a separate output path when keeping
both forms. The flag only applies to Core library builds.

For repeated builds, append `--cache-dir DIR` to reserve
`DIR/memobits-v1.bodies` for one generation of syntax, compiled functions
and their built artifact. A new CLI process reads the current sources and
can [reuse their parses](../../docs/development/syntax-reuse.md). An exact
hit reuses a previously checked build after resolving sources and expanding
resources. It reads the header, syntax section, artifact and relevant
checksums. The CLI releases resolved trees before staging the output.
Hits and fresh builds validate existing destinations. For a self-contained
artifact with identical Wasm and matching generated companions, the CLI
preserves the files and their modification times. Missing generated files
are restored. Unrecognized companions still block replacement. An unrelated WIT file
beside a Core module stays untouched on another Core build. Publication
stages external dependencies from the loaded graph
without copying their Wasm buffers. Edited builds skip the artifact and can reuse matching checked
IR and Wasm bodies across processes. Switching between Core and
Component or changing `--strip`, `--optimize` or `--function-names` invalidates
the cached executable. Switching `--split-debug` alone can reuse the same
unstripped cache entry because splitting happens at publication.
The compiler can still reuse eligible bodies from before those passes.
The application or library target remains part of the semantic key.
The compiler validates the rebuilt program and checks ownership. Changed declarations,
source locations or generated registrations may require broader analysis.
The body cache tracks the selected [heap and interpolation helpers](../../docs/compiler/runtime-helpers.md)
and their individual function indices. A changed helper index invalidates
the shared generation, including otherwise unchanged bodies.

Even an exact hit validates the current dependency exports, applicable
lock and resources. The [source loader](../../docs/development/syntax-reuse.md#source-loading)
shares declaration visibility across exports and aliases during one graph
load, even without a cache. With `--cache-dir` an identical full text digest
also permits reuse between builds. If an earlier file changes a module's
source ID, the resolver rebinds the raw tree's spans to the current ID
before resolving names. The `Source IDs reassigned` count is a subset of
tree hits. It compares each use with the original encoded ID, which may
survive several builds. Isolated source builds still compile the separate
libraries and check the resulting interfaces.

Keep the build cache file disjoint from the output, locator, WIT and
dependency directory. The CLI rejects overlaps before lookup, including
aliases through existing parent directories. For ambiguous ASCII case-only
aliases it can create and remove an exclusive temporary file to test the
volume's case behavior. A failed probe rejects the ambiguous destination.
Use a private trusted directory per project and configuration. Anyone who can
write it can supply executable code. Never import it from untrusted
checkouts or build archives. The checksum detects accidental damage only.
A missing, oversized (over 64 MiB) or incompatible file causes a cold build.
Corruption invalidates the affected section. Within the file limit, up to
2 MiB can hold export indexes and 6 MiB can hold raw trees for up to
4,096 distinct texts. The CLI sizes the syntax section before appending
the encoded trees directly to the generation. If only the export indexes
fit, it keeps those and omits the tree section. Protect this directory
like source code. Parsed literals and names can be present. Up to 8 MiB
can hold checked functions. With
`--optimize`, up to another 8 MiB of payload can hold compiler-specific
function-level optimization evidence. Use
`--explain-optimizations` to see rule hits and misses after an edit. File access errors and non-regular entries are errors.
Builds report reused export indexes and module trees, exact hits, checked
body reuse and Wasm counts on stderr. The option excludes
`--tests`. Other commands never consult it. See the [invalidation rules and
measurements](../memobits-compiler/README.md#wasm-body-cache).


Test builds always emit Core. The `--tests` flag takes no format option.

The implemented subset includes primitives, fixed arrays, structs, enums, internal calls, and internal
primitive/aggregate references. `List<T>` (after `use alloc::List;`) holds any
admitted element type (primitives of every width, `bool`, `char`, `string`,
structs, tuples, enums and arrays). Nested lists (`List<List<T>>`) work:
`outer.push(inner)` moves a List in, `outer[i]` is a List place (`outer[i][j]`
reads, `outer[i].push(x)`, `.pop()`, `.clear()`, `.len()`, `.get()`,
`.borrow()` / `.share()`, `replace`, `swap` and `outer[i] = v` all work through
the element place), `outer.pop()` moves an inner List out, and the outer List
releases every inner List exactly once. Lists also compose with the other
aggregates (F2): `array<List<T>, N>`, List fields of structs, records and tuples,
and `Some(list)`, `Ok(list)` or a user variant with a List payload; `s.l`, `t.0` and
`a[i]` are List places for every List method, `replace` and `swap`, and a call that
returns a List works in every value position (tail, `return`, argument, element,
field, receiver). Moving a List out of a field or element stays TE022.
An `if`/`match` expression may produce a `string`, List or String-owning
aggregate anywhere a value is accepted (binding, argument, assignment, tail
result): each branch moves its value into one hidden destination before the
join, and the unchosen branch's inputs are released with their own scopes. A
struct literal may be a function's tail expression. A branch that cannot fall
through (`return`, `break`, `continue`) joins with the other branch's type.
`try expr else [name] { handler }` unwraps a `T ! E` or `T?` (the `!` layer of
`T ?! E`): the handler yields the success type or exits, and an `Err` payload
binds as an owned `name`. `target = try expr;` leaves the target unchanged on a
failure and `try expr;` discards one; `try` without `else` anywhere else is
SE002, a non-fallible operand is TE029, a name on a `T?` is TE030, and a
handler of the wrong type is TE013.
`loop i in a..b` (half-open) and `loop i in a..=b` (inclusive) iterate an integer
range: the bounds share one integer type (an untyped literal takes the other
bound's type, otherwise `i32`; a mismatch is TE002, a non-integer bound TE017),
are evaluated once, left to right, before the first iteration, and `i` is
immutable. An empty range runs zero times; `..=` ending at the type's maximum
terminates without overflow. Optionally append `step n`, then `reversed`.
The step is evaluated once after the bounds and must be positive and of the
same type. `1..9 step 3 reversed` visits 7, 4, 1. Ranges can also be stored,
passed and returned as `Range<T>` or `RangeInclusive<T>`. Iteration snapshots
their `start` and `end` fields. The modifiers belong to the loop header.
A string literal may interpolate identifiers: `"x = {x}"` reads the in-scope
local or parameter `x` without moving it (a `string` is borrowed, a number,
`bool` or `char` is copied, and the usual loan rules apply: BE005 while it is
exclusively shared, BE001 after a move). `{{` and `}}` write literal braces;
a lone `}`, an unterminated or empty `{` and anything but one identifier plus
an optional supported width specifier inside the braces (expressions, field
access and calls) is SE001. `{name:WIDTH}` right-aligns with spaces;
`{name:<WIDTH}`, `{name:>WIDTH}` and `{name:^WIDTH}` select left, right and
center alignment. `{name:0WIDTH}` right-aligns with ASCII zero padding. Widths
are UTF-8 bytes from 1 through 1024; content already at least that wide is
unchanged.
Integers of every width format in decimal (`-` for negatives, exact at the
64-bit extremes), `bool` as `true`/`false`, `char` as its UTF-8 bytes and
`string` as its bytes; floats print Rust's `Display` text (shortest round-trip digits,
no exponent, `3` for 3.0, `-0`, `NaN`, `inf`, `-inf`; the formatter is in the
artifact only when a float placeholder is reachable) and every other
type TE017 "cannot interpolate a value of type". An interpolating literal is an
owned heap `string` built with one length pass and one allocation, valid in
any position that accepts a String value. Under `[host.cli] allocator = "fixed"` it uses
the fixed pool. A literal without placeholders stays a static literal.
Module constants: `const NAME: T = expr;` and `pub const NAME: T = expr;` at module
level. `T` is required (SE002 without it) and must be an integer type, `f32`, `f64`,
`bool`, `char`, `string` or a supported constant array. For integer and boolean
formulas, use [constant functions](../../docs/language/rules.md#constant-functions).
LE006 covers depth, array size and evaluation work limits. The value is computed at compile time from
literals, other constants (same or imported modules, any order) and the built-in
operators (arithmetic, casts, bit and shift operators on every integer width, comparisons, `&&`,
`||`, `!`, unary `-`; string constants are a literal or another string constant)
with the checked semantics of other static expressions: LE001 overflow, LE002 zero
divisor, LE003 shift count at or above the width, TE008 literal does not fit, TE002 initializer type is not
the declared type, TE007 operand types. LE004 is a cycle and names it
(`constant cycle: A -> B -> A`; constants of different modules are shown as
`module::NAME`). LE005 is a non-constant initializer (an ordinary call, a function or type
name, a block, `if`, `match` or string interpolation). Errors are
reported even for a constant nothing uses. Every use is replaced by the value (no
storage, so string constants are static literals and work under `allocator = "fixed"`);
uses are checked like a typed literal, so `let x: u32 = SMALL_U8` is TE002 and
`TOP + 1` with `TOP: u8 = 255` is LE001. A `u32` constant can be an array length
(`array<u8, SIZE>`), a nominal const argument (`Lane<SIZE>`) or a repeat count
(`[0; SIZE]`); any other type is TE017. `{NAME}` in a string literal folds to text
(a float constant prints Rust's `Display` text, and an interpolation of only constants
is a static literal, including supported width padding). Constants are private unless `pub`, imported with
`use m::NAME;` or named `m::NAME` (ME007 private, ME006 missing, ME008 when used as a
type, ME009 as an entry or export), and share the value namespace with functions
and types (ME005). A local name shadows a constant in expressions; assigning to one is TE004. In a
`match` arm a bare name or `m::NAME` that is a visible constant is a constant
pattern (see below); a repeat count may be any constant name (`[0; width]`).
Patterns (G7): `match` accepts integer, bool, char and string literals (negative
integers too) at any depth, constants as patterns, `p | q` alternatives and
`pattern if condition => body` guards. A scrutinee may also be an integer, float, bool,
char or string value (compared in place, never moved; floats take only `_`/a binding),
where a lone binding arm (`n => ...`, a read-only reference for strings) is allowed. A
literal must have the scrutinee's type (TE030: mismatch, out of range such as `300` for
`u8` or `-1` for unsigned, float literal SE002). Literal domains are infinite except
bool, so `1 => ..., 2 => ...` needs a `_` or binding arm (TE031 "add a `_` arm"); `true`
and `false` cover bool, and the message names a missing `false`. Constants of `f32`/`f64`
are TE017 as patterns; a variant of the matched enum wins over a constant of the same
name. Every `|` alternative binds the same names with the same types (TE030). A guard is
a `bool` (TE002) over its arm's bindings; guarded arms do not count toward exhaustiveness
(TE031 says so) but are still checked for reachability (TE032). In an owned match the
guard only reads the bindings (primitives copied, strings and other values through
read-only references) and the payload moves into the arm after the guard holds; when it
fails nothing was consumed and matching goes on. Since F2 a guard may also bind an
aggregate that owns Strings or parts of a String-owning tuple inside an enum payload, a
literal may test inside such a tuple, and a literal pattern may test the `Ok` payload of
a `string ! E`.
Complement and `Self` (G8): `~x` is the bitwise complement of an integer at its own
width (Rust's `!x`; `~0u8` is 255, `~(-128i8)` is 127), a prefix operator with the
precedence of unary `-` and `!`. Floats, `bool` and nominal types are TE007 (`~` is
primitive-only, there is no `Not` interface); an untyped literal operand with no type
context is `u32` like the other bitwise operators; `const` items and static folds use the
same integer module as the runtime lowering. Inside an `extend` block (inherent, trailing
or `extend T of Interface`) `Self` names the extended type with its generic and const
arguments: it works in parameter and result types, `let` annotations, `Self { .. }`
literals and destructuring and `Self::Variant` paths (expressions and patterns). An interface constant may
declare `const Min: Self;`. Interface method signatures still reject `Self`.
A receiver-free `construct` enables `Type(...)` and `Self(...)`. For
`T()` through a generic bound, see [Construct](../../docs/language/builtins-and-stdlib.md#generic-construction).

Generics (H3): a generic function takes any number of type parameters and `const N: u32`
parameters and bounds `where T: A + B, U: C` (one evidence per bound, selected at the call
or forwarded by the enclosing generic function; a call can select a method with
`cart.Subtotal::total()` or `cart.total() of Subtotal`). Every argument is inferred from the call arguments and the expected result;
parameter and result types may use `array<T, N>`, `List<T>`, `T?`, `T ! E`, tuples,
nominal generics and function types, with `borrow`/`share` access. `T::Name` is an
associated type of `T`'s bounds (`T::Interface::Name` when several bounds define `Name`).
A call that leaves a parameter unfixed is TE002; missing, ambiguous or per-bound evidence
and the 256-specialization cap are TE007. F4 adds: a const parameter in scope is a `u32` value (arithmetic, comparisons, casts,
`0..N`, `[x; N]`, interpolation, closures; per specialization); an inherent method may
declare its own type and const parameters (`fn map<U>(self, f: fn(T) -> U)`, inferred like a
function's and specialized on both lists); generic interface methods use the same method
parameters and bounds as inherent methods; `callee<T, 4>(...)` supplies explicit type and
const arguments; and `type Pair<T> where T: Add { .. }` checks bounds at every instantiation
(TE007 naming the bound) and gives the type's methods the selected evidence. `where` bounds
may name associated projections, including nested projections such as `T::Outer::Output`.
`Box<T>` (H4): Core provides a single-owner heap box in either allocation mode; `use alloc::Box;` remains accepted for compatibility. `Box(value)` moves a value in,
`unbox(b)` consumes the box and moves the value out. Field access, indexing, method calls
and `match` see through a box (`b.x`, `b.x = v`, `b[i]`, `b.m()`, `match b { .. }`). In-place
matches lend nested values through the box; consuming matches can unbox nested patterns and
move their payloads, with a failed guard leaving the box available to a later arm. `.borrow()`
of a box passed to
a parameter of the content type lends the content, and `replace`/`swap` work on places
inside boxes. A type may contain itself only through a box (also inside `T?` or `List`);
direct recursion stays TE026. The box and everything it owns are released exactly once on
every path; a box is one pointer word to a heap block holding the value (H4b), and
releasing a recursive structure is iterative (a million-node list drops without growing
the call stack; building one with recursive user code is still bounded by the stack).
Built-in String/List methods (`len`, `get`, `contains`, `index_of`, `push`, `pop`,
`clear`, `byte_at`, ...) act on the value inside a named box (writes need a `var` box or
a `share` parameter); `push_str`/`try_push_str`/`concat` do not, and `Box` has no `[prelude]` mapping.
See [recursive release](../../docs/compiler/architecture.md#recursive-owner-release) and the [tree example](../../examples/apps/tree/README.md).
Owned closures (H5): an anonymous function with captures written where an owned `fn(...)`
value is expected (function result, annotated `let`/`var`, struct field, enum payload,
tuple/array/List element, `T?`, owned argument) captures by move into a heap environment
owned by the value (`fn make_adder(n: i32) -> fn(i32) -> i32 { fn(x) => x + n }`);
primitives are copied, a String/List/Box/struct moves (the variable is BE001 afterwards),
a `borrow`/`share` parameter or a second-class closure cannot be captured (TE017).
With `[host.cli] allocator = "fixed"`, the environment uses
the fixed pool. The value owns its environment: moving,
storing, returning, `replace` and scope end release it once; copying a closure with an
environment is rejected (BE001; `List::get`/a field read are TE022: call in place with
`xs[i](x)`). Every function value (H5b) is a move-only owner with a nullable environment,
whatever else the program has: `let g := f;` moves `f`, a function name or a
non-capturing literal is a fresh value at each mention, and calling or lending to a
`borrow fn`/`share fn` parameter never moves. A closure that mutates its environment is a
`var fn(...)` value (`fn make() -> var fn() -> i32 { var c := 0; fn() -> i32 { c += 1; c } }`),
accepted only in `var fn` positions (TE017 with a note otherwise) and called through a
mutable place (`var` binding or parameter, `share fn` parameter, field or element of a
mutable owner, temporary; TE004 otherwise, at compile time). `fn` converts to `var fn`, not
the reverse; `var fn` lends only to `share fn`. See `docs/language/rules.md` (functions and closures).
Function values (H1): `fn(T1, borrow T2) -> R` is a type (`fn(i32)` has a Unit result),
usable in parameters, results, locals, struct, tuple and record fields, array and List
elements, enum payloads and `T?` (write `(fn(i32) -> i32)?`). A top-level function
(local, imported or `extern`) named without a call is a value; a generic function is a
value only where an expected function type fixes its type argument; a `test fn` is never
a value. Anonymous functions are `fn(x: i32) -> i32 => expr`, `fn(x: i32) -> i32 { .. }`
and `fn(x) => expr` (types from the expected function type); one that names a local of
its enclosing function is a closure (H2, below); constants, top-level functions and
imports are not captures. Named functions,
`extend` methods and `test fn`s may use `=> expr` bodies. Calls go through a local,
parameter, function-valued field (a method of the same name wins), element or result,
`f(x)`, `s.callback(x)`, `xs[i](x)`, `make()(x)`, and pass arguments by the target's
access modes. A function value is a table slot plus an environment word inside an owning wrapper (H5b:
move-only, no heap without captures, works with `allocator = "fixed"`), called with
`call_indirect` through a function table (a bad slot traps with reason 13); it has no
equality and cannot be exported or returned by `main` (LE900).
Closures (H2): `borrow fn(..)` / `share fn(..)` parameters (also inside function types)
take any function value, written bare (no `.borrow()`). An anonymous function captures
the enclosing locals it uses: read-only use borrows, mutation (assignment, compound
assignment, `push`, `push_str`, a share call, ...) shares (the variable must be `var` or
a share parameter; TE004 otherwise). `=> total += x` is a valid body (a Unit assignment).
A capturing closure is second-class (TE017 "second-class"): only a direct argument of a
`borrow fn`/`share fn` parameter, or an immutable `let` that is only called or passed on
(no return, storage, move, copy or `var`; an owned `fn` parameter rejects it). Passing a
mutating closure, or a `share fn` parameter, to a `borrow fn` parameter is TE017. A live
closure holds borrow/share loans on its captures (BE005 on conflicting access, free after
its last use). Environment: addresses of the captured places in the creator's frame, in
the high word of the function value; every indirect call passes it as a trailing hidden
i32 and table entries are thunks (no heap, `allocator = "fixed"` works). List parameters and
results are allowed in function types with direct-call rules.
Follow-ups (F1): the non-receiver arguments of inherent, interface-selected (`of I`)
and generic nominal methods follow the function-argument rules (owned structs, tuples,
records, arrays, enums, Lists and Strings move in with staged temporaries; `.borrow()` /
`.share()` pass loans; receiver rules are unchanged). A heap `string` or String-owning
aggregate returned by a call can be used directly as a function tail or `return`
operand, a `push` argument, an element, a payload (`Some(g())`), a `push_str` suffix or
an owned argument: the result is staged in a hidden owner released exactly once.
Integer literals accept `0x`/`0X` hexadecimal, `0b` binary and `0o` octal digits, and `_`
separates digits of any integer or float literal (not first, last or after a prefix;
`__` is fine); they are range checked like decimal literals, also in `const` items and
literal patterns. Integer suffixes include `0xFFu8`. On decimal literals,
`1.5f` and `1.5f32` have the same type and value. A misplaced `Self` is reported once (SE002).
Contextual empty `[]` and non-empty `[a, b, c]` literals build a List (elements
run once in written order and move in). `items[i]` is a bounds-checked element
place: primitives are copied, other elements are used in place (borrow/share
receiver or argument, in-place `match`, projections); moving one out is TE022 (use `replace`, `swap` or `pop`); an owning
element is overwritten with `items[i] = v` (the old value is released once),
`replace(items[i], v)` (returns the old value) or `swap(a, b)`; a live element
loan blocks `push`,
`pop`, `clear`, moves and reassignment (BE005). `.get(i)` is primitive-only
(TE022 points to `items[i]` otherwise), `.contains`/`.index_of` need primitive
elements (TE017 otherwise), `.pop()` moves an owner out, and `loop x in items`
binds copies of primitive elements and read-only loans of other elements (the
same holds for `loop x in array` over non-copyable array elements). The
List releases every owned element exactly once on `clear`, reassignment, drop
and scope exit. A List supports local moves, and non-consuming `.len()` and `.capacity()`. Mutable Lists also provide `.reserve(additional)` to ensure capacity without changing length, and `.shrink()` to release unused capacity (an empty List returns to capacity zero).
`.push(value)` appends through a whole mutable local. Empty construction
allocates no heap block. `.get(index)` copies an element into `T?`
and returns `None` when the `u32` index is outside the List. Direct internal
`borrow List<T>` parameters accept explicit read-only borrows and support
`.len()` and `.get()`. Direct `share List<T>` parameters and stored `var`
share handles support the same mutations as whole mutable locals.
`.pop()` returns the last element as `Some(value)` or `None` if empty.
`.clear()` sets the length to zero and returns unit. Both retain backing storage. An internal owned List
parameter takes a whole local by move or a fresh literal, block, branch or
call result. This includes a result from a function value. An owned Box
also transfers as a whole. The caller evaluates arguments left to right
and releases earlier temporaries if a later argument returns early. The
callee owns them once invoked.

Whole-owner assignment to a mutable local or owned parameter stages the
right side before replacing the previous live owner. A moved variable
can be initialized again. Assignment through a mutable share handle
updates the original place. A live overlapping loan is BE005.
A `share fn` parameter can replace the caller's function cell when that cell is mutable;
passing an immutable function owner is rejected with TE004.
A String-owning struct, record, tuple or array temporary (a literal
or a direct call result) can be passed straight to an owned parameter: it is
staged in a hidden local, so the callee receives a named owner and an early
exit from a later argument releases it. `replace(place, value)` accepts an `if`
or `match` expression of owners as `value`: each branch moves its value into the
replacement slot. A struct literal may mix a String field with owner and
owner-array fields. A type derived from `Error` may contain supported public primitive and String
fields, recursive Lists, nested records, fixed arrays, and supported enum
fields; unsupported or private field shapes are rejected (LE900). A BE005 overlap
reported for `swap(a, b)` can still result from overlapping places or a separate
live loan. Two dynamic indices into the same array or List are supported; equal
runtime indices are a no-op.
A direct share parameter or a stored `var` share handle can also replace
the owner's List. A standalone direct internal call statement releases its
unused List result. Use `make_list().len()` or `make_list().get(index)` to
read a direct internal List result. The receiver runs once before the index,
which also runs once. The temporary is released after the read or on a
normal early exit from the index. A direct internal `borrow List<T>` parameter
also accepts `make_list().borrow()` when the factory is a direct internal call.
Arguments run left to right, and the caller releases the temporary after the
call or on a normal early exit from a later argument. Storing that borrow,
sharing a temporary and other temporary uses remain gated; List indexing is
supported for named List places. External List signatures follow the bounded
package and Component contracts. Ordinary UTF-8 `String` literals execute
with owned transfers and internal references. Use `.len()` for the UTF-8
byte length, `.is_char_boundary(offset)` to test a byte offset, and
`.byte_at(index)` to read a raw byte as `u8?`. Use `.scalar_at(index)`
to decode a Unicode scalar at a byte offset as `u32?`.
`bytes.validate_utf8(length)` borrows a fixed `array<u8, N>` prefix and returns
a scalar count or a typed error with a byte offset.
`bytes.view_str(start, end)` validates a range and borrows it as a `string`
without copying (it also works with `[host.cli] allocator = "fixed"`).
Use `bytes.view_str_checked(start, end, validation.share())` to write status
and a range-relative error offset into a mutable `Utf8Error` record. Success
sets code 0 and offset `None`; invalid bounds set code 1 and offset `None`.
`bytes.to_utf8_string(length)` validates the same prefix and copies it
into an owned String on success. Its Result uses the immediate consuming
match rules for heap Strings. See the
[UTF-8 validator](../../examples/apps/utf8-validator/README.md).
`let joined := left.concat(right);` borrows its inputs and allocates owned
text for that binding. A fresh concatenation can also initialize an
owned record field, tuple slot, array or List element, Box or enum payload.
See [the dispatch example](tests/fixtures/owner_composition/dispatch.mb). A whole mutable String local can be replaced. The RHS runs
before the previous allocation is released. A direct internal call can take multiple owned
String arguments, evaluated left to right. Scope exit releases it from the binding that
still owns it. An internal function can return an owning local when the
direct call initializes or replaces a whole caller local. Standalone concat
and direct call statements release discarded results. The four read-only
methods above can also read an immediate concat or direct call result.
An explicit `.borrow()` on either result can supply a `borrow String`
argument to a direct internal call. The owner is released after the call
or on an earlier normal exit during argument evaluation. Owned String
parameters can receive those results directly. The callee takes ownership
when invoked. A direct `share String` parameter can replace a mutable
caller local passed as `text.share()`. The caller owns the replacement.
The replacement can be the owned result of an internal function call; a
direct share parameter can also be forwarded to another internal function.
`text.push_str(suffix)` borrows a String suffix, appends it to a mutable
whole local or direct `share String` parameter, and returns unit. It uses
checked capacity growth and reuses available capacity.
`text.try_push_str(suffix)` takes the same exclusive receiver and borrowed
suffix. It returns true on success and false on overflow or allocation
refusal, preserving the old text on failure. Neither operation permits
overlap between the receiver and the suffix.
An application can return owned text directly. For example,
`pub fn main() -> string { "世界" }` prints `Result: String("世界")`.
This applies to Wasmi and Wasmtime. Some nested heap uses and share aliases
remain gated. An internal
`String ! E` can return a static String to a consuming match.
A heap-backed `Ok` is an ordinary owner (F2): it can be matched, bound, passed,
returned, forwarded, stored in a field, element or tuple, and `try`-ed; an unused
success owner is released with the Result.
A plain local struct can contain String fields alongside primitive fields.
A new local struct can initialize a String field with a literal, a named
heap String move, direct concat, or a direct internal String-returning call.
The whole struct can move into another new local, whose scope exit releases
any owned String allocations. Direct internal calls can take a read-only
borrow of a named struct owner and read its fields. The caller retains
cleanup. String fields support borrowed reads and
replacement on a mutable local using a named owned String, a literal, a
direct concat, or a direct internal String-returning call. See the
[local struct example](../../examples/guide/src/ownership.mb)
and its [Wasm limits](../../docs/compiler/architecture.md#owner-cleanup).

Application builds export the manifest entry as `main`. A zero-argument
application entry supports primitive `T?`, scalar options through thirty-two
levels, and `T ! E` / `T ?! E` with primitive success payloads, Unit success,
and supported root or derived Error records. The private adapter uses the
`memobits.entry` custom section. Library builds preserve manifest export aliases
and support scalar signatures, primitive options and outcomes with owned scalar
parameters, and the borrowed String Option result shapes described by the
[Component contract](../../docs/language/component-model-contract.md) and
[package dependency contract](../../docs/language/package-dependencies.md).
Choose [dependency memory](../../docs/language/package-dependencies.md#dependency-memory)
per alias. The [v12 package interface](../../docs/language/package-dependencies.md#calls-across-isolated-memories)
supports owned transfers and specific borrowed string results on Core.
Component exports additionally support direct strings, lists, records,
enums and arrays within the contract's limits, with up to 16 flattened
canonical parameters. The CLI runner commands `run` and `test` invoke
zero-argument exports; `run` also invokes Components with Wasmtime.

### Guest exit status

Use `mb run --exit-code`, `mb run --engine wasmtime FILE.wasm --exit-code` or
`mb-runtime run FILE.wasm --exit-code` to suppress the development
`Result:` line and preserve guest output. Source and artifact runs
interpret the same runtime value. Unit exits 0. A raw Wasm i32 or i64
slot in 0..=255 supplies its numeric status. This includes narrower
values lowered to those slots. An outcome accepts unit or an integer
inside `Ok`. An `Err` returns its code in 1..=255, otherwise 1.
An unsupported result shape or out-of-range success reports an error
after execution. This does not undo guest output. Traps and runner
failures keep their diagnostics and status 1.

### HTTP

For `host::cli::http`, an [embedding application](../memobits-runner/README.md#http-adapters)
supplies destinations and a transport. The separate
[event host](../memobits-runner/platform/README.md) provides scoped HTTP(S)
through custom wire imports with `mb platform FILE.wasm --policy POLICY.json`. `--allow all` does not grant
network access. Use the in-memory router tests without a network connection.

```sh
mb test --project crates/memobits-cli/tests/fixtures/http_router/project.toml
```

### Embedded applications

Use the [Rust SDK](../memobits-runner/README.md) to register `host::cli::custom`
callbacks. The CLI can build these modules. The ordinary `mb run` command
denies the optional custom service and rejects required custom access.

### Clocks and randomness

Add `wall`, `monotonic` or `random` to the single `--allow` list to grant
each requested service independently. `--allow all` includes these services.
Run the [guide](../../examples/guide/src/host_services.mb) from the repository root.

```sh
mb test --project examples/guide/project.toml --allow wall,monotonic,random host_services
```

### File grants

Use `--allow-read NAME=PATH` and `--allow-write NAME=PATH` on native
`run` and `test` commands. Repeat each flag for distinct names.
The runner resolves UTF-8 paths from its working directory. Choose trusted
parent directories and keep them stable during execution. Names match
`[A-Za-z0-9_][A-Za-z0-9_.-]{0,127}` and are case-sensitive. The guest
cannot enumerate the directory or submit a path. Even `--allow all` needs
explicit file mappings.

With `fs_write`, use `--allow-delete NAME=PATH` to allow one deletion
attempt. For `fs::move("old", "new")` or `fs::rename("old", "new")`, pass
`--allow-move old=before.txt --allow-write new=after.txt`. Both operations
transfer a regular file on the same filesystem. The destination must be
absent. Each attempt consumes both matched grants. Windows uses a hard link
and then removes the source. If removal fails both names can remain.
File operations return 1 on success and 0 for missing names or failed
operations. Read snapshots never change.

Each direction allows up to 64 names and 1 MiB in total per snapshot.
Input must be regular UTF-8 files. Missing files, leaf symlinks and excess
input stop startup. Each output allows one creation attempt. Existing
files and symlinks are never replaced. A failed write may leave a partial
new file. An over-budget request creates nothing and leaves its grant
available. See [named files](../../docs/language/builtins-and-stdlib.md#named-files).

From the repository root, check guest path rejection without creating a file.

```sh
mb test --project examples/guide/project.toml --allow-read source=README.md --allow-write report=report.txt host_services
```

### Process inputs

For `mb run`, `mb test` and the standalone runner, put options
before `--`. Each token after it is data, including flags and empty strings.
Use one `--allow` list such as `--allow console,args`. Passing tokens alone
grants nothing. With no separator the argument list is empty.

Repeat `--allow-env NAME` for distinct names matching `[A-Za-z_][A-Za-z0-9_]*`.
Even `--allow all` leaves environment access disabled until a name is given.
The runner reads selected names once when the target requests `env`.
Guest lookups use the exact spelling supplied on the command line.

The [launch boundary test](tests/launch_boundaries.rs) runs the same artifact
on both native engines. Neither an environment alias nor `--allow all` grants
file access. A missing granted file fails before entry. A valid snapshot under
a different name leaves the requested name absent.

Use `--allow-cwd WORKDIR` to expose the runner's current directory as
`env::get("WORKDIR")`. The alias must be a portable name distinct from all
`--allow-env` names. Only one directory alias is allowed. The path is
captured once when `env` is requested, must be UTF-8 and may contain at most
32768 bytes. This grant does not permit file access or change the process
directory. `--allow all` does not grant it.

From the repository root, exercise [both services](../../examples/guide/src/host_services.mb)
with `mb test --project examples/guide/project.toml --allow args --allow-env MB_DEMO host_services -- hello`.

### Native console

Use `io::write_error` for UTF-8 diagnostics and `io::write_str`
for stdout. To write binary data, redirect stdout, use `write_byte` or
`io::write_bytes`, and call `io::flush(1)`.
See [all operations](../../docs/language/builtins-and-stdlib.md#supported-cli-console-capabilities-memobitsconsole).

The CLI host profile supports the typed console imports `write_i32`,
`read_scalar` (EOF is `0x110000`) and `write_scalar`; text input rejects invalid
and truncated UTF-8. The default application path is
`target/<host>/<name>.component.wasm`. Core builds omit `.component`. Use `--output` for
a path relative to the current directory. A JSON locator accompanies the
Wasm. The [artifact contract](../../docs/language/artifact-header.md)
specifies which fields appear in the module and its locator.
For an artifact with a header, `mb` reads permission requests from the
header even when given a project. For a supported headerless module,
`mb` can take those requests from `--project PATH`. Without either source
it supplies no capabilities. A request still requires a grant. The
separate `mb-runtime` command always requires the header.

Use `mb init [DIRECTORY]` to create a minimal CLI application. In that
directory, `mb run` returns 42 and `mb test` checks the entry result with
one assertion. Use `mb info` to inspect the selected project and `mb deps`
for the dependency graph. Use `mb lock --diff` to review the proposed local
graph as JSON before refreshing the lock. A successful report can describe a
missing or outdated lock. Use `mb lock --check` to require a match.
`mb clean` removes recognized default outputs of the selected project and
host. It preserves unrelated files and custom output paths. Use
`mb check syntax FILE`, `mb check analyze FILE`, `mb check ownership FILE`,
`mb check ownership-project` and `mb check lock` or their original commands.

The [manifest rules](../../docs/language/rules.md#1-programs-projects-and-builds)
define host selection. Use `mb build --core --host core` for a declared freestanding
target. `mb run` accepts source or a Wasm path. Source and Core default to Wasmi. Components require Wasmtime. Use `--engine wasmtime` to select Wasmtime explicitly. Source and
artifact commands require an explicit runner grant such as
`--allow console` for console access. Request it under `[host.cli]` with
`permissions.required = ["console"]`. The artifact cannot grant itself
permission. Use `use host::cli::io;` to call `io::write_i32(42);`
in any module. Use `io::write_owned` to consume a string.
`write_str` writes UTF-8 bytes directly from guest linear memory without guest
allocation (works with `[host.cli] allocator = "fixed"`) and traps on out-of-bounds
ranges or invalid UTF-8. `read_line` (`read_line() -> string?;`) returns one stdin line as an owned string without
its line ending, or `None` at EOF, and requires the alloc layer. `read_into` and
`read_line_into` (`share array<u8, N>`) fill
a caller-provided buffer with raw bytes, work with `[host.cli] allocator = "fixed"`, and
return a byte count (`0` / `-1` at EOF); a line longer than the buffer is an error. Imports must match the declared module, name, and
signature; undeclared and unsupported imports fail before guest execution. Both
forms use the same fuel-limited Wasm runtime; source execution does not use a
separate interpreter. See the
[host capability example](../../examples/topics/host-capability/README.md).
For Components, check the [WIT host subset](../../docs/language/component-model-contract.md#host-imports-v1).

Both forms accept `--fuel N` to set the execution budget to `N` fuel units, a
positive integer. The default is 10000000000 (ten billion), which ordinary
programs never reach while runaway loops still end. `--no-fuel-limit` disables
metering entirely, so loops run until they finish or trap; it cannot be combined
with `--fuel`. Invalid values, including `0`, negative or non-integer numbers,
and repeated or conflicting options, are usage errors (PE004). Normal returns
print `Result: ...` to stdout and exit 0. Source runs label scalar results with
their Memobits type. Standalone scalar artifacts display the Wasm scalar type.
Unit functions print `Result: Unit`.

Option and outcome entries display the same result in both modes, such as
`Result: Some(i32(42))` or `Result: None` for `T?`, and `Result: None`,
`Result: Some(None)` or `Result: Some(Some(i32(42)))` for `(i32?)?`,
`Result: Ok(u32(7))` for `T ! E`, and `Result: Ok(Some(bool(true)))`,
`Result: Ok(None)` or `Result: Err(pkg::parser::ParseError, code=5)` for
`T ?! E`. `Err` returns the concrete error type and its `u32` code; nested
record leaves are displayed by dotted field path. The builtin root is printed
as `Error`. Guest traps and other runtime failures use RE diagnostics and exit
nonzero. Without a project profile, the runtime accepts zero-argument exports
from modules without host imports.

Runtime diagnostic codes are `RE001` invalid Wasm, `RE002` unsupported host
import, `RE003` instantiation error, `RE004` missing export, `RE005` unsupported
signature, `RE006` fuel exhaustion (raise the budget with `--fuel N` or use
`--no-fuel-limit`), `RE007` guest trap, `RE008` stack overflow, and `RE009`
invalid outcome entry adapter. A checked failure (integer overflow, division by zero, array index out of bounds, a false `assert`) is an RE007 that names the
reason and shows the source line and column when the trap table is
embedded or restored. The CLI counts lines in byte order within each source and keeps the
original trap IDs, including when reusing compiled functions. Columns and
caret widths count Unicode scalars. Each site includes its source line,
so a long line with many checked operations can enlarge the table.
`mb build --strip` skips creating the `memobits.traps` table. Such
artifacts report the generic trap.

To keep source locations off the distribution path, use a separate debug
file. Run from a CLI project, for example `examples/topics/numeric`.

```sh
mb build --core --split-debug --output app.wasm
mb run app.wasm --debug-file app.wasm.debug
mb-runtime run app.wasm --debug-file app.wasm.debug
```

This option works on Core, Component (including its embedded Core modules)
and test artifacts. Pass the matching file to `mb test suite.wasm --debug-file
suite.wasm.debug` for compiled tests. Omitting it never searches adjacent
files. Keep the map private because it includes source lines. A detached
map is bound to the final Wasm SHA-256 and carries a checksum. These detect
mismatches and accidental damage. They cannot authenticate the producer.
Identical stripped Wasm can have multiple source versions. Keep the exact
build's map and provenance together. A mismatch or invalid map fails before
guest execution. Linked Core package artifacts retain their own bytes.
See [reader limits](../memobits-runner/README.md).

`--strip` and manifest stripping conflict with `--split-debug`. A cached
build detaches the table at publication, so unstripped cache entries also
contain private locations. The file set is published with rollback on
ordinary I/O errors. Rebuilding without this flag or using `mb clean`
removes a matching generated map at the standard location. A custom output
remains outside the scope of `clean`.

`[host.cli].stack_size` (bytes, default 1048576, multiple of 16, 4096 to 268435456)
sets the stack used by `mb build` and `mb run`. A function frame larger than the
stack is an LE900 compile error; exhausting the stack at run time reports RE008.

`allocator = "growable"` (default) or `"fixed"` under the selected host selects growable or fixed guest
memory. Core provides `List<T>` and `Box<T>` without imports. Existing
`use alloc::List;` and `use alloc::Box;` imports work in both modes.
With `allocator = "fixed"`, List storage, Box payloads, captured closure environments,
heap-producing String operations (`concat`, `push_str`, `try_push_str`, `slice`, `to_utf8_string`)
and runtime interpolation share a reusable pool. Set `fixed_heap_pages` to
choose its size in 64 KiB pages. If omitted, the compiler estimates known
requests. Literal capacities can be forwarded through immutable parameters in
direct calls. The bounded analysis does not resolve dynamic values or indirect
calls. Dynamic allocations can still exhaust the pool. Infallible requests
trap on exhaustion. Use `try_reserve` or `try_push` to handle List refusal.
String literals and read-only string operations (`len`, `byte_at`, `scalar_at`, `is_char_boundary`,
`validate_utf8`, `view_str`, `view_str_checked`) do not allocate; literals without placeholders
stay static. Fixed-memory modules omit `memory.grow` and set the memory
maximum to its minimum. The setting applies to `check`, `build`, `run` and `test`
for the selected target. See `examples/topics/core-only` and
`examples/topics/fixed-list`.

### Unsigned artifact display

For a standalone Core or Component file, `mb run FILE.wasm --display-unsigned`
and `mb-runtime run FILE.wasm --display-unsigned` print top-level i32 and
i64 carriers as u32 and u64. A known u32 maximum displays as
`u32(4294967295)` instead of the default `i32(-1)`. This is an explicit
interpretation of bits, including if a producer used a signed type. It
does not recover narrow widths, inspect source files or affect typed
outcomes, floats, grants or the exit status. It is incompatible with
`--exit-code`. Source runs already have type information. A flag following
`--` is guest data. See the [numeric text checks](../../docs/development/numerics.md#m6-numeric-text-and-result-display).

## Binary package memory limits

An owned string crossing a binary package boundary is copied between
independent Wasm memories. If a reservation returns zero, `RE007` identifies
the transfer step and the requested payload size in bytes. For example,
`callee string argument requested 70000 bytes` points to the receiving
package, while `caller string result requested 70000 bytes` points to the
application receiving the return value. A string argument descriptor
needs a separate 12-byte reservation. The reported count excludes block
headers, size rounding and other live allocations.

With fixed memory, check `[host.cli] fixed_heap_pages` in the affected
module's manifest and rebuild it. Increasing the caller's pool cannot
enlarge an already compiled binary dependency. For nested values, `callee
argument copy` identifies a failure while copying inputs into the package.
`caller result copy` identifies a failure while copying the return value back.
For a list, the destination receives the list address and length only after
all elements have been copied. If a child copy fails, the bridge releases
the blocks it allocated for the partial copy in reverse order.

Owned strings, including strings inside collections, are validated before
destination allocation. Wasmi and Wasmtime validate the source bytes in
place. Buffered adapters reread up to three trailing bytes when a UTF-8
character crosses a chunk boundary. Copies use an 8 KiB scratch buffer
regardless of string length. The destination still needs space for the
entire payload, and the source remains live until copying finishes.

For primitive List payloads and top-level fixed arrays of primitive elements,
Wasmi and Wasmtime check both complete memory ranges before writing. They
copy up to 8 KiB at a time with a fixed scratch buffer and no per-element
allocation. A List transfers its live elements only. Spare capacity stays
local to the source. The destination still reserves one block for a nonempty
List. Lists of owned values retain recursive copying and cleanup.

For other fixed arrays, records and enums, the bridge saves the destination bytes
before copying fields. On failure it restores those bytes before releasing
the new blocks. This needs one temporary host buffer the size of the outer
value, including padding. It does not consume the guest's fixed pool.
If restoration or release fails, the diagnostic includes the original
copy error and the first cleanup error. Remaining releases are still attempted.

## Formatting

`mb fmt [--check] [--project PATH | FILE...]` rewrites Memobits sources to the
one canonical style described in [formatting.md](../../docs/language/formatting.md):
4-space indentation, braces on the same line, lines of at most 100 characters
with long argument, parameter and field lists broken one item per line with
trailing commas, one blank line between top-level items, and every comment kept
in place. Formatting never changes meaning (the syntax tree is the same modulo
positions, numeric literals keep their spelling, string contents are untouched,
parentheses are never added or removed) and is idempotent.

- With no file arguments the command formats every source module of the
  project selected by `--project PATH` (default `./project.toml`), reachable or
  not. With file arguments it formats exactly those files; `--project` and file
  arguments cannot be combined.
- Without `--check` each file that changes is rewritten in place and reported as
  `formatted PATH (-N +M lines)` on stdout, followed by a summary line.
- With `--check` nothing is written. Each file that would change is listed as
  `would reformat PATH (-N +M lines)` on stdout, where `-N +M` is the size of the
  differing region.
- A file that does not parse is reported with its SE diagnostics on stderr and
  left untouched; the remaining files are still processed. Every output is
  re-parsed and compared with the input (syntax tree, comments, and a second
  formatting pass) before it is written; a failed self-check is reported as
  PE008 and the file is left unchanged.
- Exit status: 0 when every file is formatted (or was successfully rewritten);
  1 when `--check` finds a file that would change, when any file has a syntax
  error or fails the self-check, and on usage errors (PE004) or an unreadable
  file or project (PE001 to PE003).

## Source-level tests

A top-level `test fn name() { ... }` declares a test: no parameters, no result
(or `Unit`), no generic parameters, and is never `pub`. Violations are
syntax errors (SE002). Tests are checked like ordinary functions with their
module's visibility, so a test can call the private items of its own module,
but nothing can call a test (`unknown name ... (test functions cannot be
called)`). Test names share the module's namespace, so a test cannot reuse the
name of another item.

`assert(condition)` is a built-in taking a `bool`; it works in ordinary code
and in tests. A false condition is a controlled trap with the reason
`assertion failed` (trap code 12) and the source location of the call, and
discards the instance like every other trap. A function, import or value named
`assert` in scope takes precedence, as with `drop`. A wrong argument count is
TE010 and a non-`bool` argument is TE002.

- Tests are excluded from `mb build` and `mb run` artifacts and from
  reachability: a normal artifact is byte-identical with or without tests, and
  modules used only by tests are not loaded. `mb build` and `mb run` check only
  the modules reachable from the application or library roots and ignore tests
  (a broken test or an unreachable broken module does not fail them).
  `mb check` is the whole-project check: it always checks the roots and then
  every project module and every test, reporting errors in unreachable modules
  and in tests (it never writes an artifact).
- `mb test [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]` compiles the
  test artifact from every module of the project (including modules the
  application does not import), runs each test in a fresh instance under the
  normal fuel and `stack_size` limits, and prints a report to stdout. The
  FILTER is a substring of the qualified name `module::name`.
- `mb build --tests [--project PATH] [--output PATH]` writes the test artifact
  (default `target/<host>/<name>.tests.wasm`). It exports each test as
  `test::<module>::<name>`. `mb check --tests` compiles it without writing.
- `mb test FILE.wasm [--debug-file PATH] [FILTER]` runs an existing test
  artifact and prints the same report as the source form. `--project`
  supplies host capabilities as for `run`. Trap locations come from the
  embedded `memobits.traps` section or an explicitly supplied matching
  debug file for a split build.
- Exit status: 0 when every selected test passes (including zero tests), 1 when
  any test fails or the project does not compile (compile errors go to
  stderr; the report goes to stdout).

```text
running 3 tests
test main::also_passes ... ok
test main::fails ... FAILED
    assertion failed
     --> src/main.mb:8:5
     8 |     assert(value == 5);
       |     ^^^^^^^^^^^^^^^^^^
test main::passes ... ok

test result: FAILED. 2 passed; 1 failed; 0 filtered out
```

Tests are listed in qualified-name order. A project without tests prints
`running 0 tests` and `test result: ok. 0 passed; 0 failed; 0 filtered out`.
Heap payload composition (F2): heap values compose inside `T ! E`, `T?` and user
variants (`Ok(Some(x))`, `Ok(list)`, a struct literal inside `Ok(..)` / `Some(..)` /
a variant, `Some(list)`, enum List payloads, heap `Ok(x)` in `if` / `match` branches),
with exact cleanup including early returns. A `string ! E` (or any heap-success `T ! E`
/ `T?`) call result is an ordinary owner: bind, pass, return, store in a field, element
or tuple, or `try` it; the old "immediate consuming match" rule is gone. A variant that
mixes a String with other payloads may leave the String unbound. A tuple may hold a
String-owning enum, array or List. A record that owns only a tuple such as `(string, string)` also moves
by value through internal calls. A plain fixed array can sit beside a List
or Box. The external ABI has its own limits.
Range diagnostics echo a radix or separated literal as written (`0x1FF`, `-0b1000_0001`).

## Editor integration

Run `mb lsp` over stdio. The [language server](../../docs/language/lsp.md)
supports incremental changes, diagnostics, definition, completion,
document formatting, references, conservative rename and full semantic tokens.

See [editor replay and cache costs](../../docs/development/editor.md) for optional timing builds, proof reuse and cache break-even estimates.
