# Portability audit

For current implementation status, see the [Core review](language/core-capability-review.md)
and [native and browser acceptance](compiler/embedded-hosts.md). The
observations below retain the original baseline for comparison.

## Scope and baseline

Baseline `ed493972500f020ddad7f057c35b3c84e165c7ca`. The goal is one compiled
program usable on hosts offering its required capabilities. This is a
source and contract review. The classifications below describe documented
scope, not a claim that every Rust API has a Memobits equivalent. Rust's
online documentation changes with releases. The reviewed boundaries are
visible in the official [Reference](https://doc.rust-lang.org/reference/),
[core](https://doc.rust-lang.org/core/), [alloc](https://doc.rust-lang.org/alloc/)
and [std](https://doc.rust-lang.org/std/) and their source roots
[core](https://doc.rust-lang.org/src/core/lib.rs.html),
[alloc](https://doc.rust-lang.org/src/alloc/lib.rs.html),
[std](https://doc.rust-lang.org/src/std/lib.rs.html).
Rust core excludes heap allocation and platform I/O, alloc supplies heap
collections and pointers, and std adds platform abstractions and reexports.
Memobits Core has a different scope and includes owned heap values.

Memobits evidence comes from the [rules](language/rules.md),
[inventory](language/feature-inventory.md), [limits](language/known-limits.md),
[API](language/builtins-and-stdlib.md), [Core inventory](compiler/core.md)
and [component contract](language/component-model-contract.md).
“Partial” means a useful subset with a boundary. “Absent” means no equivalent
general facility is established in these contracts. Proposed work below
requires owner review.

## Language and semantics

Rust comparisons use the Reference chapters on
[types](https://doc.rust-lang.org/reference/types.html),
[expressions](https://doc.rust-lang.org/reference/expressions.html),
[patterns](https://doc.rust-lang.org/reference/patterns.html),
[ownership](https://doc.rust-lang.org/book/ch04-00-understanding-ownership.html),
[traits](https://doc.rust-lang.org/reference/items/traits.html),
[generics](https://doc.rust-lang.org/reference/items/generics.html) and
[closures](https://doc.rust-lang.org/reference/expressions/closure-expr.html).

| Rust area | Memobits status and evidence | Layer, rationale and effect |
| --- | --- | --- |
| Integers, floats, bool, char, unit | Present, TYPE-01 and NUM-01–07 | Language. Fixed widths and checked integer operations keep overflow visible across hosts. Rust pointer-sized types are not a portable wire format. |
| Arrays, tuples, structs, enums, aliases | Present, TYPE-02/05/06 and LANG-19/20 | Language. Nominal and structural values support data modeling. External representation remains separately bounded. |
| References and moves | Partial, OWN-01/02 and TYPE-03 | Language. Explicit access modes and whole-owner moves constrain aliasing; general partial moves and arbitrary reference fields are limited. |
| Lifetimes and borrowing | Partial, rules §7 and known limits | Language. Explicit result provenance for supported views protects callers. Rust's general lifetime parameter system has no established equivalent. |
| if, match, loops, ranges | Present within documented forms, LANG-04/05/09/20 | Language. Exhaustive pattern handling and scoped cleanup protect control-flow exits. |
| Functions and closures | Partial, FN-01 and LANG-03 | Language. Moving and lending captures support callbacks with ownership constraints; function values cannot be exported. |
| Traits and generics | Partial, IFACE-01–08 and LANG-24 | Language. Bounds, associated types and extensions support static selection. Rust trait objects and general coherence machinery are not promised. |
| Option, Result and propagation | Present in Memobits forms, LANG-07/14/16 | Language/Core. Explicit recoverable outcomes differ from traps for violated runtime conditions. No universal panic unwinding contract is established. |
| Macros, procedural macros, unsafe and raw pointers | Absent as general facilities | Language. Keep these outside the portable surface unless a concrete need justifies a safety contract. |
| Modules, visibility and packages | Partial, PKG-03–05 | Language/tooling. Local dependency graphs support internal or isolated memory; binary interfaces restrict supported values. |

### Numeric and ownership boundaries

Rust provides i8–i128 and u8–u128 plus pointer-sized isize and usize.
Memobits provides i8–i64 and u8–u64, f32 and f64, bool, char and unit.
The [Rust numeric reference](https://doc.rust-lang.org/reference/types/numeric.html)
and [Memobits integer kinds](../crates/memobits-core/src/integer.rs)
show the width distinction. Rust overflow checks depend on compiler settings
and Cargo profiles, with signed division and remainder by -1 checked even
when overflow checks are disabled. See [Rust operators](https://doc.rust-lang.org/reference/expressions/operator-expr.html#overflow)
and [Cargo profiles](https://doc.rust-lang.org/cargo/reference/profiles.html#overflow-checks).
Memobits specifies checked ordinary integer arithmetic, static rejection of
proven violations and dynamic traps. Explicit checked methods return an
option, and wrapping and saturating methods have separate contracts. See
[arithmetic](../crates/memobits-core/src/arithmetic.rs),
[overflow](../crates/memobits-core/src/overflow.rs) and
[integer methods](language/builtins-and-stdlib.md#integer-methods-i8i64-u8u64).
This distinction matters when porting algorithms that rely on wrapping.
Rust ownership includes explicit lifetime parameters and a destructor model;
Memobits access modes and supported provenance constrain what may cross a
boundary. Neither model implies that resource exhaustion cannot occur.

## Library comparison

Rust categories follow the linked crate indexes and the official source roots
above. This is a category comparison, with representative APIs, rather than
an exhaustive inventory of every stable method.

| Rust category | Memobits status | Layer and decision impact |
| --- | --- | --- |
| core primitive operations, num, cmp, ops | Present/partial, NUM and IFACE inventory | Language/Core. Checked, wrapping and saturating arithmetic are portable; preserve explicit failure behavior. |
| core option, result, convert, default | Partial, built-ins and LANG-07/14 | Core/language. Existing outcome and conversion forms cover common use. Add conversions only with ownership rules. |
| core iter, slice, array | Partial, [Core inventory](compiler/core.md) | Core. Indexed traversal, map and fold exist within supported forms; general iterator protocols and arbitrary slices are not established. Avoid hidden allocation. |
| core str, char, fmt | Partial, [text API](language/builtins-and-stdlib.md#text-string-char-and-utf-8-byte-conversions) | Core. UTF-8 validation and scalar operations support portable text. Full Rust formatting traits are outside the contract. |
| core mem, ptr, cell, marker, sync | Partial or absent | Language/Core. Ownership and explicit replacement cover safe use cases. Raw pointer operations, interior mutability and concurrency markers need independent safety decisions. |
| core error, panic, future, pin, task | Partial/absent | Language/Core or host. Error outcomes are supported; traps have separate reporting. Async scheduling and pinning have no general portable contract. |
| alloc box, string, vec | Partial, TYPE-03 and collection API | Alloc. Box, string and List own storage under fixed or growable policies. Infallible exhaustion traps; review fallible operations against resource budgets. |
| alloc collections | Partial, [Core collections](compiler/core.md#list-backed-core-collections) | Core/alloc. List-backed maps, sets and queues support keys and equality. No general hash table or ordered tree guarantee; linear lookup costs matter. |
| alloc rc, sync, borrow | Absent as general equivalents | Alloc. Single-owner storage reduces shared lifetime complexity. Reference counting and atomic sharing need demand and cost evidence. |
| std io, fs, env, process | Partial, [host services](language/builtins-and-stdlib.md#manifest-projecttoml-and-cli-host-io) | Host adapter. Named grants and bounded buffers prevent ambient filesystem access. Process inputs and exit behavior depend on grants. |
| std net, time, [random](https://doc.rust-lang.org/std/random/index.html) (experimental) facilities | Partial, HOST-06/08 | Host adapter. Separate clocks and randomness and preassigned HTTP destinations constrain authority. General sockets and inbound servers remain outside scope. |
| std thread, sync, mpsc | Absent as portable guest facilities | Host adapter. Scheduling, cancellation and shared state need an explicit concurrency contract. |
| std path, ffi, os, arch | Host-specific or absent | Host adapter. Keep native paths, OS handles and architecture intrinsics outside portable values. Map approved names at the boundary. |
| std collections, iterators, algorithms | Partial, [shared algorithms](compiler/core.md#shared-algorithms) | Independent library/Core. Portable algorithms can be built without host authority. Introduce additional data structures only for measured demand. |

### Implementation evidence

The [Core registry](../crates/memobits-core/src/registry.rs) and
[intrinsics](../crates/memobits-core/src/intrinsics.rs) define compiler-known
operations. [String operations](../crates/memobits-core/src/string.rs),
[List descriptors](../crates/memobits-core/src/list_descriptor.rs) and
[collection source](../crates/memobits-core/src/library/collections.rs)
show why text, allocation and collection behavior need separate review.
The [host declarations](../crates/memobits-core/src/host.rs) describe imports;
the [host contract](language/component-model-contract.md#host-imports-v1)
describes their versioned boundary. Host implementation and permissions
remain outside portable Core operations. Rust's [alloc source](https://doc.rust-lang.org/src/alloc/lib.rs.html)
includes Rc and Arc, whereas the Memobits Box contract provides a single
owner. Rust's [std source](https://doc.rust-lang.org/src/std/lib.rs.html)
includes platform I/O and threading; these do not imply portable guest
authority or shared-memory threads in Memobits.

## Runtime evidence

### Language and memory checks

The source baseline is recorded above. The integrated checkout used for final
review is `e11f2838d7f21761dded713b34ca6e78ad451caa`.
The guide at [ownership](../examples/guide/src/ownership.mb) adds
`generic_owner_checked_sum`, which transfers a List through a generic
function, sums with checked arithmetic and returns an owned result on success
or an error on overflow. The guide command
`mb test --project examples/guide/project.toml` passed 394 tests with zero
failures. Source, standalone Core on Wasmi and explicit Wasmtime, and
Component runs each returned `Ok(i32(42))`. The verification toolchain
was rustc and Cargo 1.99.0. Two fresh guide test builds produced identical
SHA256 `a021b98000a0858ef7cb2d1f102874fe5eaf7cadd170626d90aa1cb359706b6c`;
both artifacts passed all 394 tests.

For the fixed-policy subset, the same helper and test were copied from the
ownership module into a temporary project's `src/main.mb`, followed by
`fn main() -> i32 ! Error { Ok(42) }`. Its manifest selected
`[host.cli]`, `entry = "main::main"`, `allocator = "fixed"` and
`fixed_heap_pages = 8`. Running `mb test --project <temporary>/project.toml`
passed one test. Running the entire guide under fixed allocation failed
because its host-service examples use growable-only text getters. This is a
documented limit, not evidence of a failure in the numeric or ownership
operations.

The [binary-package example](../examples/apps/binary-package/README.md)
was copied into a temporary directory to preserve the checkout. With
`base` pointing to that copy, the following operations succeeded.

```sh
mb build --core --lib --project "$base/codec/project.toml" --output "$base/app/target/codec.wasm"
mb lock --project "$base/app/project.toml"
mb test --locked --project "$base/app/project.toml"
mb run --locked --project "$base/app/project.toml"
mb build --core --locked --project "$base/app/project.toml" --output "$base/app/target/app.wasm"
mb run "$base/app/target/app.wasm"
```

The isolated application test passed and both runs returned `i32(42)`.
The example exercises owned values and borrowed UTF-8 views across the
isolated Core boundary. The focused checks exposed no compiler defect.

### Browser and capability checks

The [browser prototype](../crates/memobits-runner/web/README.md) was built
with `sh crates/memobits-runner/web/build.sh` and checked with
`node crates/memobits-runner/web/build-check.cjs`. The original guest
reported ME004. The migrated default Component artifact was rejected by the
browser descriptor, while the explicit Core build succeeded.

`node crates/memobits-runner/web/parity.cjs` compared the same Core artifact
in the CLI and Chromium. The CLI used its native locator and the browser
used the verified web descriptor. The CLI's status, stdout and stderr were
asserted against expected values. Browser JavaScript errors, values and
console sink output were checked against the same expectations. Browser
process stderr was not compared. The artifact SHA256 was
`365e7cee3a8806692bdac5e50b86d5b31aad6bd62aba8e31e0c483940957fa07`.
Missing monotonic access was rejected with PE004 on the CLI and a missing
monotonic capability in the browser. Granting monotonic, then adding wall, random and console in order produced
1, 2, 4 and 42. The final console output was `Host i32: 42\n` on both
hosts. The keys check passed one test without grants. The pulse check passed
one test with monotonic-only grants and one with full grants.

`node crates/memobits-runner/web/smoke.cjs chromium` passed in Chromium with Node
20.20.2 and Playwright 1.66.1. Firefox and WebKit were unavailable and remain
unverified in this environment. The prototype exposes a bounded set of host
services and callbacks. It does not establish general browser support for
all CLI capabilities or Component execution.

### Selected Rust integration suites

With default features, debug information disabled and one Cargo build job,
the following selected suites passed on the integrated checkout. The filters
on the CLI test binary select individual groups.

| Command after `cargo test --locked` | Passed | Coverage |
| --- | ---: | --- |
| `-p memobits-cli --test examples_documented` | 8 | Documented examples and transcripts |
| `-p memobits-cli --test cli engine_parity` | 3 | Engine parity |
| `-p memobits-cli --test cli components::` | 72 | Components, checked traps, stack overflow and post-return cleanup |
| `-p memobits-cli --test custom_host` | 3 | Captures, success, trap and validation |
| `-p memobits-cli --test d1_cleanup` | 7 | Cleanup under capped memory |
| `-p memobits-cli --test host_capability_cli` | 20 | Optional denial before I/O |
| `-p memobits-runner --test standalone` | 13 | Denied raw imports and HTTP cancellation |

All 126 selected tests passed. These checks do not cover the full workspace.
The native default-feature binaries were restored after the light web build.

## Decisions for owner review

1. **Core API** — Retain the current small surface while collecting real
   workloads. Consider additional fallible allocation and traversal operations
   if bounded applications demonstrate repeated failure-handling code.
   Direct loops have low implementation cost and explicit cleanup. Shared
   abstractions can reduce duplication but need ownership, allocation and
   parity tests. Hashing should wait for measured lookup pressure and a
   collision/resource policy. See [follow-up criteria](compiler/core.md#follow-up-criteria).
2. **Syntax** — Keep current explicit access and outcome forms. Consider
   ergonomic changes only with examples showing recurring friction. New
   lifetime syntax or iterator syntax could express more programs but expands
   inference, diagnostics and lowering obligations. No syntax is approved
   by this audit.
3. **Hosts** — Preserve explicit grants and deterministic scripted providers.
   Evaluate new capabilities independently against denial, quotas, cancellation
   and browser availability. A broad std-like ambient API would ease native
   ports while weakening capability discovery and portability. Narrow adapters
   require more integration work but keep authority visible.
4. **Verification** — For any adopted change, compare source, Core and
   Component where supported, including refusal and cleanup. Record unsupported
   shapes explicitly. Follow the [verification contract](compiler/verification.md)
   and [roadmap](roadmap.md#work-list). No language or platform contract changes
   follow from this report alone.
