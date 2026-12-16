# Memobits roadmap

The first A–E cycle is complete. The [feature inventory](language/feature-inventory.md)
links shipped behavior to tests. See [known limits](language/known-limits.md)
for remaining restrictions and [measurements](compiler/research.md) for
the evidence behind the next steps.

[E6](../examples/README.md#catalog) consolidated the hashing, regex and
cellular automata examples. The [A* oracle](../examples/apps/astar/README.md)
and [status histogram](../examples/apps/log-analyzer/README.md) exercise
Core collections on small inputs. Neither establishes a need for a new
storage layout.

The [TE018 regression](../examples/topics/structs/src/main.mb) now reads
an optional record field in place. [Fixed-pool coverage](../crates/memobits-cli/tests/alloc_layer.rs)
checks cleanup for temporary parents.

## Work list

### Phase F · Language ergonomics

The agreed scope from `147cd32` is complete. See the [runnable guide](../examples/guide/README.md)
for language checks and the [Masterclass](agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#choosing-an-extension)
for receiver and interface choices. F20 records research only.

- [x] F1 · Named record field shorthand
- [x] F9 · Expression bodies for functions and methods
- [x] F6 · Verify existing repeat arrays including const generics
- [x] F14 · Grouped imports, aliases and re-exports
- [x] F2 · Contextual enum payloads in expressions and patterns
- [x] F3 · Conditional patterns with `if let` and `if var`
- [x] F4 · Repeated patterns with `loop let` and `loop var`
- [x] F5 · Diverging fallback for `let` and `var` patterns
- [x] F7 · Indexed array and List iteration including comprehensions
- [x] F12 · Range membership
- [x] F13 · Range patterns and coverage checks
- [x] F15 · Lazy optional assignment
- [x] F8 · Owned record updates from expressions including calls and propagation
- [x] F18a · Construction via explicit associated functions
- [x] F18b · Core Construct and bounded generic construction
- [x] F19a · Core numeric constants
- [x] F19b · Associated constants and structural patterns
- [x] F21a · Qualified interface methods and associated types, inline
  extensions and explicit call disambiguation
- [x] F21b · Interface constants and qualified constant implementations
- [x] F21c · Generic interfaces and qualified specializations
- [x] F20 · [Research constant functions](compiler/research.md#constant-functions) · proposal only
- [x] F17 · Review examples and document idiomatic extensions for contributors

Skip F10 and F16. Keep F11 and contextual constants on hold.
Preserve existing ownership and visibility checks, source diagnostics and
the Wasm ABI.

### Other work

1. **Recommended measurement.** Replay the same editor edits on an idle runner.
   [E2](compiler/research.md#compiler-and-editor)
   improved median latency but p95 rose from 101.81 to 107.49 ms on a shared
   host. Measure queue time, parsing and semantic checks separately. Verify
   cancellation and stale results before considering a production cache.
2. **Conditional work.** Revisit [collection indexing](compiler/core.md#hashing-demand-decision)
   or new Core APIs when an application demonstrates a need. Additional host
   services follow [WP-08a](#host-capabilities).

## Compiler decision gates

DG-1 covered the initial separation of compiler responsibilities. See
[architecture](compiler/architecture.md), [typed IR](compiler/typed-ir.md)
and [Core](compiler/core.md) for the current boundaries.

**DG-2 remains closed.** Phases 5 and 6 require explicit owner approval
backed by baseline measurements or a documented duplication problem.
Keep a baseline path for comparison. Apply the [verification contract](compiler/verification.md)
to each independently reviewable change.

| Order | Prerequisite and acceptance |
| --- | --- |
| WP-05a · Pass pipeline | Identify a measured problem. Model effects conservatively, validate IR and ownership around passes and compare diagnostics, traps and output with optimization disabled. |
| WP-05b · Constants and dead code | After 05a, preserve overflow, evaluation order, divergence, cleanup and host effects. Test reachable and unreachable traps. |
| WP-05c · Inlining | After 05b, start with hot direct scalar calls. Bound code growth and recursion. Check argument evaluation, stack, fuel and source locations. |
| WP-05d · Bounds and aggregates | After 05c, prove ranges, alias safety and provenance before removing checks. Compare failures at both boundaries. |
| WP-05e · Copies, allocation and tail calls | After 05d, assess each change separately with failed allocations, capped heaps, cleanup and ABI parity. |
| WP-06a · Physical library loader | Requires 05c. Define versioned compiler-controlled modules and trusted intrinsic identities. Reject spoofed declarations and preserve shadowing. |
| WP-06b–d · Library migration | After 06a, prove allocation-free Core parity first. Then verify List and Box under fixed and growable policies. Publish dependencies and effects, compare artifacts and retain existing names and diagnostics. |

### Host capabilities

The [current console split](compiler/architecture.md#host-calls) keeps
language signatures in Rust Core and native I/O in `memobits-host`.
The existing `extern fn` syntax, startup grants and artifact ABI remain
in effect. A future `host::` namespace and additional providers require
separate language and host contracts.

WP-08a needs a concrete application and least-privilege imports. Define
startup grants, errors, EOF, encoding and resource limits. Test denied
access, malformed input, allocation failure and parity across supported
hosts. WP-08b depends on that work and explicit WIT ownership and version
contracts. Check old artifacts, rejected shapes and repeated-call cleanup
before extending interoperability.

## Research list

These topics require a decision before scheduling. The
[compiler experiments](compiler/research.md) record measured scope and limits.

| Topic | Question |
| --- | --- |
| Function-local `static` (from IDEA-04) | What are the costs: initialization order, storage duration, reentrancy, test isolation, Wasm globals versus memory? Adopt if the disadvantages are small. |
| `readonly` struct fields (from IDEA-05) | What does it add over private fields with accessor functions? |
| `on_panic` host hook (IDEA-11) | Is there a real use case? A trapped instance must never resume. |
| Allocation policies per module or scope (M02) | Precedence and inheritance; a nested scope must not loosen `allocator = "fixed"`. |
| Transitive effect model (M03) | The [E3.3 experiment](compiler/research.md#ownership-and-ir) is test-only. What evidence would justify production use for M02 or optimization? |

## On hold

- JSON, a browser/JavaScript host, richer file, network and time APIs, remote
  package distribution (L25). These need concrete consumers and security
  contracts.
- Tasks and parallel execution (IDEA-10): too early.

## Decisions and verification that apply across slices

- Keep unresolved representations gated. Fixed-length arrays, recursive values,
  functions, and borrowed/shared references need explicit external contracts;
  WIT resources are not automatically equivalent to Memobits ownership or loans.
- Preserve existing behavior when extending an ABI. Compare source, core Wasm,
  and Component execution where all three apply, including failure and cleanup
  paths. Engine parity applies to the supported artifact scope, not every possible
  WebAssembly proposal.
- When changing a supported language feature, update and run the executable guide
  in `examples/guide/` as required by [AGENTS.md](../AGENTS.md). Record actual
  test results rather than treating an older count as current evidence.
- Keep the existing bounded console integration distinct from additional WIT host
  capabilities. Broader WASI support is not implied by that integration.
