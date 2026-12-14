# Memobits development handoff — 2026-12-14

**Start here.** The latest implementation in this handoff is `d8c8df4`.
First confirm that it is present, reproduce the guide baseline, then work on
**non-removing reads from KeyMap**. Keep the change small enough to verify
independently. This queue is a suggested execution order. Only the existing
[decisions](../../language/decisions.md) and accepted contracts define language behavior.

Read [AGENTS.md](../../../AGENTS.md), the [execution plan](README.md),
[progress ledger](progress.md), [Core plan](CORE_GOAL.md),
[operation inventory](core-inventory.md) and [verification gates](verification.md).
Newer ledger entries supersede earlier status snapshots. Write repository
material in English and report to Mehmet in Turkish. The requested workflow
uses Luna for implementation and the primary agent for review, independent
tests, documentation and packaging. Work sequentially. This handoff grants
no permission to publish, merge or overwrite local work.

## 1. Recover the correct starting tree

The implementation was delivered incrementally. The working directory may
already contain the changes even when the native Git HEAD is older. Inspect
`git status --short --branch`, `git log -10 --oneline` and the actual remote
state before changing anything. Do not reset the caller's checkout or stage
unrelated files. Do not rely on any temporary directory from a previous session.

- Required ancestor for the cumulative `memobits-core-collections.bundle`:
  `b74cffc72417dccaf0efcba9428dfe353bfa8e33`.
- Implementation tip: `d8c8df4a551feb972494e35c7ffa8be8296d8fc2`.
  The bundle containing this document also has a documentation commit.
  Read its HEAD dynamically. Older versions of this same bundle are superseded.
- If the history is already integrated, use the current integrated tree.
  If commits were squashed or rebased, compare the actual sources and tests.
  Do not reapply the eight commits blindly. If the required ancestor is absent,
  obtain the base history before importing the incremental bundle.

To inspect a supplied bundle in a clone containing the base, run the following
from the repository root with the bundle in that directory. Use an unused
worktree path. This leaves the current branch and its files in place.

```sh
bundle="$PWD/memobits-core-collections.bundle"
git bundle verify "$bundle"
git bundle list-heads "$bundle" HEAD
git fetch "$bundle" HEAD
tip=$(git rev-parse FETCH_HEAD)
git merge-base --is-ancestor d8c8df4a551feb972494e35c7ffa8be8296d8fc2 "$tip"
git log --oneline b74cffc72417dccaf0efcba9428dfe353bfa8e33.."$tip"
git worktree add --detach ../memobits-review "$tip"
```

Check each exit status. In the review worktree, create a development branch
before committing. If .git is read-only, use a writable local clone with
the same base and imported tip. Copy only reviewed project changes. When
continuing bundle delivery, create a new file with `git bundle create
../memobits-next.bundle b74cffc72417dccaf0efcba9428dfe353bfa8e33..HEAD`
from that branch. Verify and fetch it in a clean base clone, check ancestry
and run the relevant tests there before replacing any prior artifact.
If upstream has advanced, reconcile the history and document the chosen
base instead of assuming that the old incremental range is still appropriate.

## 2. What the eight implementation commits contain

| Commit | Capability or correction |
| --- | --- |
| 9e9fe58 | Embedded List-backed collections with local declarations and imports taking priority |
| 6b9a469 | Migration diagnostics and separate identities for embedded and imported types |
| 4dc60bb | Exact UTF-8 string keys, duplicate and replacement behavior |
| 8c272cf | Explicit import and repeated replacement coverage |
| 6d6f0e1 | Temporary outcome owner registered once, fixing one TE018 failure |
| 56c819c | Signed integer constructors without breaking inferred text constructors |
| 3c4639f | Public source interface imports, KeyIdentity and KeySet |
| d8c8df4 | KeyMap, owned entry recovery, retry, removal and take |

**Baseline evidence at the last implementation step.** 307 guide tests and
841 selected Rust tests passed. The Rust count combines project, resolve,
analysis and four CLI suites. Workspace check, formatting and Clippy passed.
The guide component returned `Ok(i32(42))`. A fresh bundle checkout passed
the targeted KeyMap guide test. The full workspace, light configuration and
remote CI were not verified for this tip. Historical full runs do not cover it.

### Source map and invariants

- [Library](../../../libraries/collections/src/api.mb),
  [manifest](../../../libraries/collections/project.toml) and
  [usage examples](../../../libraries/collections/README.md).
  Embedded names are Queue, IntSet, IntMap, Set and Map. Keep legacy List
  and Box imports working. Do not mix embedded and explicitly imported
  versions of the same type at a module boundary.
- Text constructors are `new` and `with_capacity`. Signed constructors are
  `new_i32` and `with_capacity_i32`. Reusing the same concrete constructor
  names caused ME005. Fully generic constructors broke inferred text calls.
  Text compares exact UTF-8 bytes, without normalization. IntSet and IntMap
  use u32. The concrete Map variants currently map string or i32 to i32.
- Import KeyIdentity, KeySet and KeyMap through a source dependency.
  Use both the package import for methods and selected symbols for names.
  [Guide manifest](../../../examples/guide/project.toml),
  [explicit tests](../../../examples/guide/src/collections.mb) and
  [implicit tests](../../../examples/guide/src/core_collections.mb)
  are working examples. Public interface exports are source-only. Check
  [package validation](../../../crates/memobits-project/src/graph.rs)
  and [its tests](../../../crates/memobits-project/src/tests.rs).
- KeyIdentity.key_id returns the complete stable u32 identity. Equal IDs
  designate one record. No secondary equality test or hash table exists.
  KeyMap stores a linear List of pairs. Replacement keeps the original key,
  discards the incoming duplicate key and replaces the previous value.
  Queries borrow the key. `contains` checks membership, `remove` discards the
  pair, and `take` transfers the pair and removes it.
- `try_put` returns None on success and the original pair in Some on refusal.
  `try_insert_entry` accepts the whole option and returns the pending pair
  on refusal or intervening conflict. None is a no-op. Preserve this path
  while TE017 restricts destructuring nested string-owning records.
  The [one-page test](../../../crates/memobits-cli/tests/alloc_layer.rs)
  repeats 4,096 updates, forces refusal, retries and checks the original key.
- The [resolver](../../../crates/memobits-resolve/src/lib.rs) and
  [loader](../../../crates/memobits-resolve/src/loader.rs) embed source.
  Rebuild the CLI after library edits. For ownership changes follow
  [typed IR](../typed-ir.md), [ownership validation](../ownership-validation.md)
  and [lowering](../../../crates/memobits-analysis/src/lower.rs).
  Do not weaken validation or register hidden owners twice.

## 3. Immediate working queue

These are handoff steps, not new repository work-package IDs. Run the
baseline first. Revisit MEM-01 acceptance independently of optional work
on hashing or iterators. Do not make proposals prerequisites for closing it.

### 1. Non-removing KeyMap lookup — first coding task

1. Reproduce `key_map_replaces_values_and_takes_owned_entries`. Add a failing
   example that reads a value twice and still takes the original pair.
2. Probe a source-level API in a scratch consumer before changing the compiler.
   A read callback scoped to a borrow or a constrained copying lookup for
   proven copyable values are candidates. Check what the language actually
   allows. A generic field read by value can reject owned specializations.
   Never silently copy a string, expose a raw pointer or implement a read
   as removal followed by fallible reinsertion.
3. Specify hit and miss behavior and how long the value is usable. Prefer
   the smallest safe surface. If only a copyable case works, document it
   and leave owned reads open. A general escaping reference needs an
   explicit lifetime and invalidation design before it can ship.
4. Test two query records sharing an ID, an absent ID, values 0 and -1,
   owned key metadata, string values, replacement and removal after reading.
   Assert unchanged length, capacity and stored key. Prove that a read
   cannot outlive the storage or overlap invalidating mutation. Repeat
   under fixed memory and verify source and standalone Wasm behavior.

### 2–9. Follow-up work, in recommended order

| Step | Work and completion evidence |
| --- | --- |
| 2. Mutable access | After read lifetimes are clear, prototype scoped exclusive access. Reject overlapping reads, removal, growth or replacement while active. Verify later reuse and early returns. Existing put remains the replacement path. |
| 3. TE017 | Minimize nested owned tuple destructuring and argument transfer separately with a record containing string plus a string value. Check move and drop accounting on success, failure and early exit. Keep whole-pair retry working. Move this step earlier if it blocks step 1. |
| 4. General equality | L21 decision required. Define stable reflexive, symmetric and transitive equality. PartialEq alone is insufficient. Test separate equal representations and unequal values. Self in interface declarations previously produced SE002. Keep ID-based compatibility. |
| 5. Hashing | Conditional on step 4 and measured demand. Define equal-key hash consistency, collision handling, load and growth limits. Force collisions, failed growth and deletion. Compare with current linear scans before adopting a table. |
| 6. Iteration | Inventory existing List and array loops. Specify iteration by value or borrow, invalidation and cleanup on break and return. Check duplicate-free visits. Avoid promising order before step 7. |
| 7. Ordering | Decide whether order is observable after replacement, deletion, reinsertion and growth. Preserve Queue FIFO. Document and test any chosen guarantee. |
| 8. Measurement | Compare identical fixtures at the baseline and candidate revisions. Record fixed pages, reuse, allocation refusal, growth under host limits, Wasm bytes/imports, execution engine, input sizes and repeated measurements. |
| 9. MEM-01 acceptance | Check each original criterion in CORE_GOAL against current evidence, including allocation policy, legacy imports, bounded reuse, nested cleanup, binary ownership transfers, source-package settings, external and component paths. Record missing evidence and full verification results. Do not infer closure from the number of tests. |

## 4. Work beyond the collection queue

Use the [roadmap](../../roadmap.md), [work packages](work-packages.md),
[feature inventory](../../language/feature-inventory.md) and
[language candidates](../../ideas/language-candidates.md) together.
Review remaining FW-07/F04 temporary receiver restrictions against current
tests. Numerous temporary projections and transfers already work. Preserve
the findings and known limits instead of reopening all completed slices.

| Area | Next decision and evidence |
| --- | --- |
| CORE-04 common APIs | Inventory each family against source and tests before adding anything. Group numeric math, checked arithmetic, comparisons and conversions first. Then text, UTF-8, characters, slices, ranges, iterators, Option, Result, formatting and memory helpers. Evaluate search, sorting, deque, priority queue, string builder and deterministic random operations separately. Host entropy belongs to the platform. |
| Phase 5 optimization | Deferred by DG-2. Obtain an owner decision based on measured runtime or output size. Start with a pass pipeline and effect model. Then evaluate constants, dead code, inlining, bounds, representation, copies, allocation and tail calls. Preserve trap order and compare optimized and baseline results. |
| Phase 6 library organization | Also deferred by DG-2. Gather duplication evidence before proposing loader, trusted intrinsic, Core and allocation library changes. Reconcile the older layering plan with the newer Core memory policy. Keep compatibility tests and document changes to imports. |
| Phase 7 language and tools | Review individual deferred candidates, ownership and tooling findings. Check the ledger for completed subsets. A candidate needs a decision before a new language rule is introduced. |
| STD-01 and Phase 8 | Proposed CLI and web services need concrete consumers and explicit permissions. Inventory console and clock first, then arguments, entropy, environment, files, paths and network as justified. Test both denied access and allowed fixed-buffer use. Keep browser bridges, binary packages and Component interoperability distinct. |
| Review and delivery | Phases 1–4 and the earlier [WP-09 review](audit/final-review.md) have local evidence. Repeat the relevant comparisons after substantial changes. Exercise real programs, both Wasm engines, documentation, examples and package boundaries. Record exact revisions and CI outcomes. |

## 5. Verification and handback

From the actual review or development checkout, run a focused baseline.
The commands below assume a POSIX shell and the default Cargo target path.
A different guide count is acceptable only when accounted for by later changes.

```sh
cargo build --locked -j2 -p memobits-cli
target/debug/mb test --project examples/guide/project.toml key_map_replaces_values_and_takes_owned_entries
cargo test --locked -j2 -p memobits-cli --test alloc_layer key_map_returns_both_owned_values_when_fixed_pool_growth_is_refused
```

For each supported behavior change add guide assertions, update the expected
count in the [guide README](../../../examples/guide/README.md) and keep
guide main returning Ok(42). Check successful cases and diagnostics.

```sh
target/debug/mb fmt --check --project libraries/collections/project.toml
target/debug/mb fmt --check --project examples/guide/project.toml
target/debug/mb test --project examples/guide/project.toml
target/debug/mb run --project examples/guide/project.toml
target/debug/mb build --project examples/guide/project.toml --output target/handoff.wasm
target/debug/mb run target/handoff.wasm
target/debug/mb exec target/handoff.wasm
target/debug/mb build --component --project examples/guide/project.toml --output target/handoff-component.wasm
target/debug/mb exec target/handoff-component.wasm
cargo test --locked -j2 -p memobits-project -p memobits-resolve -p memobits-analysis
cargo test --locked -j2 -p memobits-cli --test cli --test alloc_layer --test fixed_memory_packages --test fw03_followups
```

For closure use the full [verification contract](verification.md), including
workspace tests, the documented example corpus, formatting, Clippy and both
smoke configurations. Run default and light builds sequentially in a shared
target directory. Restore the default CLI afterwards. Local results do not
establish remote CI success.

For every slice append a dated ledger entry with scope, tests, failures,
unverified paths, compatibility impact, artifact differences and the next
action. Update the relevant library and language docs. Review the diff,
check links and commands, commit only the intended files and verify the
delivered bundle. Report the tip, required base, counts and any open risks.
Never include scratch probes, private notes, build artifacts or the bundle
itself in a source commit.
