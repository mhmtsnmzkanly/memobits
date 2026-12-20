# semver-resolver

SemVer 2.0.0 parser, constraint matcher (`^`, `~`, `=`, `<`, `<=`, `>`, `>=`, `*`, `||`), package registry, and iterative backtracking dependency resolver.

Modules:
- `src/semver.mb`: SemVer 2.0.0 `Version` parser, `+build` metadata handling, leading-zero validation, `T ?! SemVerError` (`try_parse_version`), `char as u32` identifier validation, and Section 11 precedence comparison.
- `src/range.mb`: `CompOp` comparator parser and matcher supporting caret (`^`), tilde (`~`), wildcards (`*`, `1.2.*`), compound predicates, `||` union clauses, and prerelease opt-in matching.
- `src/registry.mb`: `Registry` storing interned package names, `Release` records with `yanked` flags, `DepSpec` dependency ranges (`List::insert` / `List::remove`), and descending SemVer candidate sorting with closure filters.
- `src/resolver.mb`: Iterative DFS backtracking solver (`resolve_deps`) with `Box<ResolveStats>`, `ResolveStatus` enum, cycle consistency checking, conflict tracking, and `try_selected_rel -> u32 ?! SemVerError`.
- `src/main.mb`: Exercises a nested `const` version probe matrix (`PROBE_VERSIONS`), diamond dependency backtracking, yanked-version skipping, unsatisfiable conflict reporting, and `write_str` with string interpolation.

Features exercised: `List::insert`/`remove`, `Box<ResolveStats>`, payload-free enums, derived `SemVerError`, `T ?! SemVerError`, `is_some`/`is_none`/`is_err`, numeric suffixes (`0u32..4`, `-1i32`), `char as u32`, nested `const` arrays, closures (`borrow fn`), and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/semver-resolver/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/semver-resolver/project.toml
cargo run -p memobits-cli -- run examples/apps/semver-resolver/target/cli/semver-resolver.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/semver-resolver/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 15 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
ranges: expr="^0.2.3 || ^1.2.0" matched=2/4 pre_lt_rel=true
diamond: solved steps=5 backtracks=2 pkgs=[http@1.1.0, auth@1.0.0, crypto@1.4.0]
yanked_skip: solved steps=3 backtracks=0 pkgs=[web@1.0.0, db@1.0.0, logger@1.0.2]
unsat: conflict steps=2 backtracks=2 at=logger
Result: Ok(i32(0))
```
