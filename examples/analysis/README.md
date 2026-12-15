# Primitive analysis example

Run from the repository root:

```sh
cargo run -p memobits-cli -- check analyze examples/analysis/numeric.mb
```

The example exercises typed parameters, branches, integer limits, mutation,
shadowing, and function calls. Analysis checks the supported source types and
loop-control placement; it does not check ownership or produce Wasm. The
supported subset includes arrays, structs, enums, aliases, matches, and
primitive and aggregate references; unsupported forms receive diagnostics.

For project-wide imports and library roots, use `examples/topics/numeric`:

```sh
cargo run -p memobits-cli -- analyze-project --project examples/topics/numeric/project.toml
cargo run -p memobits-cli -- analyze-project --project examples/topics/numeric/project.toml --lib
```

The ownership example moves an array into a call, reinitializes it during
argument evaluation, and shows that primitive reads are copied implicitly (they
never move):

```sh
cargo run -p memobits-cli -- check ownership examples/analysis/ownership.mb
```

`mb check ownership` checks supported moves, loans and aggregate access.
Copied to `src/main.mb` of a project
whose `[host.cli]` table has `entry = "main::main"`, `mb run --project PATH` prints
`Result: i32(82)`.

`references.mb` exercises primitive share updates, borrow reads, and last-use
release. Check it with `mb check ownership examples/analysis/references.mb`. Internal
primitive references also compile and run: copied to `src/main.mb` of a project
whose `[host.cli]` table has `entry = "main::main"`, `mb run --project PATH` prints
`Result: i32(64)`.
