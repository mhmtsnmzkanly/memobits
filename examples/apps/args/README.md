# args

Getopt-style (`getopt` / `getopt_long`) command-line argument parser supporting short option clusters (`-vv`, `-vn4`, `-ofile`), long options (`--output=val`, `--count 4`), unique long prefix matching, optional arguments (`-c`, `--color=always`), `--` end-of-options, standalone `-`, `Permute` vs. `PosixStop` modes, default flag insertion/removal, and typed `u32` option decoding.

Features exercised: `List<T>` (`insert`, `remove`, `push`, indexing), payload-free enums (`ArgRequirement`, `ParseMode`, `ArgErrorKind`), derived `Error` (`ArgError`), `T ?! E` (`u32 ?! ArgError`), `is_some`/`is_none`/`is_ok`/`is_err`, `const` arrays (`SYSEXIT_CODES`), `char as u32`, numeric suffixes (`0u32`, `0x80u32`), closures (`filter_strings`), and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/args/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/args/project.toml
cargo run -p memobits-cli -- run examples/apps/args/target/cli/args.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/args/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
gnu: verbose=2 output=report.txt color=always count=12 pos=2 mb=1 [alpha.mb, -literal]
posix: verbose=1 output=(none) color=(none) count=4 pos=3 mb=2 [first.mb, -v, second.mb]
missing: error=MissingArgument(token=--output at argv[0] exit=64)
Result: Ok(i32(0))
```
