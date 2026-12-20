# Optional console output

An embedding application can collect completed records through
`host::cli::custom`. Run the [Rust reporter](../../../crates/memobits-runner/README.md)
to see it collect 42 without console access. With the CLI, the program
falls back to `host::cli::io` and reports the count when console access
is granted. It can finish quietly otherwise. The program receives the
same grant throughout the run. An ungranted call returns a Permission
error with code 1 before any host I/O.

From the repository root, run both paths. The first prints only
`Result: Ok(i32(1))`. The second and third use the same built module.

```sh
mb run --project examples/topics/optional-console/project.toml
mb build --core --project examples/topics/optional-console/project.toml --output target/report.wasm
mb run target/report.wasm --allow console
mb run --engine wasmtime target/report.wasm --allow console
```

## Tests

Run `mb test --project examples/topics/optional-console/project.toml`
and repeat with `--allow console`. Both end with the same summary.

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

With an explicit console grant the source and artifact print the same lines.

```text
Host i32: 42
Result: Ok(i32(0))
```
