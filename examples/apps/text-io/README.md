# CLI text input and output

This example echoes UTF-8 text from standard input to standard output, one
Unicode scalar at a time. `read_scalar()` returns the scalar value and uses
`0x110000` as its EOF sentinel. `write_scalar(u32)` writes the encoded scalar
without adding a newline. CR and LF are preserved as separate input scalars.
Invalid or truncated UTF-8 traps with a runtime diagnostic.

For line-oriented input prefer `read_line() -> string?` (see the
[repl](../repl/README.md) and [minisql](../minisql/README.md) examples); this
example keeps `read_scalar` because it shows the scalar API and exact CR/LF
preservation.

Run it with input redirected from a file or pipe:

```sh
cargo run -p memobits-cli -- run --project examples/apps/text-io/project.toml --allow console < input.txt
```

The same declared CLI host capabilities are available to source runs and to
core Wasm and Component artifacts executed with `--allow console`.

## Tests

```sh
mb test --project examples/apps/text-io/project.toml --allow console
```

The source test distinguishes the last Unicode scalar from EOF. The CLI integration tests exercise
EOF, Unicode, CRLF and LF preservation, final unterminated text, invalid UTF-8,
and truncated UTF-8 across the supported execution modes.

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

With no input, the application immediately sees EOF and prints:

```text
Result: i32(0)
```
