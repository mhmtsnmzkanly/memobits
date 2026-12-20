# Core-only project

This program uses arrays and static strings. It needs no allocator. The
manifest disables memory growth. For a program that uses a reusable List
pool with the same setting, see [fixed-list](../fixed-list/README.md).

| Module | Shows | Result | Tests |
|---|---|---|---|
| `src/checksum.mb` | a loop over a fixed `array<u8, 6>` with `u32` arithmetic | 57895 | 1 |
| `src/text.mb` | read-only `string` operations on literals (`len`, `byte_at`, `starts_with`, `ends_with`, `find`, `split_next`, local and returned `view`) | 6 | 4 |
| `src/main.mb` | an enum and `match`, and `main` adding the three results | 57911 | 1 |

[Digit counting](src/text.mb) uses `loop let Some(byte)` until `byte_at`
reaches the end. Only `48..=57` counts as an ASCII digit. The boundary
test uses `/09:` to include the characters immediately outside the range.

This example itself needs no heap. With `allocator = "fixed"`, `concat`, `push_str`,
`slice`, `to_utf8_string` and runtime string interpolation can use the
configured reusable fixed-memory pool; they trap if an allocation cannot fit.
They do not grow linear memory. The [guide](../../guide/src/text.mb)
shows string operations with a growable heap.

```sh
cargo run -p memobits-cli -- run --project examples/topics/core-only/project.toml
cargo run -p memobits-cli -- build --core --project examples/topics/core-only/project.toml
cargo run -p memobits-cli -- run examples/topics/core-only/target/cli/core-only.wasm
```

## Tests

`test fn` items check this project; `mb test` runs each one in a fresh instance.

```sh
cargo run -p memobits-cli -- test --project examples/topics/core-only/project.toml
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Result: Ok(i32(57911))
```
