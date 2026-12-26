# Embedded configuration text

The [portable source package](../../../crates/memobits-core/portable/README.md)
supplies whitespace, token matching and checked JSON integer scanning. Keep
the manifest dependency available at build time. The resulting Wasm runs
without the package or the configuration file.

A bounded JSON reader accepts exactly the two unsigned integer fields `count` and `limit` in either order. It rejects unknown or duplicate keys, malformed syntax, leading zeros, trailing data and i32 overflow. The entry embeds the UTF-8 fixture at compile time and returns the checked sum. This deliberately narrow schema does not support general JSON values or escaped keys.

Run from the repository root with a built `mb`.

```sh
target/debug/mb test --project examples/apps/embedded-config/project.toml
target/debug/mb run --project examples/apps/embedded-config/project.toml
target/debug/mb build --core --project examples/apps/embedded-config/project.toml --output target/embedded-config.wasm
target/debug/mb run target/embedded-config.wasm
```

## Tests

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Core runs both print

```text
Result: i32(42)
```

The project uses fixed allocation and requires no host permissions.
