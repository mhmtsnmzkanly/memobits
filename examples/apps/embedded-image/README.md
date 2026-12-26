# Embedded binary image

The program embeds a 1×1 PNG and sums every byte, including NUL and non-UTF-8 bytes. The expected checksum 4282 was independently computed with Python `sum(Path("assets/pixel.png").read_bytes())` from the project directory.

Run from the repository root with a built `mb`.

```sh
target/debug/mb test --project examples/apps/embedded-image/project.toml
target/debug/mb run --project examples/apps/embedded-image/project.toml
target/debug/mb build --core --project examples/apps/embedded-image/project.toml --output target/embedded-image.wasm
target/debug/mb run target/embedded-image.wasm
```

## Tests

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Core runs both print

```text
Result: i32(4282)
```

The project uses fixed allocation and requires no host permissions.
