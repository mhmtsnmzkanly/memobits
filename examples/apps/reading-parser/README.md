# Sensor reading parser

The [portable decimal scanner](../../../crates/memobits-core/portable/src/text.mb)
accepts leading zeros and reports the offset of the first overflowing digit.
This application maps its errors into the existing reading error codes.

Parse a bounded batch of UTF-8 sensor records such as `温度=12` and
`pressure=18`. Each nonempty label is followed by `=` and one or more
ASCII decimal digits. LF and CRLF end records, and the final record may
omit the ending. An empty batch sums to zero. The batch limit is 64 bytes.

The parser returns the sum as an i32 or a typed error with a byte offset.
Error codes 1 through 6 mean size, label, decimal, overflow, line ending
and invalid UTF-8. Both individual readings and the sum are checked for
overflow. Raw packets use a fixed byte array and a logical length. The
UTF-8 view validates the successful path without allocating. On failure,
the checked view supplies the offending byte offset.

The first implementation used an explicit decimal limit and repeated
the byte lookup in the label loop. Checked multiplication and addition
now express the overflow checks directly, and each label byte is read
once. Byte access still returns an option, so the local helper supplies
an out-of-range sentinel for the end of input. The checked view writes
validation status into a reusable `Utf8Error` record,
so the error path obtains the offset without validating the range again.

Run from the repository root with a built `mb`.

```sh
target/debug/mb test --project examples/apps/reading-parser/project.toml
target/debug/mb run --project examples/apps/reading-parser/project.toml
target/debug/mb build --core --project examples/apps/reading-parser/project.toml --output target/reading-parser.wasm
target/debug/mb run target/reading-parser.wasm
```

## Tests

The test report ends with

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Core runs both print

```text
Result: i32(42)
```

The entry uses a deterministic sample and requires no host capabilities.
The packet validation tests exercise malformed UTF-8, invalid lengths,
decimal overflow and aggregate overflow.
