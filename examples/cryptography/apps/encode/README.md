# Encoding CLI

The [encoding library](../../libraries/encoding/README.md) takes raw bytes.
Run these commands from the repository root. With only console granted, the
program demonstrates Base64 on `123456789` and ignores stdin. Without the
`args` grant even supplied arguments are invisible, so this demo returns
status 2 with `--exit-code`. Grant `args` to read stdin until EOF.
Use `printf` to avoid adding a newline.

```sh
p=examples/cryptography/apps/encode/project.toml
mb run --project "$p" --allow console
printf 'foo' | mb run --project "$p" --allow console,args --exit-code -- encode base32
printf 'Zm9v' | mb run --project "$p" --allow console,args --exit-code -- decode base64
```

Choose `encode` or `decode` followed by `hex`, `base32`, `base58`, `base64`
or `base64url`. Encoding writes ASCII. Decoding writes raw bytes. Both omit
the trailing newline so the output can feed another command. Use `--exit-code`
to suppress the runner result line. The examples print `MZXW6===` and `foo`. Input is buffered up to
1 MiB, or 4096 bytes for Base58. The returned number reports
invalid arguments (2), excess input (3) or invalid encoding (4).

## Tests

```sh
mb test --project examples/cryptography/apps/encode/project.toml --allow console
```

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

With console alone the demo prints

```text
Demo only. Base64 of 123456789 is MTIzNDU2Nzg5
Result: Ok(i32(2))
```

## Independent binary checks

With Python 3 and `mb` on PATH, compare both directions against Python's
standard encoders and a whole-integer Base58 reference. The checker also
exercises inputs crossing the 1024-byte read boundary and verifies that
invalid input produces no partial stdout. It checks the demo status with
argument access denied, including when a command was supplied.

```sh
python3 examples/cryptography/apps/encode/verify.py
```
