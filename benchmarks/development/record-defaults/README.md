# Packet batches with owned record defaults

From the repository root, run the three guest tests and the application.

```sh
mb test --project benchmarks/development/record-defaults/project.toml
mb run --project benchmarks/development/record-defaults/project.toml
```

[pack](src/packets.mb) counts the bytes a sender can transmit in order.
Each packet costs its payload size plus a header. The first packet that
does not fit ends the batch, even if a later packet would fit.

[The caller](src/main.mb) gives each batch a 30-byte budget. Both modules
define a private `payloads()` function with a different result.

| Call | Payloads in bytes | Header | Accepted bytes |
| --- | --- | --- | --- |
| Omitted batch, constructed in the declaration module | 5, 11, 2, 19, 1 | 2 | 7 + 13 + 4 = 24 |
| Named override, constructed by the caller | 6, 6, 11 | 3 | 9 + 9 = 18 |

Each call consumes a record owning a fresh `List<u32>`. The program checks
both results on every one of 2,048 rounds and returns `Result: i32(42)`.
The payload lengths alone occupy 32 bytes per round, or 65,536 bytes across
all rounds. The [manifest](project.toml) allows one fixed heap page, so the
allocator must reuse storage as the Lists drop.

The [engine matrix](../../../docs/compiler/tools/v3-matrix.sh) builds one
Core file per workload for Wasmi, Wasmtime, Chromium and a dedicated Worker.
The application uses no host imports.
