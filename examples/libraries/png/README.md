# Bounded RGBA and zlib example

Use a source dependency with internal memory as in the
[converter](../../data/png-tool/project.toml). All processing is Memobits.
The existing [checksum package](../../cryptography/libraries/checksums)
supplies CRC-32 and Adler-32. Run `mb check --lib` in this directory.

| Call | Contract |
| --- | --- |
| `png::decode(bytes.borrow())` | Returns width and height as two big-endian u32 values followed by row-major RGBA8 bytes. |
| `png::encode(raw.borrow())` | Accepts that same layout. Returns a PNG with filter zero, one IDAT and stored blocks. |
| `png::store(bytes.borrow())` | Returns a zlib stream, splitting stored DEFLATE blocks at 65,535 bytes. Input up to 1 MiB. |
| `png::inflate(z.borrow(), limit, out.share())` | Requires an empty output list and a limit up to 1 MiB. On false discard any partial output. Validates the wrapper, window, output bound, final offset and Adler checksum. |

List-returning functions use an empty list for failure. PNG input and zlib
input are capped at 2 MiB. Each dimension must be between 1 and 65,535,
with `height * (1 + 4 * width) <= 1048576`. The decoder accepts only
IHDR, contiguous IDAT chunks and IEND in order, with valid CRCs, depth 8,
color type 6, no interlace and filters 0–4. It rejects ancillary chunks,
including common metadata. It handles stored, fixed and dynamic blocks,
overlapping back-references and a window up to 32 KiB. The writer does
no match search. It trades compression for simple bounded block storage.

This example buffers the entire input, concatenated IDAT,
filtered rows and output. Limits constrain individual logical sizes.
Capacity growth and scratch space can increase peak memory. Reserve
refusal and malformed input share the failure path. Retain engine fuel
and host time limits for expensive streams. The guest has no cancellation
points or streaming input API. The [checks](../../data/png-tool/README.md)
use a trusted Worker fixture. No production image compatibility claim.

Format references include [PNG](https://www.w3.org/TR/png-3/),
[zlib](https://www.rfc-editor.org/rfc/rfc1950) and
[DEFLATE](https://www.rfc-editor.org/rfc/rfc1951).

Decoding checks CRCs over a borrowed range including the four-byte chunk
type. The previous decoder copied each such range into a reusable list.
On the 649-byte, four-chunk fixture this removes 609 copied bytes and
one scratch list. The encoder borrows its output range after writing the
type and payload, then appends the checksum once the borrow ends. This
saves three temporary lists and 6,791 copied bytes on the corresponding
6,728-byte raw input. These counts describe logical copies, excluding
allocator activity. The converter shrank from 55,856 to 54,490 Core bytes.
The minimum passing Wasmi fuel fell from 20,919,782 to 19,829,974 on the
same 48 × 35 decode. Encode fell from 16,667,704 to 16,251,357. This measures fuel under the local release runtime,
not elapsed time. To compare another build, retain the previous converter
Core artifact and its adjacent metadata, then run
`python3 verify.py --baseline /absolute/path/to/previous.wasm` in the
converter directory.
