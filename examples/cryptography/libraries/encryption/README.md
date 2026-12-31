# ChaCha20-Poly1305

This educational implementation follows [RFC 8439, section 2.8](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8).
See the [demo](../../apps/encrypt/README.md) for a source dependency with internal memory.

Both functions take four borrowed byte lists and return `List<u8>?`.

- `seal(key, nonce, aad, plaintext)` returns the ciphertext followed by its 16-byte tag.
- `open(key, nonce, aad, packet)` checks the full tag before decrypting.
  Malformed lengths or failed authentication give `None`.

Use a 32-byte key and a **unique 12-byte nonce for each message under that key**.
Associated data is authenticated and remains visible. The caller supplies it on
both calls. The packet omits the nonce and associated data.

[ChaCha20](src/chacha.mb) uses counter zero for the one-time authentication
key and starts payload processing at one. [Poly1305](src/poly.mb) uses five
26-bit limbs and authenticates padded associated data, padded ciphertext
and both little-endian lengths. The [AEAD wrapper](src/aead.mb) processes
in-memory messages limited by the available guest heap and list length.
It provides no key storage, nonce tracking, memory erasure or verified timing
guarantees. Use audited implementations for real secrets.

## Tests

Run from the repository root. [Test vectors](src/vectors.mb) include
[RFC 8439, section 2.8.2](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8.2)
and an empty-message tag cross-checked with Python cryptography. Negative
tests change each ciphertext and tag byte individually, the nonce and
associated data, and exercise invalid key, nonce and packet lengths.

```sh
mb test --project examples/cryptography/libraries/encryption/project.toml
```

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```
