"""Check raw stdin and stdout with a temporary Core artifact."""

import base64
import subprocess
import tempfile
from pathlib import Path


def base58(data):
    alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    number = int.from_bytes(data, "big")
    digits = bytearray()
    while number:
        number, digit = divmod(number, 58)
        digits.append(alphabet[digit])
    return b"1" * (len(data) - len(data.lstrip(b"\0"))) + digits[::-1]


def verify(artifact):
    def check(action, name, data, expected, status=0):
        result = subprocess.run(
            ["mb", "run", artifact, "--allow", "console,args", "--exit-code", "--", action, name],
            input=data, capture_output=True, timeout=60,
        )
        if (result.returncode != status or result.stdout != expected
                or bool(result.stderr) != bool(status)):
            raise RuntimeError(
                f"{action} {name} with {len(data)} bytes returned {result.returncode}, "
                f"stdout={result.stdout[:80]!r}, stderr={result.stderr[:256]!r}"
            )

    for tokens in ([], ["--", "encode", "hex"]):
        result = subprocess.run(
            ["mb", "run", artifact, "--allow", "console", "--exit-code", *tokens],
            input=b"abc", capture_output=True, timeout=60,
        )
        demo = b"Demo only. Base64 of 123456789 is MTIzNDU2Nzg5\n"
        if result.returncode != 2 or result.stdout != demo or result.stderr:
            raise RuntimeError(f"Unexpected console-only demo result {result!r}")

    formats = {
        "hex": lambda data: data.hex().encode(),
        "base32": base64.b32encode,
        "base58": base58,
        "base64": base64.b64encode,
        "base64url": lambda data: base64.urlsafe_b64encode(data).rstrip(b"="),
    }
    for name, encode in formats.items():
        for size in (0, 1, 2, 3, 4, 5, 256, 1023, 1024, 1025):
            data = (bytes(range(256)) * 5)[:size]
            encoded = encode(data)
            check("encode", name, data, encoded)
            check("decode", name, encoded, data)
    check("decode", "base64", b"Zm9vZh==", b"", 4)
    check("encode", "base58", bytes(4097), b"", 3)
    check("encode", "unknown", b"", b"", 2)


if __name__ == "__main__":
    project = Path(__file__).with_name("project.toml")
    with tempfile.TemporaryDirectory() as folder:
        wasm = Path(folder) / "encode.wasm"
        subprocess.run(["mb", "build", "--core", "--project", project, "--output", wasm], check=True)
        verify(wasm)
    print("All encoding and decoding checks passed.")
