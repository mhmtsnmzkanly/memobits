"""Independent PNG and zlib checks. Run with release mb on PATH."""
import binascii
import json
import sys
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib

if not __debug__:
    raise SystemExit("Enable assertions")

ROOT = Path(__file__).resolve().parent
MAGIC = b"\x89PNG\r\n\x1a\n"


def word(n):
    return struct.pack(">I", n)


def chunk(tag, data):
    return word(len(data)) + tag + data + word(binascii.crc32(tag + data))


def png(w, h, data, mode=6):
    header = word(w) + word(h) + bytes([8, mode, 0, 0, 0])
    return (MAGIC + chunk(b"IHDR", header) + chunk(b"IDAT", data[:3])
            + chunk(b"IDAT", data[3:]) + chunk(b"IEND", b""))


def rows(w, h):
    stride = w * 4
    raw = bytes((i * 17 + i // stride) % 256 for i in range(stride * h))
    filtered = bytearray()
    for y in range(h):
        filtered.append(y % 5)
        for x in range(stride):
            p = y * stride + x
            a = raw[p - 4] if x >= 4 else 0
            b = raw[p - stride] if y else 0
            c = raw[p - stride - 4] if y and x >= 4 else 0
            paeth = min((a, b, c), key=lambda v: abs(a + b - c - v))
            pred = [0, a, b, (a + b) // 2, paeth][y % 5]
            filtered.append((raw[p] - pred) % 256)
    return word(w) + word(h) + raw, bytes(filtered)


def verify(tool, engine):
    def run(action, data, status=0):
        p = subprocess.run(["mb", "run", tool, "--engine", engine, "--allow",
                            "console,args", "--exit-code", "--", action],
                           input=data, capture_output=True, timeout=30)
        assert p.returncode == status, (action, p.returncode, p.stderr)
        if status:
            assert not p.stdout
        return p.stdout

    w, h = 128, 132
    raw, filtered = rows(w, h)
    for expected, level, strategy in [(0, 0, 0), (1, 6, zlib.Z_FIXED), (2, 6, 0)]:
        stream = zlib.compressobj(level, strategy=strategy)
        z = stream.compress(filtered) + stream.flush()
        assert (z[2] >> 1) & 3 == expected
        assert run("decode", png(w, h, z)) == raw
    encoded = run("encode", raw)
    zero = b"".join(b"\0" + raw[i:i+w*4] for i in range(8, len(raw), w*4))
    packed = encoded[41:-16]
    assert zlib.decompress(packed) == zero
    assert encoded == (MAGIC + chunk(b"IHDR", raw[:8] + bytes([8, 6, 0, 0, 0]))
                       + chunk(b"IDAT", packed) + chunk(b"IEND", b""))
    assert run("decode", encoded) == raw
    small = png(1, 1, zlib.compress(bytes(5)))
    # Dynamic block with HLIT=HDIST=0, HCLEN=0 and four 1-bit
    # code lengths for a tree with room for just two symbols.
    tree = (5 | (0b001001001001 << 17)).to_bytes(4, "little")
    invalid = [
        png(w, h, z[:2] + tree + z[-4:]),
        png(w, h, z[:2] + bytes([5, 0, 0, 0]) + z[-4:]),
        png(w, h, z[:-4] + b"x" + z[-4:]),
        png(w, h, z + z),
        small[:-1], small + b"x", small[:-1] + b"x", small[:33] + small[8:],
        png(0xffffffff, h, z), png(w, h, z, 2), png(w, h, z[:-1]),
        png(w, h, z[:-1] + bytes([z[-1] ^ 1])), png(1, 1, z),
        png(1, 1, zlib.compress(b"\5xxxx")), png(1, 1, zlib.compress(bytes(4))),
        png(w, h, z[:2] + b"\x07" + z[3:]), png(w, h, z[:9] + z[-4:]),
    ]
    for image in invalid:
        run("decode", image, 3)
    run("encode", raw[:-1], 3)
    run("bad", b"", 2)
    print(engine, "stored, fixed, dynamic, five filters, multi-IDAT, roundtrip, 19 refusals")


def fuel(tool, action):
    raw, filtered = rows(48, 35)
    image = png(48, 35, zlib.compress(filtered))
    if action == "encode":
        rows0 = b"".join(b"\0" + raw[i:i+192] for i in range(8, len(raw), 192))
        packed = zlib.compress(rows0, level=0)
        expected = (MAGIC + chunk(b"IHDR", raw[:8] + bytes([8, 6, 0, 0, 0]))
                    + chunk(b"IDAT", packed) + chunk(b"IEND", b""))
        image = raw
    else:
        expected = raw
    low, high = 0, 100_000_000
    while low < high:
        mid = (low + high) // 2
        p = subprocess.run(["mb", "run", tool, "--engine", "wasmi", "--fuel",
                            str(mid), "--allow", "console,args", "--exit-code",
                            "--", action], input=image, capture_output=True, timeout=30)
        if p.returncode == 0:
            assert p.stdout == expected
            high = mid
        else:
            assert b"RE006" in p.stderr, p.stderr
            low = mid + 1
    assert high < 100_000_000
    print(tool, action, "input", len(image), "minimum Wasmi fuel", high)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "png.wasm"
        subprocess.run(["mb", "build", "--core", "--output", path], cwd=ROOT, check=True)
        for name in ("wasmi", "wasmtime"):
            verify(path, name)
        if "--baseline" in sys.argv:
            for action in ("decode", "encode"):
                fuel(Path(sys.argv[sys.argv.index("--baseline") + 1]), action)
                fuel(path, action)


def browser(tmp):
    raw, filtered = rows(48, 35)
    project = tmp / "probe"
    (project / "src").mkdir(parents=True)
    library = (ROOT / "../../libraries/png").resolve()
    (project / "project.toml").write_text(f"""
[package]
name = "pixel_probe"
[host.cli]
entry = "main::main"
permissions.required = ["console"]
[dependencies.png]
type = "source"
path = "{library}"
import = []
memory = "internal"
""")
    (project / "sample.png").write_bytes(png(48, 35, zlib.compress(filtered)))
    (project / "raw.bin").write_bytes(raw)
    (project / "src/main.mb").write_text("""
use png;
use host::cli::io;
fn main() -> i32 ! Error {
    let image := embed_bytes("sample.png");
    let expected := embed_bytes("raw.bin");
    var data: List<u8> = [];
    loop i in 0..image.len() { data.push(image.byte_at(i) ?? 0); }
    let pixels := png::decode(data.borrow());
    assert(pixels.len() == expected.len());
    let encoded := png::encode(pixels.borrow());
    let again := png::decode(encoded.borrow());
    assert(again.len() == expected.len());
    loop i in 0..expected.len() {
        assert(pixels[i] == (expected.byte_at(i) ?? 0));
        assert(again[i] == pixels[i]);
    }
    io::write_str("pixels");
    Ok(0)
}
""")
    tool = tmp / "probe.wasm"
    subprocess.run(["mb", "build", "--core", "--output", tool], cwd=project, check=True)
    (project / "sample.png").unlink()
    (project / "raw.bin").unlink()
    for engine in ("wasmi", "wasmtime"):
        assert subprocess.check_output(["mb", "run", tool, "--engine", engine,
                                        "--allow", "console", "--exit-code"]) == b"pixels"
    desc = json.loads(subprocess.check_output(["mb", "web-descriptor", tool]))
    job = dict(artifact=str(tool), descriptor=desc, samples=2, warmup=1,
               expected="pixels", value=0, workerOnly=False)
    print(desc["sha256"])
    subprocess.run(["node", ROOT / "../../cryptography/benchmarks/browser.cjs"],
                   input=json.dumps(job).encode(), check=True, timeout=60)


if __name__ == "__main__" and "--browser" in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        browser(Path(tmp))
