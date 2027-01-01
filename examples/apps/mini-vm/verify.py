"""Compare identical Core bytes on both engines with Python integer arithmetic."""
import hashlib
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def programs():
    yield b"", 0, 42
    rng = random.Random(7301)
    for _ in range(24):
        x, y, z = (rng.randrange(1, 1000) for _ in range(3))
        # No source evaluation. Division on positive operands agrees with floor.
        yield f"R {x}*({y}+{z})/{x} + {y}%{z};".encode(), 0, y + z + y % z
    for n in range(12):
        source = f"a=0;b=1;W a<{n} {{a=a+1;I a%2 {{b=b*a;}}}} R b;"
        product = 1
        for i in range(1, n+1, 2):
            product *= i
        yield source.encode(), 0, product
    yield b"x=3;s=0;W x { y=x; W y {s=s+x*y;y=y-1;} x=x-1; } R s;", 0, sum(
        x*y for x in range(1, 4) for y in range(1, x+1))
    yield b"R " + b"1+" * 2046 + b"1;", 0, 2047
    yield b"I 1{" * 64 + b"}"*64 + b"R 2;", 0, 2
    yield b"R " + b"("*128 + b"3" + b")"*128 + b";", 0, 3
    yield b"R 0-2147483647-1;", 0, -(2**31)
    yield b"R 1;" + b" "*4093, 4, 4096
    yield b"R 5;\x00", 2, 4
    yield b"R \xff;", 2, 2
    yield b"R 1+;", 2, 4
    yield b"R a;", 5, 2
    yield b"R 4%0;", 6, 3
    yield b"W 1 {} R 0;", 7, 0
    yield b"R 2147483647+1;", 3, 12
    yield b"R (0-2147483647-1)/(0-1);", 3, 18
    yield b"R " + b"("*129 + b"1" + b")"*129 + b";", 4, 130
    yield b"I 1{"*65 + b"}"*65 + b"R 0;", 4, 256


def main():
    with tempfile.TemporaryDirectory() as temp:
        core = Path(temp) / "mini.wasm"
        subprocess.run(["mb", "build", "--core", "--output", core], cwd=ROOT, check=True)
        print(hashlib.sha256(core.read_bytes()).hexdigest())
        for engine in ("wasmi", "wasmtime"):
            for count, (data, status, number) in enumerate(programs(), 1):
                p = subprocess.run(["mb", "run", core, "--engine", engine,
                                    "--allow", "console", "--exit-code"],
                                   input=data, capture_output=True, timeout=15)
                out = b"" if status else f"{number}\n".encode()
                err = f"error {status} at {number}\n".encode() if status else b""
                if (p.returncode, p.stdout, p.stderr) != (status, out, err):
                    raise ValueError((engine, data[:80], status, number, p))
            print(engine, count, "programs passed")


if __name__ == "__main__":
    main()
