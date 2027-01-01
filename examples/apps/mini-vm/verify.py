"""Compare identical Core bytes on both engines with Python integer arithmetic."""
import argparse
import hashlib
import json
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

    yield b"F g(x){R x+1;} F f(y){R y+g(y*2)+y;} x=5;R f(9)+x;", 0, 42
    yield b"M m{F f(x){R x*x;}} S p{x,y}; L a[4]; a[1]=2; a[a[1]]=6; p.x=m.f(a[2]); R p.x+a[2]+p.y;", 0, 42
    yield b'L a[2];a[0]=1;W a[0]<6{a[1]=a[1]+a[0];a[0]=a[0]+1;}R a[1];', 0, 15
    yield 'T a="é";R a[0]+a[1];'.encode(), 0, 364
    yield b'T a="\xff"; R 1;', 2, 5
    yield b'T a="x";a[0]=1;R 2;', 8, 8
    yield b'F f(x){R f(x);}R f(2);', 4, 9
    yield b'S p{x,y}; R p.z;', 8, 14
    yield b'F f(x){R x;} F f(y){R y;} R 1;', 8, 15
    yield b'L a[3]; R a[3];', 9, 10
    yield b'L a[3]; a[0-1]=1;R 1;', 9, 8
    yield b'L a[1024]; L b[1]; R 1;', 4, 15
    yield b'M n{ F f(x){R x+1;} } R m.f(3);', 8, 24
    yield b'W 0 {a=1/0;} I 0 {a=z;} R 8*(3+4)-14;', 0, 42
    yield b'F f(x){R x+1;} R f((f(f(39))));', 0, 42
    yield b'T a="'+b'x'*1024+b'"; R a[1023];', 0, 120
    yield (ROOT / "programs/map.mini").read_bytes(), 0, 42
    bootstrap = (ROOT / "programs/bootstrap.mini").read_bytes()
    for text, value in [(b"3+4*9+3", 42), (b"2+3*4", 14), (b"7", 7), (b"2*3*4+8*2", 40)]:
        yield bootstrap.replace(b"3+4*9+3", text), 0, value


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wasm", action="store_true", help="test emitted standalone modules with Node")
    args = parser.parse_args()
    if args.wasm:
        subprocess.run(["bash", "build.sh"], cwd=ROOT, check=True)
        vectors = [(list(data or b"a=0; W a<6 { a=a+1; } R a*7;"), code, number)
                   for data, code, number in programs()]
        subprocess.run(["node", "verify-compiler.mjs"], input=json.dumps(vectors).encode(),
                       cwd=ROOT, timeout=60, check=True)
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
