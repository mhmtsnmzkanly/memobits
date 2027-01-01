"""Exercise release compatibility without changing the checkout."""
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

MB = os.getenv("MB", "mb")
LIB = '[package]\nname = "codec"\nversion = "0.1.0"\n[exports]\nstep = "codec::step"\n'
APP = '[package]\nname = "reader"\nversion = "0.1.0"\n[host.cli]\nentry = "main::main"\n'


def dep(name="codec", mode="internal"):
    binary = mode == "binary"
    return (f'[dependencies.{name}]\ntype = "{"binary" if binary else "source"}"\n'
            f'path = "../{name}{".wasm" if binary else ""}"\nimport = []\n'
            f'memory = "{"isolated" if binary else mode}"\n')


def mb(*args, reject=None, data="", cache_hit=None):
    p = subprocess.run([MB, *args], input=data, text=True, capture_output=True, timeout=30)
    if reject is None and p.returncode == 0:
        if cache_hit is not None:
            require(("Build cache hit." in p.stderr) == cache_hit, (args, p.stderr))
        return p.stdout
    if reject and p.returncode == 1 and re.search(reject, p.stderr):
        return p.stderr.splitlines()[0]
    raise RuntimeError(f"{args}: {p.returncode} {p.stdout} {p.stderr}")


def write(root, file, value):
    path = root / file
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(value)
    return path


def client(root, expr, mode="internal", prefix="", name="codec"):
    write(root, "reader/src/main.mb", f"use {name};\nfn inc(n: i32) -> i32 {{ n + 1 }}\n"
          f"fn main() -> i32 ! Error {{ {prefix} Ok({expr}) }}\n")
    return write(root, "reader/project.toml", APP + dep(name, mode))


def check(path, expected):
    for engine in ("wasmi", "wasmtime"):
        result = mb("run", path, "--engine", engine).strip()
        if result != f"Result: Ok(i32({expected}))":
            raise ValueError(result)


def matrix(root):
    rows = {
        "scalar": ("x: i32", "i32", "x + 1", "codec::step(1)"),
        "owned": ("x: List<i32>", "List<i32>", "x", "codec::step(a).len() as i32"),
        "borrow": ("x: borrow List<i32>", "i32", "x.len() as i32", "codec::step(a.borrow())"),
        "optional": ("x: i32", "List<i32>?", "Some([x,x])", "codec::step(1)"),
        "combined": ("x: borrow List<i32>", "List<i32>?", "Some([1,2])", "codec::step(a.borrow())"),
        "nested": ("x: List<List<i32>>", "List<List<i32>>", "x", "codec::step([[1],[2]]).len() as i32"),
        "callback": ("f: fn(i32) -> i32", "i32", "f(1)", "codec::step(inc)"),
    }
    for label, (arg, ret, body, expr) in rows.items():
        base = root / label
        lib = write(base, "codec/project.toml", LIB)
        write(base, "codec/src/codec.mb", f"pub fn step({arg}) -> {ret} {{ {body} }}\n")
        if ret.endswith("?"):
            expr = "match " + expr + " { Some(v) => v.len() as i32, None => 0, }"
        for mode in ("internal", "isolated", "binary"):
            m = client(base, expr, mode, "let a: List<i32> = [1,2];")
            out = base / (mode + ".wasm")
            denial = {"optional": "primitive payload", "combined": "owned scalar",
                      "callback": "function values"}.get(label) if mode != "internal" else None
            reject = "LE900.*" + denial if denial else None
            if mode == "binary":
                result = mb("build", "--core", "--lib", "--project", lib,
                            "--output", base / "codec.wasm", reject=reject)
            if mode != "binary" or not reject:
                result = mb("build", "--core", "--project", m, "--output", out, reject=reject)
            if not reject:
                check(out, 2)
            print(label, mode, result if reject else out.stat().st_size)


def prepare(base, version, modern=False):
    write(base, "codec/project.toml", LIB.replace("0.1.0", {"A":"0.1.0","B":"0.1.1","C":"0.2.0"}[version]))
    body = {"A":"x: i32) -> i32 { x + 1 }", "B":"x: i32) -> i32 { x + 2 }",
            "C":"x: i32, y: i32) -> i32 { x + y }"}[version]
    write(base, "codec/src/codec.mb", "pub fn step(" + body + "\n")
    return client(base, "codec::step(1,3)" if modern else "codec::step(1)")


def release(base, version, modern=False):
    manifest = prepare(base, version, modern)
    project = ["--project", manifest]
    if modern != (version == "C"):
        print("incompatible", version, mb("build", "--core", *project, reject="TE010"))
        return
    if version == "B":
        print("stale", mb("lock", "--check", *project, reject="PE003"))
        diff = json.loads(mb("lock", "--diff", *project))
        require(len(diff["dependencies"]) == 1 and diff["root"] is None, "unexpected graph change")
        edge = diff["dependencies"][0]
        require(edge["after"] == dict(edge["before"], target={"name": "codec", "version": "0.1.1"}), "upgrade")
        print("diff", diff)
    mb("lock", *project)
    mb("lock", "--check", *project)
    for target, flags in (("core", ["--core"]), ("component", [])):
        out = base / (target + ".wasm")
        mb("build", "--locked", *flags, *project, "--output", out)
        if flags:
            check(out, "ABC".index(version) + 2)
        else:
            require(mb("run", out).strip() == f"Result: Ok(i32({2 + 'ABC'.index(version)}))", target)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def negatives(root):
    for case, error in {"missing": "PE001", "rename": "PE003.*lock", "alias": "PE003.*lock",
                        "cycle": "PE003.*cycle", "broken": "PE002"}.items():
        base = root / case
        m = prepare(base, "A")
        mb("lock", "--project", m)
        if case == "missing":
            (base / "codec/project.toml").unlink()
        elif case == "rename":
            write(base, "codec/project.toml", LIB.replace('"codec"', '"other"'))
        elif case == "alias":
            m.write_text(m.read_text() + dep("second").replace("../second", "../reader/../codec"))
        elif case == "cycle":
            write(base, "codec/project.toml", LIB + dep())
        else:
            write(base, "reader/memobits.lock", "bad")
        out = base / "failed.wasm"
        print(case, mb("build", "--core", "--locked", "--project", m, "--output", out, reject=error))
        require(not out.exists(), case)


def upgrades(root):
    a, b = root / "A", root / "B"
    release(a, "A")
    current = root / "current"

    def activate(version, expected):
        candidate = root / "pending"
        candidate.symlink_to(version)
        candidate.replace(current)
        mb("lock", "--check", "--project", current / "reader/project.toml")
        check(current / "core.wasm", expected)
        print("active", version.name, expected)

    activate(a, 2)
    shutil.copytree(a, b)
    release(b, "B")
    check(current / "core.wasm", 2)
    activate(b, 3)
    activate(a, 2)
    other = root / "rebuild"
    release(other, "A")
    for path in other.rglob("*.mb"):
        os.utime(path, (1000000000, 1000000000))
    for warm in (False, True):
        for flags, target in [(["--core"], "core.wasm"), ([], "component.wasm")]:
            mb("build", "--project", other / "reader/project.toml", "--locked",
               "--cache-dir", other / "cache" / target, *flags, "--output", other / target, cache_hit=warm)
        for item in a.glob("*.*"):
            require(item.read_bytes() == (other / item.name).read_bytes(), item.name)
            print(item.name, hashlib.sha256(item.read_bytes()).hexdigest())
    release(root / "C", "C", True)
    release(root / "old", "C")
    release(root / "new", "A", True)


def libraries(root):
    repo = Path(__file__).resolve().parents[3] / "examples/cryptography"
    for name in ("checksums", "encoding"):
        shutil.copytree(repo / "libraries" / name, root / name, ignore=shutil.ignore_patterns("target"))
    for app, flags, expect in [("checksum", ["--allow", "console"], "adler32 00420042"),
                               ("encode", ["--allow", "console,args", "--", "encode", "hex"], "41")]:
        out = root / (app + ".wasm")
        mb("build", "--core", "--project", repo / "apps" / app / "project.toml", "--output", out)
        for engine in ("wasmi", "wasmtime"):
            lines = mb("run", out, "--engine", engine, "--exit-code", *flags, data="A").splitlines()
            require(expect in lines, lines)
    m = client(root, "checksums::adler32(x.borrow()) as i32", prefix="let x: List<u8> = [65];",
               name="checksums")
    for stage in ("single", "unused", "both"):
        if stage == "unused":
            m.write_text(m.read_text() + dep("encoding"))
        if stage == "both":
            write(root, "reader/src/main.mb", """use checksums;
use encoding;
use encoding::Format;
fn main() -> i32 ! Error {
    let x: List<u8> = [52,49];
    let Some(bytes) := encoding::decode(x.borrow(), Format::Hex) else { return Ok(0); };
    Ok(checksums::adler32(bytes.borrow()) as i32)
}
""")
        out = root / f"{stage}.wasm"
        mb("build", "--core", "--project", m, "--function-names", "--output", out)
        check(out, 4325442)
        report = json.loads(mb("size", out, "--json"))
        data = out.read_bytes()
        parts = [(s["kind"], data[s["offset"]:s["offset"] + s["total_bytes"]]) for s in report["sections"]]
        print(stage, len(data), [(kind, len(part)) for kind, part in parts])
        payload = [pair for pair in parts if pair[0] != "custom"]
        if stage == "single":
            baseline = payload
        if stage == "unused":
            require(payload == baseline, "unused dependency changed standard sections")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        matrix(root)
        negatives(root)
        upgrades(root)
        libraries(root)
