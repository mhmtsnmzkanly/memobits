"""Balanced Linux build probes for two release CLIs. Requires GNU time."""
import argparse
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import tempfile
import time


def fixtures(n):
    yield "tiny", {"main": "fn main() -> i32 { 42 }\n"}
    for case in ("functions", "lines", "cfg", "ownership"):
        code = []
        if case == "ownership":
            code.append("fn append(dst: share string, src: borrow string) { dst.push_str(src); }")
        for i in range(n):
            if case == "functions":
                for j in range(99):
                    code.append(f"fn leaf{i}_{j}(x: i32) -> i32 {{ x + {j} }}")
                body = [f"x = leaf{i}_{j}(x);" for j in range(99)]
            elif case == "lines":
                body = ["x += 1;"] * 996
            elif case == "cfg":
                body = [f"if x > {j} {{ x -= 1; }} else {{ x += 2; }}" for j in range(40)]
            else:
                body = ['var text := "a".concat("");', 'let suffix := "b".concat("");']
                body += ["append(text.share(), suffix.borrow());"] * 50
                body.append('if text.starts_with("a") { x += 1; }')
            code.extend([f"fn part{i}(seed: i32) -> i32 {{", "var x := seed;", *body, "x", "}"])
        calls = " ".join(f"x = part{i}(x);" for i in range(n))
        code.append("fn main() -> i32 { var x := 0; " + calls + " x }")
        yield case, {"main": "\n".join(code) + "\n"}
    modules = {f"unit{i}": f"pub fn value() -> i32 {{ {i} }}\n" for i in range(10 * n - 1)}
    code = [f"use {name};" for name in modules]
    code.append("fn main() -> i32 { var x := 0;")
    code.extend(f"x += {name}::value();" for name in modules)
    modules["main"] = "\n".join(code) + "\nx }\n"
    yield "modules", modules


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def probe(tools, root, sources, rounds):
    src = root / "src"
    src.mkdir(parents=True)
    for name, source in sources.items():
        (src / f"{name}.mb").write_text(source)
    manifest = root / "project.toml"
    manifest.write_text('[package]\nname = "stress"\n[host.cli]\nentry = "main::main"\n')
    rss = root / "rss"
    hashes = set()
    samples = [[], []]
    for r in range(-2, rounds):
        for arm in ((1, 0) if r % 2 else (0, 1)):
            out = root / f"{arm}-{r}.wasm"
            command = ["/usr/bin/time", "-f", "%M", "-o", rss, tools[arm], "build",
                       "--core", "--project", manifest, "--output", out]
            start = time.perf_counter_ns()
            subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
            elapsed = time.perf_counter_ns() - start
            hashes.add(digest(out))
            if len(hashes) != 1:
                raise RuntimeError(f"artifact mismatch in {root.name}: {hashes}")
            if r >= 0:
                samples[arm].append([elapsed / 1e6, int(rss.read_text())])
    return dict(sha256=hashes.pop(), modules=len(sources),
                lines=sum(s.count("\n") for s in sources.values()), samples=samples,
                medians=[list(map(median, zip(*arm))) for arm in samples])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", nargs=2, type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("--units", type=int, default=100)
    parser.add_argument("--rounds", type=int, default=6)
    args = parser.parse_args()
    if not 1 <= args.units <= 100 or args.rounds < 2 or args.rounds % 2:
        parser.error("choose 1–100 units and a positive even number of rounds")
    with tempfile.TemporaryDirectory() as folder:
        cases = {name: probe(args.tools, Path(folder) / name, sources, args.rounds)
                 for name, sources in fixtures(args.units)}
    print(json.dumps(dict(compilers=list(map(digest, args.tools)), units=args.units,
                          columns=["wall_ms", "peak_rss_kib"], cases=cases)))


if __name__ == "__main__":
    main()
