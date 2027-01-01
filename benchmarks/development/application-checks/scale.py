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
    yield "modules", fanout(10 * n)


def fanout(count):
    modules = {f"unit{i}": f"pub fn value() -> i32 {{ {i} }}\n" for i in range(count - 1)}
    code = [f"use {name};" for name in modules]
    code.append("fn main() -> i32 { var x := 0;")
    code.extend(f"x += {name}::value();" for name in modules)
    modules["main"] = "\n".join(code) + "\nx }\n"
    return modules


def module_fixtures(count):
    """Keep the result of each fully reachable variant equal to sum(range(count - 1))."""
    modules = fanout(count)
    yield "modules", modules
    # Keep the import list and all definitions, but make only main reachable.
    imports = modules["main"].split("fn main", 1)[0]
    yield "imports", {**modules, "main": imports + "fn main() -> i32 { 42 }\n"}

    leaves = range(count - 1)
    code = [f"fn unit{i}() -> i32 {{ {i} }}" for i in leaves]
    code.append("fn main() -> i32 { var x := 0;")
    code.extend(f"x += unit{i}();" for i in leaves)
    yield "monolith", {"main": "\n".join(code) + "\nx }\n"}

    tree = {}
    for i in range(count):
        children = [f"unit{j}" for j in (2 * i + 1, 2 * i + 2) if j < count]
        header = "".join(f"use {child};\n" for child in children)
        value = str(max(0, i - 1)) + "".join(f" + {child}::value()" for child in children)
        signature = "pub fn value" if i else "fn main"
        tree[f"unit{i}" if i else "main"] = header + f"{signature}() -> i32 {{ {value} }}\n"
    yield "tree", tree

    # Make the zero-valued leaf a shared dependency of every direct child.
    shared = fanout(count - 1)
    shared["common"] = "pub fn zero() -> i32 { 0 }\n"
    for i in range(count - 2):
        shared[f"unit{i}"] = f"use common;\npub fn value() -> i32 {{ {i + 1} + common::zero() }}\n"
    yield "shared", shared

    # Every receiver is a distinct module-local type with the same spelling.
    extensions = {"main": imports + "fn main() -> i32 { 42 }\n"}
    for i in leaves:
        extensions[f"unit{i}"] = (
            "type Counter { n: i32 } extend {\n"
            "    fn read(borrow self) -> i32 { self.n }\n"
            "}\n"
            f"pub fn value() -> i32 {{ let c := Counter {{ n: {i} }}; c.read() }}\n"
        )
    yield "extensions", extensions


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
    size = parser.add_mutually_exclusive_group()
    size.add_argument("--units", type=int, default=100)
    size.add_argument("--modules", type=int, help="only graph probes, 4–2000 modules including main")
    parser.add_argument("--rounds", type=int, default=6)
    args = parser.parse_args()
    if not 1 <= args.units <= 100 or args.rounds < 2 or args.rounds % 2:
        parser.error("choose 1–100 units and a positive even number of rounds")
    if args.modules is not None:
        if not 4 <= args.modules <= 2000:
            parser.error("choose 4–2000 modules")
        probes = module_fixtures(args.modules)
        size_info = dict(modules=args.modules)
    else:
        probes = fixtures(args.units)
        size_info = dict(units=args.units)
    with tempfile.TemporaryDirectory() as folder:
        cases = {name: probe(args.tools, Path(folder) / name, sources, args.rounds)
                 for name, sources in probes}
    print(json.dumps(dict(compilers=list(map(digest, args.tools)), **size_info,
                          columns=["wall_ms", "peak_rss_kib"], cases=cases)))


if __name__ == "__main__":
    main()
