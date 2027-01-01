"""Compare two release compilers using the optional local application fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time


def run(cwd, *args):
    return subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          check=True).stdout


def digest(path):
    data = path.read_bytes()
    return len(data), hashlib.sha256(data).hexdigest()


def build(root, mb, name, project, output):
    path = root / name
    start = time.perf_counter_ns()
    run(path, mb, "build", "--lib", "--core", "--strip", "--project",
        project + "/project.toml", "--output", output)
    return (time.perf_counter_ns() - start) / 1e6


def stage(root, source, mb):
    for name in ("rgb-studio", "gelgit-v2"):
        shutil.copytree(source / name, root / name)
    rgb = root / "rgb-studio"
    for project in ("allrgb", "smoke"):
        shutil.copyfile(rgb / "metrics/src/main.mb", rgb / project / "src/metrics.mb")
    for project in ("probe", "glass", "vector"):
        shutil.copyfile(rgb / "sdk/canvas.mb", rgb / project / "src/canvas.mb")
    shutil.copyfile(rgb / "art/src/math.mb", rgb / "vector/src/math.mb")
    shutil.copyfile(rgb / "patterns.json", rgb / "ui/patterns.json")
    result = {}
    for project in ("allrgb", "art", "smoke", "glass", "vector", "metrics", "probe", "ui"):
        output = f"js/{project}.wasm"
        build(root, mb, "rgb-studio", project, output)
        result[project] = digest(rgb / output)
    game = root / "gelgit-v2"
    run(game, mb, "test", "--project", "game/project.toml")
    build(root, mb, "gelgit-v2", "game", "site/gelgit2.wasm")
    result["gelgit2"] = digest(game / "site/gelgit2.wasm")
    return result


def pixel_hashes(rgb, patterns):
    # Instrument a disposable copy outside the timing/RSS samples.
    driver = (rgb / "tools/bench.cjs").read_text()
    marker = "return [id,elapsed,Math.round(out.genMs),out.pages||0];"
    if driver.count(marker) != 1:
        raise ValueError("RGB benchmark no longer matches the pixel probe")
    probe = rgb / "tools/frame-probe.cjs"
    probe.write_text(driver.replace(marker, """
        const hash = await crypto.subtle.digest("SHA-256", out.buffer);
        return [id, Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2,"0")).join("")];
    """))
    lines = run(rgb, "node", probe, *patterns).splitlines()[1:]
    if [line.split(",")[0] for line in lines] != patterns:
        raise ValueError("incomplete pixel checks")
    frames = {key: digest for key, digest, _rss in (line.split(",") for line in lines)}
    if any(len(bytes.fromhex(value)) != 32 for value in frames.values()):
        raise ValueError("invalid pixel hash")
    return frames


def measure(args, temp):
    tools = [p.resolve(strict=True) for p in (args.before, args.after)]
    roots = [temp / name for name in ("before", "after")]
    rows = [{"compiler": digest(mb), "artifacts": stage(root, args.fixtures, mb),
             "build_ms": {"gelgit2": [], "art": []}, "rgb": {}}
            for root, mb in zip(roots, tools)]
    if args.check_pixels:
        for row, root in zip(rows, roots):
            row["pixel_sha256"] = pixel_hashes(root / "rgb-studio", args.patterns)
        if rows[0]["pixel_sha256"] != rows[1]["pixel_sha256"]:
            raise ValueError("RGB pixel mismatch")
    for n in range(-4, 16):
        for i in (n % 2, 1 - n % 2):
            for key, name, project, path in (
                ("gelgit2", "gelgit-v2", "game", "site/gelgit2.wasm"),
                ("art", "rgb-studio", "art", "js/art.wasm")
            ):
                elapsed = build(roots[i], tools[i], name, project, path)
                if digest(roots[i] / name / path) != rows[i]["artifacts"][key]:
                    raise ValueError("non-deterministic build")
                if n >= 0:
                    rows[i]["build_ms"][key].append(elapsed)
    for i in range(2):
        game = roots[i] / "gelgit-v2"
        for suffix in ("wasm", "json"):
            path = f"gelgit2.{suffix}"
            shutil.copyfile(roots[1 - i] / "gelgit-v2/site" / path,
                            game / "evidence/baseline" / path)
        # Each run compares every word of the old and new simulation state.
        # Reverse the two sides so both versions get the batched measurements.
        data = json.loads(run(game, "node", "tools/compare.cjs"))
        if data["ticks"] != 38436 or data["checks"] != 768:
            raise ValueError("incomplete replay")
        rows[i]["gelgit"] = data
    for n in range(args.pairs):
        for i in (n % 2, 1 - n % 2):
            samples = run(roots[i] / "rgb-studio", "node", "tools/bench.cjs",
                          *args.patterns).splitlines()[1:]
            if [s.split(",")[0] for s in samples] != args.patterns:
                raise ValueError("incomplete RGB samples")
            for sample in samples:
                key, *values = sample.split(",")
                if len(values) != 4:
                    raise ValueError("unexpected RGB benchmark format")
                rows[i]["rgb"].setdefault(key, []).append(list(map(int, values)))
    for row in rows:
        row["rgb_medians"] = {key: list(map(statistics.median, zip(*samples)))
                              for key, samples in row["rgb"].items()}
        row["build_medians"] = {key: statistics.median(samples)
                                for key, samples in row["build_ms"].items()}
    print(json.dumps(dict(zip(("before", "after"), rows)), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--check-pixels", action="store_true",
                        help="compare full frame hashes for deterministic patterns separately")
    parser.add_argument("--fixtures", type=Path, default=Path(".local-design"))
    parser.add_argument("--pairs", type=int, default=4)
    parser.add_argument("--patterns", nargs="+", default=[
        "sequential", "mirror_tiles", "random_grid_lines", "photo_grid_lines",
        "truchet_halftone", "quadtree_mosaic", "allrgb_photo"])
    options = parser.parse_args()
    if options.pairs < 2 or options.pairs % 2:
        parser.error("use an even number of pairs, at least two")
    with tempfile.TemporaryDirectory() as directory:
        measure(options, Path(directory))
