"""Check outputs and measure trusted Memobits samples, one project at a time."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
BASE = "fb46f89985466d9af88cc6017053aece4f48792e"
PREVIOUS = "f04203cc3a7aac80b231d71cc3414444323d8a56"
SHORT = ("before", "after", "direct")
OLD = ("hashing", "crc-base64", "prng-harness")
APPS = ("authenticate", "password", "encrypt")
DIGESTS = {
    "sha224": "Sha224", "sha256": "Sha256", "sha384": "Sha384", "sha512": "Sha512",
    "sha512_224": "Sha512_224", "sha512_256": "Sha512_256",
    "sha3_224": "Sha3_224", "sha3_256": "Sha3_256", "sha3_384": "Sha3_384", "sha3_512": "Sha3_512",
    "shake_128": "Shake128", "shake_256": "Shake256",
    "blake2s": "Blake2s", "blake2b": "Blake2b", "blake3": "Blake3",
    "md5": "LegacyMd5", "sha1": "LegacySha1",
}
# Public BLAKE3 cases. Each fits in one pattern block (period 251).
BLAKE3 = {
    0: "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
    1023: "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11",
    1024: "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7",
    1025: "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444",
    4096: "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969",
}
LIBS = {"before": None, "after": "hashing", "crc32": "checksums",
        "direct": "hashing", "stream": "hashing",
        "base64": "encoding", "xorshift32": "random", **dict.fromkeys(DIGESTS, "hashing")}
BATCH = 256
FUEL = 100_000_000_000
MIB = 1 << 20


def sha(data):
    return hashlib.sha256(data).hexdigest()


def command(*args, refusal=None, data=b""):
    start = time.perf_counter_ns()
    result = subprocess.run(args, input=data, capture_output=True, timeout=300)
    ms = (time.perf_counter_ns() - start) / 1e6
    if refusal and result.returncode and refusal in result.stderr and not result.stdout:
        return None, ms
    if result.returncode or result.stderr or refusal:
        raise RuntimeError(f"{args!r} exited {result.returncode}: {result.stderr!r} {result.stdout[:256]!r}")
    return result.stdout, ms


def snapshot(path, revision, folder):
    names, _ = command("git", "-C", HERE.parents[2], "ls-tree", "-r", "--name-only", revision, folder)
    for name in names.decode().splitlines():
        destination = path / Path(name).relative_to(folder)
        destination.parent.mkdir(exist_ok=True, parents=True)
        destination.write_bytes(command("git", "-C", HERE.parents[2], "show", f"{revision}:{name}")[0])


def reference(case, size):
    if case == "blake3":
        return BLAKE3[size]
    if case in SHORT:
        return sha(b"a" * size)
    if case == "xorshift32":
        state = 1
        for _ in range(size):
            state ^= (state << 13) & 0xffffffff
            state ^= state >> 17
            state ^= (state << 5) & 0xffffffff
        return f"{state:08x}"
    block = bytes(range(256)) * 16
    count, tail = divmod(size, len(block))
    if case == "base64":
        return base64.b64encode(block * count + block[:tail]).decode()
    if case == "crc32":
        crc = 0
        for _ in range(count):
            crc = zlib.crc32(block, crc)
        return f"{zlib.crc32(block[:tail], crc):08x}"
    digest = hashlib.new("sha256" if case == "stream" else case, usedforsecurity=False)
    for _ in range(count):
        digest.update(block)
    digest.update(block[:tail])
    if case.startswith("shake_"):
        return digest.hexdigest(32 if case == "shake_128" else 64)
    return digest.hexdigest()


def project(path, case, size, previous=False):
    if case in OLD:
        snapshot(path, BASE, f"examples/apps/{case}")
    if case in OLD or case in APPS:
        section = (path / "README.md").read_text().split("## Expected output")[1]
        return section.split("```text\n")[1].split("```")[0]
    src = path / "src"
    if case == "before":
        snapshot(path, BASE, "examples/apps/hashing")
    src.mkdir(exist_ok=True)
    driver = "digest" if case in DIGESTS else case
    shutil.copy(HERE / "guest" / f"{driver}.mb", src / "main.mb")
    shutil.copy(HERE / "guest/common.mb", src)
    config = f"pub const SIZE: u32 = {size};\n"
    config += f"pub const PERIOD: u32 = {251 if case == 'blake3' else 256};\n"
    if case in DIGESTS:
        config = "use hashing::Algorithm;\n" + config
        config += f"pub fn algorithm() -> Algorithm {{ Algorithm::{DIGESTS[case]} }}\n"
    elif case in SHORT:
        config += f'pub const TEXT: string = "{"a" * size}";\npub const REPEAT: u32 = {BATCH};\n'
    (src / "config.mb").write_text(config)
    manifest = """[package]
name = "measurement"
version = "0.1.0"

[host.cli]
entry = "main::main"
allocator = "fixed"
fixed_heap_pages = 4
permissions.required = ["console"]
"""
    if library := LIBS[case]:
        if previous:
            snapshot(path / library, PREVIOUS, "examples/cryptography/libraries/hashing")
        else:
            shutil.copytree(HERE.parent / "libraries" / library, path / library,
                            ignore=shutil.ignore_patterns("target"))
        alias = "rng" if library == "random" else library
        manifest += f"""
[dependencies.{alias}]
type = "source"
path = "{library}"
import = []
memory = "internal"
"""
    (path / "project.toml").write_text(manifest)
    return reference(case, size) + "Result: Ok(i32(0))\n"


def checked(args, expected, fuel):
    out, ms = command(*args, "--allow", "console", "--fuel", str(fuel))
    if out != expected:
        raise ValueError(f"{args!r} transcript mismatch: {out[:256]!r} expected {expected[:256]!r}")
    return ms


def minimum_fuel(args, expected):
    # Find the transition between a metering error and a complete transcript.
    low, high = 1, FUEL
    while low + 1 < high:
        mid = (high + low) // 2
        run = subprocess.run([*args, "--allow", "console", "--fuel", str(mid)],
                             capture_output=True, timeout=300)
        if run.returncode and b"RE006" in run.stderr:
            low = mid
        elif not run.returncode and not run.stderr and run.stdout == expected:
            high = mid
        else:
            raise RuntimeError(run)
    return high


def core_sections(mb, artifact):
    details = json.loads(command(mb, "size", artifact, "--json")[0])
    section, = [s for s in details["sections"] if s["kind"] == "code"]
    start = section["offset"]
    return artifact.read_bytes()[start:start + section["total_bytes"]], details["functions"]


def measure(opts, path, case, size, previous=False):
    source = HERE.parent / "apps" / case if case in APPS else path
    transcript = project(source, case, size, previous)
    expected = transcript.encode()
    record = {"case": case, "size": size, "repeat": BATCH if case in SHORT else 1,
              "stdoutSha256": sha(expected), "samples": opts.samples, "warmup": opts.warmup}
    if previous:
        record["hashingRevision"] = PREVIOUS
    manifest = ["--project", source / "project.toml"]
    engines = {"source": manifest}
    for kind, flags in [("core", ["--core"]), ("component", [])]:
        artifact = path / (kind + ".wasm")
        _, ms = command(opts.mb, "build", *manifest, *flags, "--output", artifact)
        data = artifact.read_bytes()
        record[kind] = {"buildMs": ms, "bytes": len(data), "sha256": sha(data)}
        if kind == "core":
            code, functions = core_sections(opts.mb, artifact)
            record[kind].update(codeBytes=len(code), functionCount=len(functions))
            if opts.functions:
                # Keep the benchmark artifact unchanged. Confirm that the name
                # section was added without affecting the measured code.
                named = path / "named.wasm"
                command(opts.mb, "build", *manifest, "--core", "--function-names", "--output", named)
                named_code, functions = core_sections(opts.mb, named)
                if code != named_code:
                    raise ValueError("name build has different Core code")
                record[kind]["functions"] = {f["name"]: f["body_bytes"] for f in functions}
                if None in record[kind]["functions"] or len(record[kind]["functions"]) != len(functions):
                    raise ValueError("incomplete function names")
            engines["wasmi"] = [artifact]
            engines["wasmtime"] = ["--engine", "wasmtime", artifact]
        else:
            engines["component"] = [artifact]

    record["cli"] = {}
    record["cliFirstMs"] = {}
    for name, target in engines.items():
        if opts.worker_only:
            break
        args = [opts.mb, "run", *target]
        command(*args, refusal=b"missing required capability 'console'")
        command(*args, "--allow", "console", "--fuel", "1", refusal=b"RE006")
        samples = [checked(args, expected, FUEL) for _ in range(opts.samples + opts.warmup)]
        record["cliFirstMs"][name] = samples[0]
        record["cli"][name] = samples[opts.warmup:]
        if opts.minimum_fuel and name == "wasmi":
            record["minimumWasmiFuel"] = minimum_fuel(args, expected)
    if not opts.cli_only:
        descriptor = json.loads(command(opts.mb, "web-descriptor", path / "core.wasm")[0])
        if descriptor != {"sha256": record["core"]["sha256"], "required": ["console"], "optional": []}:
            raise ValueError(f"unexpected Web descriptor: {descriptor!r}")
        outcome = re.fullmatch(r"(.*)Result: Ok\(i32\((\d+)\)\)\n", transcript, re.S)
        job = {"artifact": str(path / "core.wasm"), "samples": opts.samples, "warmup": opts.warmup,
               "descriptor": descriptor,
               "expected": outcome[1], "value": int(outcome[2]), "workerOnly": opts.worker_only}
        result, _ = command("node", HERE / "browser.cjs", data=json.dumps(job).encode())
        record["browser"] = json.loads(result)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=[*OLD, *APPS, *LIBS])
    parser.add_argument("sizes", nargs="*", type=int)
    parser.add_argument("--mb", default="mb")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--warmup", type=int, default=1)
    parser.add_argument("--functions", action="store_true", help="list functions retained in the Core code section")
    parser.add_argument("--minimum-fuel", action="store_true", help="binary search the Wasmi acceptance threshold")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cli-only", action="store_true")
    mode.add_argument("--worker-only", action="store_true")
    opts = parser.parse_args()
    opts.mb = Path(shutil.which(opts.mb) or parser.error("mb unavailable")).resolve()
    if opts.samples < 1 or opts.warmup < 0 or (opts.minimum_fuel and opts.worker_only):
        parser.error("need positive samples, nonnegative warmup and a CLI run to find minimum fuel")
    demo = opts.case in OLD or opts.case in APPS
    if demo and opts.sizes:
        parser.error("the demos use fixed inputs")
    streaming = opts.case in ("crc32", "stream") or opts.case in DIGESTS
    limit = {"before": 119, "after": 119, "direct": 119, "base64": 4096}.get(
        opts.case, 1024 * MIB if opts.worker_only and streaming else MIB)
    sizes = opts.sizes or ([None] if demo else [min(limit, 4096)])
    if opts.case == "blake3" and any(size not in BLAKE3 for size in sizes):
        parser.error(f"BLAKE3 sizes are limited to {list(BLAKE3)}")
    if any(size is not None and not 0 <= size <= limit for size in sizes):
        parser.error(f"size must be in 0..{limit}")
    info = {"compiler": sha(opts.mb.read_bytes()), "system": platform.system(), "machine": platform.machine()}
    for size in sizes:
        with tempfile.TemporaryDirectory(prefix="mb-measure-") as folder:
            result = measure(opts, Path(folder), opts.case, size)
        print(json.dumps({**info, **result}), flush=True)


if __name__ == "__main__":
    main()
