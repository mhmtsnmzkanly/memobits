r"""A2 source-run stage timings, in nanoseconds. Run from the candidate checkout.

Use Bash on Linux. BASE points to the ea9ac84f checkout. BEFORE_MB and
AFTER_MB are the ordinary executables used by applications.py. Keep both
and the ordinary release target unchanged. Set SEED to the absolute target
directory containing release/. Never hard-link or share a build tree.

    set -eu
    driver=benchmarks/development/alpha/stages.py
    work=$(mktemp -d)
    python3 "$driver" prepare "$work" --before-root "$BASE"
    for side in before after; do
        (
            cd "$work/$side"
            export CARGO_TARGET_DIR="$PWD/target"
            mkdir "$CARGO_TARGET_DIR"
            cp -a --reflink=auto "$SEED/release" "$CARGO_TARGET_DIR/"
            packages=()
            for manifest in crates/memobits-*/Cargo.toml; do
                packages+=(-p "$(basename "$(dirname "$manifest")")")
            done
            cargo clean --release "${packages[@]}"
            cargo build --release --locked -p memobits-cli --bin mb
            cp "$CARGO_TARGET_DIR/release/mb" mb
        )
    done
    python3 "$driver" compare "$work" --reference applications.json \
        --before-bin "$BEFORE_MB" --after-bin "$AFTER_MB" > stages.json

Remove the disposable directory after collecting the report. Each copy
retains third-party dependencies but rebuilds every required workspace
package. A fresh empty target per side also works if the copy is omitted.
The frozen README output blocks at ea9ac84f supply independent expected
bytes. The historical numerics/linux.json contains no stdout. Published
Core hashes come from the supplied ordinary report. Source-run hashes
cover only the bytes passed to the engine, before artifact publication.

Each sample runs mb run --project in a fresh process. Package loading includes
the manifest, graph, compilation inputs and dependency checks. Source compile
includes resolution through Core emission and bundling. Native startup runs
from bundled dependency decoding to the call boundary. Its subintervals include
engine creation and root compilation, import checks and host linking, dependency
and root instantiation, then export lookup and result setup. Wasmtime
indexes bundled exports during bundle decoding, Wasmi during linking. The guest interval
covers the actual function.call including host callbacks and any lazy compilation.
Process launch, grants, destruction, hashing and diagnostic printing are outside
these intervals. Compare engine-specific trends with ordinary artifact timings
separately. Here each revision runs its own runtime and source tree.
"""
import argparse
import hashlib
import json
import platform
import shutil
import statistics
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SIDES = ("before", "after")
APPS = ("pid-robot", "xor-mlp", "stream-report")
ENGINES = ("wasmi", "wasmtime")
# Entire README digests from ea9ac84f0faac196e5c706c83bc70c85dd6d2022.
README_SHA256 = {
    "pid-robot": "61e05976bf27eb28000231a9e62658ad55ec94da775b9c5ff2f93221816e3824",
    "xor-mlp": "5084c474ad96e3483dfda39a32788eba2f19f42f653e787dd673fba5c051dfff",
    "stream-report": "0e522e00029143125190efdeb256081d0c26e4f9ac86cc149620e342ba1034cc",
}
NATIVE = ("startup", "bundle", "root_compile", "link", "instantiate", "lookup", "guest")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def insert(text, anchor, snippet):
    if text.count(anchor) != 1:
        raise ValueError(f"expected one occurrence of {anchor!r}")
    return text.replace(anchor, snippet + "\n" + anchor)


def instrument(root, identity):
    cli = root / "crates/memobits-cli/src/execution.rs"
    source = cli.read_text()
    for anchor, label in (
        ("    let root_project = crate::web_project::load", "package"),
        ("    let resolution = memobits_compiler::resolve", "source"),
        ("    let execute = engine.select(&bytes)?;\n"
         "    let capabilities = grants.resolve(Some(project), None)?;", "ready"),
    ):
        source = insert(source, anchor, f"    let a2_{label} = std::time::Instant::now();")
    call = '    let result = execute(&bytes, "main", &run_options, &capabilities);'
    if source.count(call) != 1:
        raise ValueError(f"unexpected execute call in {cli}")
    source = source.replace(call, call + """
    use sha2::Digest as _;
    eprintln!("A2 source IDENTITY {} {} {:x}",
        a2_source.duration_since(a2_package).as_nanos(),
        a2_ready.duration_since(a2_source).as_nanos(),
        sha2::Sha256::digest(&bytes));""".replace("IDENTITY", identity))
    cli.write_text(source)

    for engine, filename, compile_start in (
        ("wasmi", "lib.rs", "    let (engine, module) = match root {"),
        ("wasmtime", "wasmtime_engine.rs", "    let mut config = Config::new();"),
    ):
        path = root / "crates/memobits-runtime/src" / filename
        source = path.read_text()
        for anchor, label in (
            ("    let bundled = memobits_package_abi::bundled_dependencies(bytes)", "start"),
            (compile_start, "compile"),
            ("    let capabilities = &host.capabilities;" if engine == "wasmi"
             else "    for import in module.imports() {", "link"),
            ("    instantiate_package_dependencies(&engine, &mut store,", "instantiate"),
            # Nested dependency lookups have deeper indentation.
            ("\n    let function = instance\n", "lookup"),
        ):
            source = insert(source, anchor, f"\n    let a2_{label} = std::time::Instant::now();")
        call = "        if let Err(error) = function.call(&mut store, &[], &mut results) {"
        if source.count(call) != 1:
            raise ValueError(f"unexpected guest call in {path}")
        source = source.replace(call, """
        let a2_call = std::time::Instant::now();
        let a2_result = function.call(&mut store, &[], &mut results);
        let a2_end = std::time::Instant::now();
        eprintln!("A2 ENGINE {} {} {} {} {} {} {}",
            a2_call.duration_since(a2_start).as_nanos(),
            a2_compile.duration_since(a2_start).as_nanos(),
            a2_link.duration_since(a2_compile).as_nanos(),
            a2_instantiate.duration_since(a2_link).as_nanos(),
            a2_lookup.duration_since(a2_instantiate).as_nanos(),
            a2_call.duration_since(a2_lookup).as_nanos(),
            a2_end.duration_since(a2_call).as_nanos());
        if let Err(error) = a2_result {""".replace("ENGINE", engine))
        path.write_text(source)


def prepare(work, before):
    for side, root in zip(SIDES, (before, ROOT)):
        target = work / side
        target.mkdir(parents=True)
        inputs = ["Cargo.toml", "Cargo.lock", "crates", *("examples/apps/" + app for app in APPS)]
        names = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *inputs],
            cwd=root)
        hashes = {}
        for name in sorted(names.decode().split("\0")):
            if not name or not (root / name).is_file():
                continue
            dest = target / name
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(root / name, dest)
            hashes[name] = digest(dest.read_bytes())
        identity = digest(json.dumps(hashes, sort_keys=True).encode())
        instrument(target, identity)
        meta = {
            "snapshot_revision": subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
            "dirty_inputs": bool(subprocess.check_output(
                ["git", "status", "--porcelain", "--", *inputs], cwd=root)),
            "inputs_sha256": identity,
            "driver_sha256": digest(Path(__file__).read_bytes()),
        }
        (target / "snapshot.json").write_text(json.dumps(meta, indent=2))


def sample(root, app, engine, expected, identity):
    project = root / "examples/apps" / app / "project.toml"
    grants = ["--allow", "console"] if app == "pid-robot" else []
    result = subprocess.run([root / "mb", "run", "--project", project, "--engine", engine, *grants],
                            cwd=root, capture_output=True, timeout=120)
    if result.returncode or result.stdout != expected:
        raise ValueError((root, app, engine, result.returncode, result.stderr, result.stdout[:500]))
    lines = result.stderr.decode().splitlines()
    if len(lines) != 2:
        raise ValueError(lines)
    native, source = (line.split() for line in lines)
    if (native[:2] != ["A2", engine] or len(native) != 2 + len(NATIVE)
            or source[:3] != ["A2", "source", identity] or len(source) != 6):
        raise ValueError(lines)
    values = dict(zip(NATIVE, map(int, native[2:])))
    if values["startup"] != sum(values[k] for k in NATIVE[1:-1]):
        raise ValueError(values)
    values.update(package_load=int(source[3]), source_compile=int(source[4]))
    return values, source[5]


def compiler(binary):
    return {"sha256": digest(binary.read_bytes()),
            "version": json.loads(subprocess.check_output(
                [binary, "--version", "--json"], timeout=30))}


def expected_output(work, app):
    for side in SIDES:
        readme = (work / side / "examples/apps" / app / "README.md").read_bytes()
        if digest(readme) != README_SHA256[app]:
            raise ValueError(f"{side} {app} README differs from ea9ac84f")
    block = readme.split(b"## Expected output\n", 1)[1].split(b"```text\n", 1)[1]
    return block.split(b"```", 1)[0]


def compare(work, reference, binaries):
    raw = reference.read_bytes()
    ordinary = json.loads(raw)
    warmup, pairs = ordinary["warmup"], ordinary["pairs"]
    if warmup < 3 or pairs < 10:
        raise ValueError("expected at least three warmups and ten pairs")
    report = {"warmup": warmup, "pairs": pairs, "reference_sha256": digest(raw),
              "platform": platform.platform(), "tools": {}, "apps": {},
              "order": "before first on even pair indices, after first on odd indices"}
    for side, binary in zip(SIDES, binaries):
        root = work / side
        meta = json.loads((root / "snapshot.json").read_text())
        if meta["driver_sha256"] != digest(Path(__file__).read_bytes()):
            raise ValueError("driver changed since preparation")
        ordinary_tool = compiler(binary.resolve())
        if ordinary_tool != ordinary["compilers"][side]:
            raise ValueError(f"{side} ordinary compiler differs from reference")
        instrumented = compiler(root / "mb")
        for tool in (ordinary_tool, instrumented):
            version = tool["version"]
            if (version["tool"] != "mb" or version["profile"] != "default"
                    or version["engines"] != list(ENGINES)):
                raise ValueError((side, version))
            # A build may lack a revision or precede documentation edits.
            revision = version["revision"]
            tool["revision_matches_snapshot"] = (
                None if revision is None else meta["snapshot_revision"].startswith(revision))
        def capabilities(tool):
            return {k: v for k, v in tool["version"].items() if k != "revision"}

        if capabilities(ordinary_tool) != capabilities(instrumented):
            raise ValueError(f"{side} instrumented compiler capabilities differ")
        meta.update(ordinary=ordinary_tool, instrumented=instrumented)
        report["tools"][side] = meta
    for app in APPS:
        expected = expected_output(work, app)
        reference_app = ordinary["apps"][app]
        if reference_app["stdout"].encode() != expected:
            raise ValueError(f"{app} ordinary stdout differs from frozen README")
        row = {"stdout_sha256": digest(expected), "readme_sha256": README_SHA256[app],
               "published_core_sha256": {s: reference_app["core"][s]["sha256"] for s in SIDES},
               "source_run_sha256": {}}
        report["apps"][app] = row
        for engine in ENGINES:
            data = {side: {"samples_ns": []} for side in SIDES}
            row[engine] = data
            for pair in range(-warmup, pairs):
                for side in (reversed(SIDES) if pair % 2 else SIDES):
                    values, sha = sample(work / side, app, engine, expected,
                                         report["tools"][side]["inputs_sha256"])
                    if row["source_run_sha256"].setdefault(side, sha) != sha:
                        raise ValueError((app, side, "unstable source-run hash"))
                    if pair >= 0:
                        data[side]["samples_ns"].append(values)
            for stats in data.values():
                samples = stats["samples_ns"]
                stats["median_ns"] = {k: statistics.median(s[k] for s in samples) for k in samples[0]}
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    prep = commands.add_parser("prepare")
    prep.add_argument("work", type=Path)
    prep.add_argument("--before-root", type=Path, required=True)
    run = commands.add_parser("compare")
    run.add_argument("work", type=Path)
    run.add_argument("--reference", type=Path, required=True)
    for side in SIDES:
        run.add_argument(f"--{side}-bin", type=Path, required=True,
                         help="ordinary mb executable recorded by applications.py")
    args = parser.parse_args()
    if args.command == "prepare":
        prepare(args.work.resolve(), args.before_root.resolve())
    else:
        print(json.dumps(compare(args.work.resolve(), args.reference, (args.before_bin, args.after_bin)), indent=2))
