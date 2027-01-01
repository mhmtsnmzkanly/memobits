"""Join sampled Chromium page frames with static counts from the same Wasm build."""
import argparse
import collections
import csv
import json
from pathlib import Path
import tempfile

from run import HERE, MIB, command, project, sha


def profile(mb, counter, ir, case, folder):
    expected = project(folder, case, MIB).removesuffix("Result: Ok(i32(0))\n")
    core = folder / "named.wasm"
    command(mb, "build", "--project", folder / "project.toml", "--core", "--function-names",
            "--output", core)
    descriptor = json.loads(command(mb, "web-descriptor", core)[0])
    if descriptor["sha256"] != sha(core.read_bytes()):
        raise ValueError("descriptor digest mismatch")
    report = json.loads(command(mb, "size", core, "--json")[0])
    census = csv.DictReader(command(counter, core)[0].decode().splitlines())
    rows = {int(row["index"]): {k: int(v) for k, v in row.items()} for row in census}
    names = collections.defaultdict(list)
    for f in report["functions"]:
        row = rows[f["index"]]
        if row["body_bytes"] != f["body_bytes"]:
            raise ValueError("function size mismatch")
        row.update(name=f["name"])
        names[f["name"]].append(f["index"])
    typed = collections.defaultdict(list)
    for record in csv.DictReader(command(ir, folder)[0].decode().splitlines(), delimiter="\t"):
        name = record.pop("name")
        typed[name].append({key: int(value) for key, value in record.items()})
    job = dict(artifact=str(core), descriptor=descriptor, profilePage=True,
               warmup=3, samples=24, value=0, expected=expected)
    result = json.loads(command("node", HERE / "browser.cjs", data=json.dumps(job).encode())[0])
    hits = collections.Counter()
    for name, count in result.pop("frames"):
        hits[name] += count
    result.update(case=case, sha256=descriptor["sha256"], functions=list(rows.values()),
                  sampled=[dict(name=name, hits=n, indices=names[name], ir=typed[name]) for name, n in hits.most_common()])
    print(json.dumps(result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mb", default="mb")
    parser.add_argument("--counter", default="target/debug/examples/core_cost")
    parser.add_argument("--ir", default="target/debug/examples/ir_cost")
    args = parser.parse_args()
    for case in ["sha256", "stream"]:
        with tempfile.TemporaryDirectory() as tmp:
            profile(args.mb, args.counter, args.ir, case, Path(tmp))
