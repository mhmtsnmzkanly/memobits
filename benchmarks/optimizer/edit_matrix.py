#!/usr/bin/env python3
"""Linux edit measurements. One tool pair per run, optional matched reference."""
import argparse
import csv
import hashlib
import io
import json
import math
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

LIVE = "early middle end signature field caller projection fanout recovery closure generic resource shift all exact trivia prefix public defaults"
DISK = "end all resource"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
parser.add_argument("--live", type=Path, help="release edit_matrix executable")
parser.add_argument("--disk", type=Path, help="release mb executable")
parser.add_argument("--reference", type=Path, help="second executable, one mode only")
parser.add_argument("--sizes", nargs="+", type=int, default=[10, 100, 300])
parser.add_argument("--cases", nargs="+", choices=LIVE.split() + ["multi"],
                    help="multi is opt-in because it requires candidate relocation counters")
parser.add_argument("--repeat", type=int, help="measured iterations, defaults to 20 live or 8 disk")
parser.add_argument("--warmups", type=int, default=3)
parser.add_argument("--processes", type=int, default=2, help="live process pairs per scenario")
parser.add_argument("--trace", action="store_true", help="extra untimed strace samples for disk cases")
parser.add_argument("--cadences", nargs="+", type=int, default=[1, 4])
args = parser.parse_args()
if not (args.live or args.disk) or (args.reference and args.live and args.disk):
    parser.error("choose --live and/or --disk, with just one mode for --reference")
if min(*args.cadences, args.processes, args.warmups, args.repeat if args.repeat is not None else 1) < 1 or min(args.sizes) < 4:
    parser.error("positive rounds and cadences and at least four functions required")
if args.trace and not shutil.which("strace"):
    parser.error("--trace requires strace")
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=False)
raw = (out / "samples.jsonl").open("x")
summary = (out / "summary.csv").open("x")
table = csv.writer(summary)
table.writerow(["path", "tool", "case", "n", "process", "strategy", "event", "count",
                "median_ns", "p95_ns", "min_ns", "max_ns", "median_rss_kib", "last_rss_kib"])
(out / "args.json").write_text(json.dumps(vars(args), default=str))

def variants(n, case):
    # n counts named function declarations including main, before specialization.
    last = n - 2
    index = {"early": 0, "middle": last // 2}.get(case, last)
    for v in range(2):
        k = 41 + v
        ty = ("i32", "u32")[v]
        funcs = [f"fn h{i}()->i32 {{ {k if case == 'all' else 41} }}" for i in range(n-1)]
        calls = [f"h{i}()" for i in range(n-1)]
        prefix = ""
        if case in ("early", "middle", "end"):
            funcs[index] = f"fn h{index}()->i32 {{ {k} }}"
        elif case == "prefix":
            prefix = "// Δ editor revision\r\n" if v else ""
        elif case in ("public", "defaults"):
            calls.pop(0)
            funcs[0] = f"pub fn h0()->{ty} {{ 41 }}"
            funcs[1] = "fn h1()->i32 { h0() as i32 }"
            if case == "defaults":
                funcs[2] = "fn h2(x:i32 = -1)->i32 { x }"
        elif case == "shift":
            funcs[0] = f"fn h0()->i32 {{ {41 if not v else 100} }}"
        elif case == "multi" and v:
            middle = last // 2
            funcs[0] = "fn h0()->i32 { 100 }"
            funcs[middle] = f"fn h{middle}()->i32 {{ 1000 }}"
        elif case in ("caller", "projection"):
            calls.pop(0)
            if case == "caller":
                funcs[0] = f"fn h0()->{ty} {{ 41 }}"
                funcs[1] = "fn h1()->i32 { h0() as i32 }"
            else:
                prefix = f"type Row {{ n: {ty} }}\n"
                funcs[0] = "fn h0(x:Row)->i32 { x.n as i32 }"
                funcs[1] = "fn h1()->i32 { h0(Row { n: 41 }) }"
        elif case == "fanout":
            funcs[0] = f"fn h0()->{ty} {{ 41 }}"
            for i in range(1, n-1):
                funcs[i] = f"fn h{i}()->i64 {{ h0() as i64 }}"
            calls = [f"h{i}() as i32" for i in range(1, n-1)]
        elif case in ("signature", "field"):
            calls.pop()
            if case == "signature":
                funcs[last] = f"fn h{last}()->{ty} {{ 41 }}"
            else:
                prefix = f"type Row {{ n: {ty} }}\n"
                funcs[last] = f"fn h{last}(x:Row)->Row {{ x }}"
        elif case == "recovery" and v:
            funcs[last] = f"fn h{last}()->i32 {{ false }}"
        elif case == "generic":
            funcs[0] = "fn identity<T>(x:T)->T { x }"
            calls.pop(0)
            funcs[last] = f"fn h{last}()->i32 {{ identity({k}) }}"
        elif case == "closure":
            funcs[last] = f"fn h{last}()->i32 {{ let a := {k}; let f := fn() -> i32 => a; f() }}"
        elif case == "resource":
            funcs[last] = f'fn h{last}()->i32 {{ let data := embed_bytes("tag.bin"); (data.byte_at(0) ?? 0) as i32 }}'
        main = "fn main()->i32 { var total := 0; " + "".join(f"total += {c}; " for c in calls) + "total }"
        suffix = f"// revision {v}\n" if case == "trivia" else ""
        yield prefix + "\n".join(funcs + [main]) + "\n" + suffix

def tools(path):
    result = {"candidate": path.resolve()}
    if args.reference:
        result["reference"] = args.reference.resolve()
    return result

def save(rows, kind, side, case, n, process, strategy):
    groups = {}
    for row in rows:
        row.update(path=kind, tool=side, case=case, n=n, process=process, strategy=strategy)
        row["warmup"] = row["iteration"] < args.warmups
        print(json.dumps(row), file=raw)
        if not row["warmup"]:
            groups.setdefault(row["event"], []).append(row)
    for event, group in groups.items():
        times = sorted(r["ns"] for r in group)
        rss = [r["rss_kib"] for r in group]
        table.writerow([kind,side,case,n,process,strategy,event,len(group),statistics.median(times),
                        times[math.ceil(.95*len(times))-1],times[0],times[-1],statistics.median(rss),rss[-1]])
    raw.flush()
    summary.flush()

def live(root, case, n):
    def sample(tool, mode):
        rounds = (args.repeat or 20) + args.warmups
        result = subprocess.run([tool, mode, str(rounds), case], cwd=root, stdout=subprocess.PIPE,
                                text=True, check=True)
        rows = [{k:int(v) for k,v in x.items()} for x in csv.DictReader(io.StringIO(result.stdout))]
        assert len(rows) == rounds
        for row in rows:
            row["event"] = ("invalid" if row["errors"] else "repaired") if case=="recovery" else "check"
            if mode == "live" and row["functions"]:
                row["structural_checked"] = 0 if row["semantic"] else row["functions"] - row["structural_hits"]
                row["ownership_checked"] = 0 if row["semantic"] else row["functions"] - row["ownership_hits"]
        return rows
    binaries = tools(args.live)
    for tool in binaries.values():
        sample(tool, "oracle")
    for process in range(args.processes):
        order = [(s, mode) for mode in ["live", "fresh"] for s in binaries]
        for side, mode in order[::(-1 if process % 2 else 1)]:
            rows = sample(binaries[side], mode)
            if case == "multi" and side == "candidate" and mode == "live":
                for row in rows[1:]:
                    if (row["checked_hits"], row["relocated_functions"]) != (n - 2, n - 2):
                        raise RuntimeError(f"expected two changes and {n - 2} relocated functions: {row}")
            save(rows, "live", side, case, n, process, mode)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

def disk(root, case, n):
    binaries = tools(args.disk)
    strategies = {"off":1, "empty":1, "exact":0}
    if case != "exact":
        strategies.update({f"edit-{period}":period for period in args.cadences})
    target = root / "out.wasm"
    source = root / "src/main.mb"
    def clear_output():
        target.unlink(missing_ok=True)
        target.with_suffix(".json").unlink(missing_ok=True)
    def edit(v):
        source.write_bytes((root/f"input{v}").read_bytes())
        (root/"tag.bin").write_bytes(bytes([40 + (v if case == "resource" else 0)]))
    def command(tool, cache=None):
        cmd = [str(tool), "build", "--core", "--optimize", "--output", target.name]
        if cache:
            cmd.extend(["--cache-dir", cache])
        return cmd
    expected = {}
    for v in range(2):
        edit(v)
        clear_output()
        result = subprocess.run(command(binaries["candidate"]),cwd=root,capture_output=True)
        valid = case != "recovery" or v == 0
        assert (result.returncode==0) == valid and target.exists()==valid, result
        expected[v] = digest(target), result.stderr, digest(source) + digest(root/"tag.bin")
    def diagnostic(stderr):
        return [line for line in stderr.splitlines() if not line.startswith(b"R4 ")]
    rows = {(side,s):[] for side in binaries for s in strategies}
    state = {}
    for i in range(args.warmups + (args.repeat or 8)):
        order = list(rows)
        order = order[i % len(order):] + order[:i % len(order)]
        for side, strategy in reversed(order) if i%2 else order:
            key = side, strategy
            period = strategies[strategy]
            v = i // period % 2 if period else 0
            edit(v)
            cache = None if strategy=="off" else f"{side}-{strategy}"
            file = root / cache / "memobits-v1.bodies" if cache else None
            if strategy=="empty":
                file.unlink(missing_ok=True)
            previous = digest(file) if file else None
            clear_output()
            cmd = command(binaries[side],cache)
            start = time.perf_counter_ns()
            run = subprocess.run(["/usr/bin/time","-o","rss","-f","%M",*cmd], cwd=root,capture_output=True)
            ns = time.perf_counter_ns()-start
            log = run.stderr.decode()
            actual = digest(target)
            valid = expected[v][0] is not None
            assert (run.returncode==0)==valid and actual==expected[v][0], (cmd,v,log)
            if not valid:
                assert diagnostic(run.stderr)==diagnostic(expected[v][1]) and (not file or digest(file)==previous), log
            hit = "Build cache hit" in log
            assert hit == (valid and previous is not None and state.get(key)==expected[v][2]), (cmd,v,log)
            if valid:
                state[key] = expected[v][2]
            event = "invalid" if not valid else "off" if not cache else "exact" if hit else "changed" if previous else "empty"
            counts = re.search(r"Wasm bodies reused: (\d+)/(\d+)",log)
            checked = re.search(r"Checked bodies reused: (\d+)",log)
            rows[key].append(dict(iteration=i,variant=v,ns=ns,event=event,
                rss_kib=int((root/"rss").read_text().splitlines()[-1]), artifact_sha256=actual,
                cache_before=previous, cache_after=digest(file) if file else None,
                cache_bytes=file.stat().st_size if file and file.exists() else 0,
                checked_hits=int(checked[1]) if checked else 0, wasm_counts=counts.groups() if counts else None,
                stderr=log))
    for (side,strategy), series in rows.items():
        save(series,"disk",side,case,n,"fresh-process",strategy)
    for side,tool in binaries.items():
        cache = side + "-audit"
        for idx,v in enumerate([0,0,1,0]):
            edit(v)
            cmd = command(tool,cache) + ["--explain-optimizations"]
            stem = out/f"{case}-{n}-{side}-{idx}"
            if args.trace:
                cmd = ["strace","-f","-yy","-o",str(stem)+".io","-e","trace=openat,read,write,rename,renameat,renameat2",*cmd]
            clear_output()
            p = subprocess.run(cmd,cwd=root,capture_output=True)
            (out/(stem.name+".log")).write_bytes(p.stderr)
            hits = re.search(rb"Optimization cache: (\d+) hits, (\d+) misses",p.stderr)
            phases = {m[1].decode(): [int(m[2]),int(m[3])] for m in re.finditer(
                rb"^R4 (\w+) (\d+) (\d+)$",p.stderr,flags=re.M)}
            io_bytes = {}
            if args.trace:
                for line in Path(str(stem)+".io").read_text(errors="replace").splitlines():
                    entry = re.search(r"\b(read|write)\(\d+<([^>]+)>.*= (\d+)$",line)
                    if entry and entry[2].startswith(str(root)+"/"):
                        name = str(Path(entry[2]).relative_to(root))
                        totals = io_bytes.setdefault(name, {"read":0,"write":0})
                        totals[entry[1]] += int(entry[3])
            with (out/"audit.jsonl").open("a") as records:
                print(json.dumps(dict(case=case,n=n,tool=side,step=idx,variant=v,
                    artifact_sha256=digest(target),rule_counts=list(map(int,hits.groups())) if hits else None,
                    calls_inclusive_ns=phases,io_bytes=io_bytes)),file=records)
            assert (p.returncode==0)==(expected[v][0] is not None) and digest(target)==expected[v][0], p

for kind, command_path, cases, run_case in [
        ("live",args.live,LIVE,live),("disk",args.disk,DISK,disk)]:
    if not command_path:
        continue
    for n in args.sizes:
        for case in args.cases or cases.split():
            print(kind,n,case,flush=True)
            with tempfile.TemporaryDirectory(dir=out) as temp:
                root = Path(temp)
                (root/"src").mkdir()
                (root/"project.toml").write_text("[package]\nname='editprobe'\n[host.cli]\nentry='main::main'\n")
                (root/"tag.bin").write_bytes(b"(")
                for v,text in enumerate(variants(n,case)):
                    (root/f"input{v}").write_text(text)
                (root/"src/main.mb").write_bytes((root/"input0").read_bytes())
                run_case(root,case,n)
