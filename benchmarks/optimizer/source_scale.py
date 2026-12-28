"""Linux source-size probe for two release edit_matrix binaries, in separate processes."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import resource
import subprocess
import tempfile


def partition(index):
    # Ten lines of source per pricing rule, with arithmetic and control flow.
    return f"""fn price_{index}(quantity:i32)->i32 {{
    let rate := {1 + index % 23};
    let price := quantity * rate;
    let fee := {index % 5};
    if price > 500 {{
        price - fee
    }} else {{
        price + fee
    }}
}}
"""


def trial(directory, binary, mode, scenario, rounds):
    # Limit only the child. Large samples stop on limits rather than shrinking the input.
    def limit():
        cap = 2500 * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    result = subprocess.run([binary, mode, str(rounds), scenario], cwd=directory,
                            stdout=subprocess.PIPE, check=True, text=True, timeout=300,
                            preexec_fn=limit)
    rows = list(csv.DictReader(StringIO(result.stdout)))
    assert len(rows) == rounds
    return rows


def measure(directory, binaries, lines, rounds, cases, cold_only, live_only):
    count = (lines - 10) // 10
    source = "".join(partition(i) for i in range(count))
    source += f"""fn main()->i32 {{
    let units := 20;
    let a := price_0(units);
    let b := price_{count - 1}(units);
    if a < b {{
        b - a
    }} else {{
        a - b
    }}
}}
"""
    assert len(source.splitlines()) == lines
    (directory / "src/main.mb").write_text(source)
    (directory / "input0").write_text(source)
    # Expand two separated declarations, shifting every other function.
    middle = partition(count // 2)
    cases_to_run = {
        "prefix": "// inventory Δ\r\n" + source,
        "digit": source.replace("rate := 1;", "rate := 2;", 1),
        "multi": source.replace("rate := 1;", "rate := 100;", 1)
            .replace(middle, middle.replace("fee := ", "fee := 10"), 1),
        "recovery": source.replace("rate := 1;", "rate := false;", 1),
        "dependency": source.replace("price_0(quantity:i32)->i32", "price_0(quantity:i32)->i64", 1)
            .replace("price - fee", "(price - fee) as i64", 1)
            .replace("price + fee", "(price + fee) as i64", 1)
            .replace("price_0(units);", "price_0(units) as i32;", 1),
    }
    for case in cases:
        edited = cases_to_run[case]
        assert edited != source
        (directory / "input1").write_text(edited)
        for name, binary in binaries.items():
            # Equality runs are deliberately separate from timing.
            if not cold_only and not live_only:
                trial(directory, binary, "oracle", case, 3)
            for row in trial(directory, binary, "fresh" if cold_only else "live", case, rounds):
                if case == "multi" and name == "after" and not cold_only and int(row["iteration"]):
                    expected = lines // 10 - 2
                    if (int(row["checked_hits"]), int(row["relocated_functions"])) != (expected, expected):
                        raise RuntimeError(f"expected {expected} unchanged bodies to move: {row}")
                print(lines, case, name, row["iteration"], row["ns"], row["rss_kib"],
                      row["functions"], row["errors"], row["semantic"], row["checked_hits"],
                      row.get("relocated_functions", 0), sep=",", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--lines", type=int, nargs="+", default=[1000, 10000, 50000, 100000])
    parser.add_argument("--sides", nargs="+", choices=["before", "after"], default=["before", "after"])
    isolated = parser.add_mutually_exclusive_group()
    isolated.add_argument("--cold-only", action="store_true",
                          help="repeat fresh checks without a live session or equality oracle")
    isolated.add_argument("--live-only", action="store_true",
                          help="measure the live session alone, without establishing parity")
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--cases", nargs="+", choices=["prefix", "digit", "recovery", "dependency", "multi"],
                        default=["prefix", "digit", "recovery", "dependency"])
    args = parser.parse_args()
    if args.rounds < 3 or any(n < 30 or n % 10 for n in args.lines):
        parser.error("use at least three rounds and multiples of ten lines starting at 30")
    binaries = {name: getattr(args, name).resolve(strict=True) for name in args.sides}
    print("lines,case,tool,iteration,ns,rss_kib,functions,errors,semantic,reused,moved", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "project.toml").write_text("[package]\nname='pricing'\n[host.cli]\nentry='main::main'\n")
        (root / "src").mkdir()
        for lines in args.lines:
            measure(root, binaries, lines, args.rounds, args.cases, args.cold_only, args.live_only)


if __name__ == "__main__":
    main()
