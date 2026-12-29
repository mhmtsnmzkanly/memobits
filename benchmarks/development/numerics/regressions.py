"""Cross-engine regressions for fixed precision and large-offset variance."""
import json
import struct
from matrix import matrix, program


def samples():
    expected, probes = {}, []
    for kind, count in [("f32", 39), ("f64", 309)]:
        render = f'fn render(x: {kind}) -> string {{ "{{x:.0}}|{{x:.2}}" }}'
        for start in range(0, count, 24):
            name = f"{kind}-{start}"
            values, calls = [], []
            for exponent in range(start, min(start + 24, count)):
                power = f"1e{exponent}"
                x = float(power)
                if kind == "f32":
                    x = struct.unpack("f", struct.pack("f", x))[0]
                values.extend([f"{x:.0f}", f"{x:.2f}"])
                calls.append(f"render({power}{kind})")
            expected[name] = values
            probes.append((name, program(calls, render)))
    probes.append(("variance", """
use portable;
fn variance(x: f64, y: f64) -> f64 {
    var s := portable::running_stats();
    assert(s.try_push(x));
    assert(s.try_push(y));
    s.population_variance() ?? -1.0
}
fn main() -> string {
    let a := 10000000000000000.0;
    let b := 10000000000000002.0;
    let v := variance(a, b);
    let w := variance(b, a);
    "{v}|{w}"
}
"""))
    expected["variance"] = ["1", "1"]
    return probes, expected


def check():
    probes, expected = samples()
    got, ledger = matrix(probes)
    failures = [(name, index, x, y) for name, values in expected.items()
                for index, (x, y) in enumerate(zip(values, got[name].split("|"), strict=True))
                if x != y]
    print(json.dumps(dict(cases=sum(map(len, expected.values())), failures=len(failures),
                          variance=got["variance"], **ledger), indent=2))
    if failures:
        raise AssertionError(failures[:3])


if __name__ == "__main__":
    check()
