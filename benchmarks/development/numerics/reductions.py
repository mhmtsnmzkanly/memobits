"""Exact rational reference for cancellation, means and merged variance."""
from fractions import Fraction
import json
from itertools import permutations

from matrix import literal, matrix
from oracle import ulps


def probe(xs, ys):
    a, b = [list(map(Fraction, row)) for row in (xs, ys)]
    total = sum(a)
    mean = total / len(a)
    variance = sum((x - mean)**2 for x in a) / len(a)
    dot = sum(x * y for x, y in zip(a, b, strict=True))
    source = """use portable;
fn main() -> string {
    let xs: List<f64> = [X_VALUES];
    let ys: List<f64> = [Y_VALUES];
    let total := try portable::sum_f64(xs.borrow()) else { return "failed"; };
    let dot := try portable::dot_f64(xs.borrow(), ys.borrow()) else { return "failed"; };
    var a := portable::running_stats();
    var b := portable::running_stats();
    loop i in 0u32..xs.len() {
        if i < 2 { assert(a.try_push(xs[i])); } else { assert(b.try_push(xs[i])); }
    }
    assert(a.try_merge(b.borrow()));
    let mean := try a.mean() else { return "failed"; };
    let variance := try a.population_variance() else { return "failed"; };
    "{total}|{dot}|{mean}|{variance}"
}
"""
    source = source.replace("X_VALUES", ", ".join(map(literal, xs)))
    source = source.replace("Y_VALUES", ", ".join(map(literal, ys)))
    return source, [total, dot, mean, variance]


if __name__ == "__main__":
    data = [probe(p, [1, 1, 1]) for p in permutations([1e16, 1, -1e16])]
    data += [probe(p, [1, -1, 0]) for p in permutations([1e16, 1e16 + 2, 1e16 + 4])]
    data += [probe([2**27 + 1, -(2**27)], [2**27 - 1, 2**27])]
    probes = [(f"sample{i}", code) for i, (code, _) in enumerate(data)]
    observed, report = matrix(probes)
    errors = [0] * 4
    for (name, _), (_, expected) in zip(probes, data, strict=True):
        for i, (actual, ref) in enumerate(zip(observed[name].split("|"), expected, strict=True)):
            distance = ulps(float(actual), float(ref))
            errors[i] = max(errors[i], distance)
            if distance > (0, 0, 1, 2)[i]:
                raise AssertionError((name, i, actual, ref, distance))
    print(json.dumps(dict(cases=len(data), max_ulps=errors, **report), indent=2))
