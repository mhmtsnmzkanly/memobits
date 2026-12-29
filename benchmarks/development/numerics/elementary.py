"""Reference comparisons for portable elementary functions on binary64 inputs."""
import json
import math
import random
import struct
import sys

from matrix import literal, matrix, program
from oracle import reference, ulps

# Regression thresholds for this sample. No global error bound is assumed.
LIMITS = dict(sin=3, cos=3, tan=5, atan2=3, hypot=2, exp=2, log=2, pow=3)


def adjacent(x):
    return (math.nextafter(x, -math.inf), x, math.nextafter(x, math.inf))


def corpus():
    rng = random.Random(601)
    tiny = math.ulp(0.0)
    largest = sys.float_info.max
    edges = [-math.inf, -1.0, -0.0, 0.0, 1.0, math.inf, math.nan]
    magnitudes = [tiny, 3 * tiny, 1e-300, 1e-7, 0.125, 0.5, 1.5, 2.0,
                  1e9, 1e20, 1e100, 1e300, largest]
    random_values = [struct.unpack(">d", rng.randbytes(8))[0] for _ in range(56)]
    values = edges + magnitudes + [-x for x in magnitudes] + random_values
    angles = values + [x for pivot in [math.pi / 4, math.pi / 2, math.pi, 9 * math.pi,
                       166885 * math.pi / 2, 262144.0, 2.0**24, 2.0**96, 2.0**1008]
                       for x in adjacent(pivot)]
    angles += [rng.uniform(-20, 20) for _ in range(64)]
    for op in ("sin", "cos", "tan"):
        yield op, [(x,) for x in angles]
    pairs = [(x, y) for x in edges for y in edges]
    pairs += [(x, y) for x in magnitudes for y in (x, -x, 1.0, tiny)]
    pairs += list(zip(random_values, random_values[::-1]))
    pairs += [(rng.uniform(-10, 10), rng.uniform(-10, 10)) for _ in range(64)]
    yield "atan2", pairs + [(x, 1.0) for a in (0.375, 0.6875) for x in adjacent(a)]
    yield "hypot", pairs + [(1e308, 1e308), (largest, 0.0), (largest, largest),
                           (largest, 1.5 * 2.0**997), (largest, 1.25 * 2.0**997)]
    yield "exp", [(x,) for x in values + [rng.uniform(-750, 712) for _ in range(64)] +
                  [x for a in (-745.1332191019411, -708.3964185322641,
                               -31.5 * math.log(2), 31.5 * math.log(2),
                               709.782712893384) for x in adjacent(a)]]
    yield "log", [(x,) for x in values + [rng.uniform(0.1, 2) for _ in range(64)]
                  + [x for a in (1.0, math.sqrt(2), 2**-0.5, 2**-1022) for x in adjacent(a)]]
    yield "pow", ([(x, y) for x in edges for y in edges + [-3.0, 0.5, 2.0, 3.0]] +
                  [(x, y) for x in adjacent(1.0) for y in (-2**62, -2**52, 2**52, 2**62)] +
                  [(2.0, y) for a in (-1075.0, 1024.0) for y in adjacent(a)] +
                  [(2.0, float(y)) for y in (-1074, -1022, -32, -31, 31, 32, 1023)] +
                  [(x, y) for x in magnitudes for y in (-1.5, -1.0, 0.5, 1.5)] +
                  [(rng.uniform(0.2, 4), rng.uniform(-500, 500)) for _ in range(80)])


def check(policy):
    probes, checks = [], {}
    for op, cases in corpus():
        for start in range(0, len(cases), 40):
            name = f"{op}-{start}"
            chunk = cases[start:start + 40]
            calls = [f"portable::{op}({', '.join(map(literal, args))})" for args in chunk]
            probes.append((name, program(calls)))
            checks[name] = op, chunk
    results, ledger = matrix(probes, policy=policy)
    counts = {op: 0 for op in LIMITS}
    worst = {op: 0 for op in LIMITS}
    failures = []
    for name, (op, chunk) in checks.items():
        for args, text in zip(chunk, results[name].split("|"), strict=True):
            expected = reference(op, *args)
            actual = float(text)
            distance = ulps(actual, expected)
            counts[op] += 1
            worst[op] = max(worst[op], distance)
            if distance > LIMITS[op] or (distance and (expected == 0 or actual == 0)):
                failures.append((op, args, actual, expected, distance))
    if failures:
        raise AssertionError((counts, worst, len(failures), failures[:10]))
    print(json.dumps(dict(cases=counts, max_ulps=worst, **ledger), indent=2))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--memory", choices=("fixed", "growable"), default="fixed")
    check(parser.parse_args().memory)
