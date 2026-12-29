"""Exercise both widths via typed constants and separately compiled functions."""
import json
import math
import operator
import random
import struct

from matrix import literal, matrix, program
from oracle import reference, ulps


def cases_for(bits):
    width = f"f{bits}"
    tiny = 2.0 ** (-149 if bits == 32 else -1074)
    high = 2.0 ** (127 if bits == 32 else 1023)
    pairs = [(0.0, -0.0), (-0.0, 2.0), (-1.0, 0.0), (high, high), (tiny, -2.0),
             (tiny * 3, 2.0), (high, tiny), (0.5, -1.5), (2.5, 3.5), (1.0, -1.0)]
    rng = random.Random(151)
    while len(pairs) < 26:
        values = struct.unpack(">ff" if bits == 32 else ">dd", rng.randbytes(bits // 4))
        if all(map(math.isfinite, values)):
            pairs.append(values)

    def typed(x):
        if not math.isfinite(x):
            numerator = 0.0 if math.isnan(x) else math.copysign(1.0, x)
            return f"({numerator}{width} / 0.0{width})"
        return literal(x) + width

    ops = dict(add="+", sub="-", mul="*", div="/")
    comparisons = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
                   ">": operator.gt, "<=": operator.le, ">=": operator.ge}
    checks = []
    for x, y in pairs:
        a, b = typed(x), typed(y)
        for op, symbol in ops.items():
            expected = reference(op, x, y, bits=bits)
            checks.append((f"{op}({a}, {b})", expected, f"{a} {symbol} {b}"))
        for index, compare in enumerate(comparisons.values()):
            checks.append((f"cmp{index}({a}, {b})", float(compare(x, y)), None))
        checks.append((f"root({a})", reference("sqrt", x, bits=bits), None))
        for op, function in (("floor", math.floor), ("ceil", math.ceil),
                             ("trunc", math.trunc), ("nearest", round), ("abs", abs)):
            result = float(function(x))
            if result == 0 and op != "abs":
                result = math.copysign(result, x)
            checks.append((f"call_{op}({a})", result, None))
    for x, y in [(math.nan, 1.0), (1.0, math.nan), (math.inf, -math.inf)]:
        for i, compare in enumerate(comparisons.values()):
            checks.append((f"cmp{i}({typed(x)}, {typed(y)})", float(compare(x, y)), None))
    functions = [f"fn {op}(a: {width}, b: {width}) -> {width} {{ a {sign} b }}"
                 for op, sign in ops.items()]
    functions.extend(f"fn cmp{i}(a: {width}, b: {width}) -> {width} "
                     f"{{ if a {sign} b {{ 1.0 }} else {{ 0.0 }} }}"
                     for i, sign in enumerate(comparisons))
    functions.extend(f"fn call_{op}(a: {width}) -> {width} {{ a.{op}() }}"
                     for op in ("floor", "ceil", "trunc", "nearest", "abs"))
    functions.append(f"fn root(a: {width}) -> {width} {{ a.sqrt() }}")
    for start in range(0, len(checks), 48):
        body, expected, constants = [], [], []
        for call, value, expression in checks[start:start + 48]:
            body.append(call + " as f64")
            expected.append((call, value))
            if expression:
                var = f"C{len(constants)}"
                constants.append(f"const {var}: {width} = {expression};")
                body.append(var + " as f64")
                expected.append((expression, value))
        yield f"float{bits}-{start}", program(body, "\n".join(constants + functions)), expected


if __name__ == "__main__":
    cases = [row for bits in (32, 64) for row in cases_for(bits)]
    outputs, report = matrix([(name, text) for name, text, _ in cases],
                             modes=("plain", "fold", "optimized"))
    for name, _, checks in cases:
        for (expr, expected), actual in zip(checks, outputs[name].split("|"), strict=True):
            if ulps(float(actual), expected):
                raise AssertionError((name, expr, expected, actual))
    print(json.dumps(dict(cases=sum(len(c[2]) for c in cases), **report), indent=2))
