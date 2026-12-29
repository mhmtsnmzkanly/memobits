"""Cross-engine numeric casts and non-trapping integer operators."""
import json
import math

from matrix import matrix

INTEGERS = tuple(f"{prefix}{width}" for prefix in "iu" for width in (8, 16, 32, 64))
TYPES = INTEGERS + ("f32", "f64")
PRECISION = {"f32": 24, "f64": 53}


def limits(kind):
    size = 1 << int(kind[1:])
    low = -(size // 2) if kind.startswith("i") else 0
    return low, low + size - 1


def wrap(n, kind):
    low, high = limits(kind)
    return low + (n - low) % (high - low + 1)


def rounded(x, kind):
    """Round a finite dyadic directly to nearest even, including subnormals."""
    if x == 0:
        return float(x)
    numerator, denominator = abs(x).as_integer_ratio()
    power = numerator.bit_length() - denominator.bit_length()
    step = max(power + 1 - PRECISION[kind], -149 if kind == "f32" else -1074)
    divisor = denominator << max(step, 0)
    q, r = divmod(numerator << max(-step, 0), divisor)
    if 2 * r > divisor or (2 * r == divisor and q % 2):
        q += 1
    # Only the already rounded significand passes through binary64.
    if kind == "f32" and step + q.bit_length() > 128:
        return -math.inf if x < 0 else math.inf
    result = math.ldexp(q, step)
    return -result if x < 0 else result


def cast(x, src, dst):
    if dst in PRECISION:
        return rounded(x, dst) if math.isfinite(x) else x
    if src in INTEGERS:
        return wrap(x, dst)
    low, high = limits(dst)
    if math.isnan(x):
        return 0
    return int(min(high, max(low, x)))


def samples(src, dst):
    if src in INTEGERS:
        low, high = limits(src)
        values = [low, low + 1, -1, 0, 1, high - 1, high]
        if dst in INTEGERS:
            a, b = limits(dst)
            values.extend([a - 1, a, b, b + 1])
        else:
            base = 1 << PRECISION[dst]
            values.extend([base + 1, base + 3])
            # One unit above a halfway point. An intermediate f64 loses that unit.
            if dst == "f32":
                halfway = (1 << 62) + (1 << 38)
                values.extend([halfway, halfway + 1, -halfway - 1])
        return [x for x in dict.fromkeys(values) if low <= x <= high]
    values = [math.nan, -math.inf, math.inf, -1.75, -0.0, 0.0, 1.75]
    if dst in INTEGERS:
        low, high = limits(dst)
        for edge in [low, high + 1]:
            step = 1 << max(0, abs(edge).bit_length() - 1 - PRECISION[src])
            values.extend(rounded(edge + delta, src) for delta in (-2*step, -step, 0, 2*step))
    elif src == "f64":
        values.extend([-2.0**-150, 2.0**-149, 1 + 2.0**-24, 1 + 3 * 2.0**-24, 2.0**128, 1.7976931348623157e308, -1.7976931348623157e308])
    else:
        values.extend([2.0**-149, 1 + 2.0**-23, 2.0**127])
    return values


def literal(x, kind):
    if math.isnan(x):
        return f"(0.0{kind} / 0.0{kind})"
    if math.isinf(x):
        return f"({'-' if x < 0 else ''}1.0{kind} / 0.0{kind})"
    return f"({x!r}{kind})"


def program(functions, checks):
    body = [f"    assert({check});" for check in checks]
    return "\n".join([*functions, "fn main() -> i32 {", *body, "    42", "}", ""])


def casts(src):
    functions, checks = [], []
    for dst in TYPES:
        functions.append(f"fn convert_{dst}(x: {src}) -> {dst} {{ x as {dst} }}")
        for x in samples(src, dst):
            expected = cast(x, src, dst)
            call = f"convert_{dst}({literal(x, src)})"
            if math.isnan(expected):
                checks.append(f"{call}.is_nan()")
            elif dst in PRECISION and expected == 0:
                # Equality alone cannot distinguish +0 from -0.
                infinity = math.copysign(math.inf, expected)
                checks.append(f"1.0{dst} / {call} == {literal(infinity, dst)}")
            else:
                checks.append(f"{call} == {literal(expected, dst)}")
    return program(functions, checks), len(checks)


def operators(kind):
    low, high = limits(kind)
    width = int(kind[1:])
    functions, checks = [], []
    for name, symbol in [
        ("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/"), ("rem", "%"),
        ("and", "&"), ("or", "|"), ("xor", "^"), ("shl", "<<"), ("shr", ">>"),
        ("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">="),
    ]:
        shift = symbol in ("<<", ">>")
        rhs = "u32" if shift else kind
        result = "bool" if symbol in ("==", "!=", "<", "<=", ">", ">=") else kind
        fn = f"probe_{name}"
        functions.append(f"fn {fn}(x: {kind}, y: {rhs}) -> {result} {{ x {symbol} y }}")
        pairs = [(low, 1), (high, 1), (high, high), (0, 3), (17, 3), (high, low)]
        if low < 0:
            pairs.extend([(low, -1), (-17, 3), (17, -3), (-17, -3)])
        if shift:
            pairs = [(x, y) for x in (low, high, 1, high - 1) for y in (0, 1, width - 1)]
        for x, y in pairs:
            if shift:
                expected = wrap(x << y, kind) if symbol == "<<" else x >> y
            elif symbol in ("/", "%"):
                if y == 0:
                    continue
                quotient = abs(x) // abs(y)
                if (x < 0) != (y < 0):
                    quotient = -quotient
                expected = quotient if symbol == "/" else x - quotient * y
            else:
                expected = {
                    "+": x + y, "-": x - y, "*": x * y, "&": x & y, "|": x | y, "^": x ^ y,
                    "==": x == y, "!=": x != y, "<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y,
                }[symbol]
            if result == "bool":
                text = str(expected).lower()
            elif low <= expected <= high:
                text = literal(expected, kind)
            else:
                continue  # Checked overflow traps, including signed MIN / -1.
            checks.append(f"{fn}({literal(x, kind)}, {literal(y, rhs)}) == {text}")
    return program(functions, checks), len(checks)


def check():
    probes = []
    counts = {"casts": 0, "operators": 0}
    for group, kinds, generate in [("casts", TYPES, casts), ("operators", INTEGERS, operators)]:
        for kind in kinds:
            source, count = generate(kind)
            probes.append((f"numeric-{group}-{kind}", source))
            counts[group] += count
    outputs, ledger = matrix(probes, modes=("plain", "fold", "optimized"))
    for name, _ in probes:
        if outputs[name] != "42":
            raise AssertionError((name, outputs[name]))
    print(json.dumps(dict(cast_pairs=len(TYPES)**2, assertions=counts, **ledger), indent=2))


if __name__ == "__main__":
    check()
