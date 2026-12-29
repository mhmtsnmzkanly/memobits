"""Generate exact decimal rounding boundaries without host string-to-float conversion."""
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
import random

from matrix import matrix, program
from oracle import ulps


def rounded(raw, bits):
    if raw in ("inf", "-inf", "NaN"):
        return float(raw)
    x = Decimal(raw)
    precision, minimum, maximum = (24, -149, 127) if bits == 32 else (53, -1074, 1023)
    if x.is_zero() or x.adjusted() < -324:
        return -0.0 if x.is_signed() else 0.0
    if x.adjusted() > 308:
        return None
    value = abs(Fraction(x))
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value < Fraction(2) ** exponent:
        exponent -= 1
    step = max(minimum, exponent + 1 - precision)
    # Fraction rounds half to even with integer arithmetic.
    units = round(value / Fraction(2)**step)
    if units.bit_length() - 1 + step > maximum:
        return None
    result = math.ldexp(units, step)
    return -result if x.is_signed() else result


def inputs(bits):
    yield from ["-0", "-0.0000e+42", "+1200.50E-02", "NaN", "-inf", "inf",
                "2.675", "1e-123456789", "1e999999999", "1.0000000596046447753906250000000001",
                "1" + "0"*4000 + "e-4000", "0." + "0"*4000 + "1e4001"]
    p, emin, emax = (24, -149, 127) if bits == 32 else (53, -1074, 1023)
    with localcontext() as ctx:
        ctx.prec = 1600
        for boundary in [Decimal(2)**(emin-1), (2**p-1)*Decimal(2)**(emin-1),
                         1 + Decimal(2)**-p, 1 + 3*Decimal(2)**-p,
                         Decimal(2)**(emax+1) - Decimal(2)**(emax-p)]:
            for x in (boundary.next_minus(), boundary, boundary.next_plus()):
                yield str(x)
                yield str(-x)
    rng = random.Random(bits)
    for _ in range(72):
        yield f"{rng.randrange(-10**20, 10**20)}e{rng.randrange(-350, 310) if bits == 64 else rng.randrange(-69, 21)}"


def main():
    probes, checks = [], {}
    for width in (32, 64):
        fn = f"""
fn parse_one(raw: borrow string) -> string {{
    let x := try portable::parse_f{width}(raw) else {{ return "overflow"; }};
    let value := x as f64;
    "{{value}}"
}}
"""
        rows = list(inputs(width))
        for start in range(0, len(rows), 8):
            name = f"parse{width}-{start}"
            batch = rows[start:start+8]
            probes.append((name, program([f'parse_one("{x}")' for x in batch], fn)))
            checks[name] = [(raw, rounded(raw, width)) for raw in batch]
    output, report = matrix(probes)
    for name, cases in checks.items():
        for (raw, expected), text in zip(cases, output[name].split("|"), strict=True):
            if expected is None:
                if text == "overflow":
                    continue
            elif text != "overflow" and not ulps(float(text), expected):
                continue
            raise AssertionError((name, raw[:60], len(raw), expected, text))
    print(json.dumps(dict(cases=sum(map(len, checks.values())), **report), indent=2))


if __name__ == "__main__":
    main()
