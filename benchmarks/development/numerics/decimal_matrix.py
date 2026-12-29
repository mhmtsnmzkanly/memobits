"""Compare checked coefficient arithmetic and half-even rounding with Decimal."""
from decimal import Decimal, ROUND_HALF_EVEN, localcontext
import json
import random

from matrix import matrix


def inputs():
    for raw in ["0", "-0.0", "1.005", "1.015", "-1.005", "-1.015", "999.995",
                "-92233720368547758.08", "9223372036854775807", "-9223372036854775808",
                "+00042.00", "0.000000000000000001", "9.223372036854775807"]:
        for places in [0, 2, 18]:
            yield raw, places
    rng = random.Random(635)
    for _ in range(96):
        coeff = rng.randrange(-(2**63), 2**63)
        yield format(Decimal(coeff).scaleb(-rng.randrange(19)), "f"), rng.randrange(19)


def rescale(raw, places):
    with localcontext() as ctx:
        ctx.prec = 60
        number = Decimal(raw)
        units = number.scaleb(places).to_integral_value(rounding=ROUND_HALF_EVEN)
        if not -(2**63) <= units < 2**63:
            return "overflow|false"
        result = Decimal(int(units)).scaleb(-places)
        return format(result, "f") + "|" + str(number == result).lower()


def main():
    fn = '''
use portable;
use portable::FixedDecimal;
fn transform(raw: borrow string, places: u32) -> string {
    let x := try portable::parse_fixed(raw) else { return "invalid"; };
    let exact := x.rescale_exact(places).is_some();
    let rounded := try x.rescale(places) else { return "overflow|{exact}"; };
    let out := try rounded.to_text() else { return "allocation"; };
    "{out}|{exact}"
}
'''
    fn += """
fn show(value: FixedDecimal?) -> string {
    let x := try value else { return "refused"; };
    x.to_text() ?? "allocation"
}
fn arithmetic(left: borrow string, right: borrow string) -> string {
    let a := try portable::parse_fixed(left) else { return "invalid"; };
    let b := try portable::parse_fixed(right) else { return "invalid"; };
    let sum := show(a.checked_add(b.borrow()));
    let diff := show(a.checked_sub(b.borrow()));
    let prod := show(a.checked_mul(b.borrow()));
    "{sum}|{diff}|{prod}"
}
"""
    rows = list(inputs())
    probes, expected = [], {}
    for start in range(0, len(rows), 20):
        chunk = rows[start:start+20]
        name = f"decimals-{start}"
        body = [f'let v{i} := transform("{raw}", {n});' for i, (raw, n) in enumerate(chunk)]
        output = ",".join("{v%d}" % i for i in range(len(body)))
        probes.append((name, fn + "fn main() -> string {\n" + "\n".join(body) + '\n"' + output + '"\n}'))
        expected[name] = ",".join(rescale(raw, n) for raw, n in chunk)
    pairs = [("1.20", "0.50"), ("-1.20", "2.00"), ("1.1", "1.00"),
             ("-9223372036854775808", "-1"), ("9223372036854775807", "1"),
             ("-9223372036854775808", "1"), ("0.000000000000000001", "0.1")]
    fn += "fn main() -> string {\n"
    lines = []
    for i, (x, y) in enumerate(pairs):
        fn += f'    let v{i} := arithmetic("{x}", "{y}");\n'
        a, b = Decimal(x), Decimal(y)
        same = a.same_quantum(b)
        fields = []
        for number in (a + b if same else None, a - b if same else None, a * b):
            if number is None or abs(number.as_tuple().exponent) > 18:
                fields.append("refused")
                continue
            units = number.scaleb(-number.as_tuple().exponent)
            fields.append(format(number, "f") if -(2**63) <= units < 2**63 else "refused")
        lines.append("|".join(fields))
    fn += '"' + ",".join("{v%d}" % i for i in range(len(pairs))) + '"\n}'
    probes.append(("arithmetic", fn))
    expected["arithmetic"] = ",".join(lines)
    actual, ledger = matrix(probes)
    for name, text in actual.items():
        if text != expected[name]:
            raise AssertionError((name, text, expected[name]))
    print(json.dumps(dict(cases=len(rows), operations=3*len(pairs), **ledger), indent=2))


if __name__ == "__main__":
    main()
