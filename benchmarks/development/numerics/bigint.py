"""Compare the BigInt application's decimal arithmetic with Python integers."""
import hashlib
import json

from matrix import ROOT, matrix, program

SOURCE = ROOT / "examples/apps/bigint/src/bigint.mb"
BASE = 10**9
BATCH = 3

# Use the actual parser even for zero. The example's test helper substitutes
# zero on parse errors, which would hide rejection of a valid zero spelling.
DRIVER = """
use bigint;

fn exercise(left: string, right: string) -> string {
    let a := try bigint::parse(left.borrow()) else { return "invalid left"; };
    let b := try bigint::parse(right.borrow()) else { return "invalid right"; };
    let sum := bigint::add(a.borrow(), b.borrow());
    let diff := bigint::sub(a.borrow(), b.borrow());
    let product := bigint::mul(a.borrow(), b.borrow());
    let sa := bigint::to_string(a.borrow());
    let sb := bigint::to_string(b.borrow());
    let add_text := bigint::to_string(sum.borrow());
    let sub_text := bigint::to_string(diff.borrow());
    let mul_text := bigint::to_string(product.borrow());
    let prefix := "{sa},{sb},{add_text},{sub_text},{mul_text}";
    match bigint::div_rem(a.borrow(), b.borrow()) {
        Err(err) => {
            let code := err.code;
            "{prefix},error,{code}"
        }
        Ok(d) => {
            let q := bigint::to_string(d.quot.borrow());
            let r := bigint::to_string(d.rem.borrow());
            let multiple := bigint::mul(d.quot.borrow(), b.borrow());
            let restored := bigint::add(multiple.borrow(), d.rem.borrow());
            let identity := bigint::to_string(restored.borrow());
            "{prefix},{q},{r},{identity}"
        }
    }
}
"""


def samples():
    # Nonzero middle and trailing digits separated by whole zero limbs.
    dividend = BASE**4 + 7 * BASE**2 + 3
    divisor = BASE**2 + 1
    for a in (dividend, -dividend):
        for b in (divisor, -divisor):
            yield str(a), str(b)
    yield "+000" + str(BASE - 1), "1"
    yield str(BASE**3), "1"
    yield str(BASE**3 - 1), str(BASE - 1)
    yield str(-(BASE**2 - 1)), str(BASE**2 - 1)
    yield "-0000000042", str(BASE + 1)
    yield "-000000000000", "-123456789"
    yield str(dividend), "-0000"
    yield "0", "0"


def reference(left, right):
    a, b = int(left), int(right)
    fields = [a, b, a + b, a - b, a * b]
    if not b:
        return fields + ["error", 10]
    # Memobits truncates toward zero. Python // rounds toward -infinity.
    q, r = divmod(abs(a), abs(b))
    if (a < 0) != (b < 0):
        q = -q
    if a < 0:
        r = -r
    return fields + [q, r, a]


def check():
    raw = SOURCE.read_bytes()
    cases = list(samples())
    groups = {}
    probes = []
    for start in range(0, len(cases), BATCH):
        name = f"numeric-bigint-{start}"
        groups[name] = cases[start:start + BATCH]
        calls = [f'exercise("{a}", "{b}")' for a, b in groups[name]]
        probes.append((name, program(calls, DRIVER)))
    outputs, ledger = matrix(probes, modules={"bigint": raw.decode()})
    for name, pairs in groups.items():
        for pair, row in zip(pairs, outputs[name].split("|"), strict=True):
            expected = list(map(str, reference(*pair)))
            if row.split(",") != expected:
                raise AssertionError((name, pair, row, expected))
    print(json.dumps(dict(cases=len(cases), zero_divisors=sum(int(b) == 0 for _, b in cases),
                          source_sha256=hashlib.sha256(raw).hexdigest(), **ledger), indent=2))


if __name__ == "__main__":
    check()
