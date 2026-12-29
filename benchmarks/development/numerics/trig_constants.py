"""Regenerate the split, 24-bit 2/pi words and reciprocal factorials."""
from decimal import Decimal, localcontext
import math
from pathlib import Path
import re


def atan_inverse(q):
    power = Decimal(1) / q
    result = power
    for i in range(1, 1000):
        power /= -q * q
        previous = result
        result += power / (2 * i + 1)
        if previous == result:
            return result
    raise ArithmeticError("precision budget exceeded")


def constants(precision):
    with localcontext() as context:
        context.prec = precision
        half_pi = 8 * atan_inverse(5) - 2 * atan_inverse(239)
        fraction = 1 / half_pi
        words = []
        for _ in range(52):
            fraction *= 2**24
            words.append(int(fraction))
            fraction -= int(fraction)
        split = []
        for _ in range(3):
            shift = 33 - math.frexp(float(half_pi))[1]
            part = math.ldexp(int(half_pi * 2**shift), -shift)
            split.append(part)
            half_pi -= Decimal.from_float(part)
        return words, split + [float(half_pi)]


if __name__ == "__main__":
    words, split = constants(430)
    if (words, split) != constants(510):
        raise ArithmeticError("unstable constants")
    src = Path(__file__).resolve().parents[3] / "crates/memobits-core/portable/src/trigonometry.mb"
    text = src.read_text()
    source_words = [int(word, 16) for word in re.findall(r"0x([0-9A-F]+)_u64", text)]
    if source_words != words or any("count * " + repr(value) not in text for value in split):
        raise ArithmeticError("trigonometry constants differ from generated values")
    exp = src.with_name("exponential.mb").read_text().split("fn exp_parts(", 1)[1]
    coefficients = re.findall(r"\bvalue :?= ([0-9.e+-]+)", exp.split("scale_binary(", 1)[0])
    if list(map(float, coefficients)) != [1 / math.factorial(n) for n in range(15, -1, -1)]:
        raise ArithmeticError("exponential coefficients differ from reciprocal factorials")
    print(split)
    for start in range(0, len(words), 4):
        print("    " + " ".join(f"0x{word:06X}_u64," for word in words[start:start+4]))
