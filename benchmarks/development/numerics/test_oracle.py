"""Run with python3 -m unittest discover -s benchmarks/development/numerics."""

import math
import sys
import unittest

from oracle import reference, ulps, version


class OracleTests(unittest.TestCase):
    def test_operations(self):
        self.assertTrue(version())
        for op, args, expected in [
            ("sqrt", (2,), float.fromhex("0x1.6a09e667f3bcdp0")),
            ("sin", (1,), float.fromhex("0x1.aed548f090ceep-1")),
            ("cos", (1,), float.fromhex("0x1.14a280fb5068cp-1")),
            ("tan", (1,), float.fromhex("0x1.8eb245cbee3a6p0")),
            ("atan2", (1, 0), math.pi / 2),
            ("exp", (1,), math.e),
            ("log", (2,), float.fromhex("0x1.62e42fefa39efp-1")),
            ("pow", (-2, 3), -8),
            ("hypot", (3, 4), 5),
            ("sub", (1, 2), -1),
            ("div", (1, -0.0), -math.inf),
            ("sqrt", (-0.0,), -0.0),
            ("atan2", (-0.0, -0.0), -math.pi),
            ("sqrt", (-1,), math.nan),
            ("pow", (math.nan, 0), 1),
            ("hypot", (math.inf, math.nan), math.inf),
            ("mul", (sys.float_info.max, 2), math.inf),
        ]:
            with self.subTest(op=op, args=args):
                self.assertEqual(ulps(reference(op, *args), expected), 0)

    def test_even_ties(self):
        self.assertEqual(reference("add", 1, 2**-53), 1)
        self.assertEqual(reference("add", 1, 3 * 2**-53), 1 + 2**-51)
        tiny = math.ulp(0.0)
        self.assertEqual(ulps(reference("div", -tiny, 2), -0.0), 0)
        self.assertEqual(reference("div", 3 * tiny, 2), 2 * tiny)
        self.assertEqual(reference("div", 5 * tiny, 2), 2 * tiny)
        # Just above a subnormal midpoint, even though the 53-bit product
        # rounds to that midpoint before subnormalization.
        self.assertEqual(reference("mul", 5 * tiny, 0.1), tiny)

    def test_distance(self):
        self.assertEqual(ulps(-0.0, 0.0), 1)
        self.assertEqual(ulps(-math.ulp(0.0), math.ulp(0.0)), 3)
        self.assertEqual(ulps(-1, math.nextafter(-1, 0)), 1)
        self.assertEqual(ulps(math.nan, 0), math.inf)
        self.assertEqual(ulps(math.inf, sys.float_info.max), math.inf)
        self.assertEqual(ulps(math.inf, -math.inf), math.inf)

    def test_binary32(self):
        self.assertEqual(reference("add", 2**24, 1, bits=32), 2**24)
        self.assertEqual(reference("div", 3 * 2**-149, 2, bits=32), 2**-148)
        self.assertEqual(reference("sqrt", 2, bits=32), 1.4142135381698608)
        self.assertEqual(reference("mul", 2**127, 2, bits=32), math.inf)

    def test_invalid(self):
        for op in ("unknown", "add"):
            with self.assertRaises(ValueError):
                reference(op, 1)
