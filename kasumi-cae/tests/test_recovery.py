"""Adversarial rounding cells and abstention at ambiguous last bits."""

import math
import sys
import unittest
from fractions import Fraction as Q

from solvers.recovery import cell


class Recovery(unittest.TestCase):
    def test_midpoints(self):
        values = [
            0.0,
            math.ulp(0.0),
            sys.float_info.min,
            1.0,
            0.125,
            math.nextafter(1.0, 0.0),
            math.nextafter(1.0, math.inf),
            123.456,
            1.0e245,
        ]
        for v in values:
            a = Q(v)
            b = Q(math.nextafter(v, math.inf))
            mid = (a + b) / 2
            s = (b - a) / 2**100
            for sign in [1, -1]:

                def check(x, y, expected, sign=sign):
                    x, y = sorted((x * sign, y * sign))
                    got = cell(x, y)
                    if expected is None:
                        self.assertIsNone(got)
                    else:
                        self.assertEqual(got.hex(), float(sign * expected).hex())

                check(mid, mid, mid)
                check(a + 2 * s, mid - s, a + s)
                check(mid + s, b, b)
                check(mid - s, mid + s, None)
                if float(mid) == v:
                    check(mid - s, mid, a + s)
                    check(mid, mid + s, None)
                else:
                    check(mid - s, mid, None)
                    check(mid, mid + s, b)

    def test_zero_and_overflow(self):
        u = Q(math.ulp(0.0))
        self.assertEqual(cell(Q(0), Q(0)).hex(), (0.0).hex())
        self.assertIsNone(cell(-u / 5, u / 5))
        self.assertIsNone(cell(-u / 10, Q(0)))
        self.assertIsNone(cell(Q(2**1024), Q(2**1024)))
        m = Q(sys.float_info.max)
        self.assertIsNone(cell(m, m))
        with self.assertRaises(ValueError):
            cell(Q(1), Q(0))


if __name__ == "__main__":
    unittest.main()
