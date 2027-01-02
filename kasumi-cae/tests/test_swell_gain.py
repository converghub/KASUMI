"""Vorticity data and outward square-root rounding."""

import unittest
from fractions import Fraction as Q

from solvers.swell_gain import identify


class ShearIdentification(unittest.TestCase):
    def test_theorem(self):
        res = identify(["1", "1"], ["1.99", "2.01"])
        self.assertEqual(res["mach"], ["1.9850", "2.0151"])
        self.assertEqual(res["shock"], ["0.4791", "0.5217"])
        self.assertEqual(res, identify(["-1", "-1"], ["-2.01", "-1.99"]))
        self.assertEqual(
            identify([1, 1], [2, 2]),
            {
                "gain": ["2", "2"],
                "mach": ["2.0000", "2.0000"],
                "shock": ["0.5000", "0.5000"],
                "rev": ["1.0000", "1.0000"],
            },
        )

    def test_rational_sweep(self):
        for i in range(1, 201):
            # Synthesize physical traces with rational candidate Mach numbers.
            m = Q(100 + i, 100)
            r = 2 * (m * m - 1) / (3 * m)
            p = m * r
            gain = 3 * m * m / (m * m + 2)
            actual = (m, p * r * (m * m - 1) / (2 * (m * m + 2)), m * (gain - 1) / 2)
            for sign in (1, -1):
                result = identify([sign] * 2, [sign * gain] * 2)
                for key, value in zip(("mach", "shock", "rev"), actual, strict=True):
                    lo, hi = map(Q, result[key])
                    self.assertLessEqual(lo, value)
                    self.assertLessEqual(value, hi)
                    self.assertLessEqual(hi - lo, Q(1, 10000))

    def test_invalid_boxes(self):
        for up, down in (
            ([0, 1], [1, 2]),
            ([-1, 1], [1, 2]),
            ([1, 1], [2, 3]),
            ([1, 2], [2, 2]),
            ([1, 1], [4, 2]),
            ([1, 1], [-2, -1]),
        ):
            with self.assertRaises(ValueError):
                identify(up, down)

    def test_two_uncertain_traces(self):
        self.assertEqual(identify(["9/10", 1], ["1.8", 2])["gain"], ["9/5", "20/9"])
