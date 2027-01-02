"""Test the direct rational heating formula independently of root counting."""

import unittest
from fractions import Fraction as Q

from solvers.parcel_zeros import isolate


def signal(turns, t):
    # J follows from integrating the first law with factor v(t).
    return sum(
        (t + ((t - s) ** 3 + s**3) / 3) / (1 + (t - s) ** 2) - t for s in map(Q, turns)
    )


class ParcelZeros(unittest.TestCase):
    def check_events(self, turns, types):
        report = isolate(turns, width="1e-15")
        self.assertEqual(report["upper"], 2 * len(turns) - 1)
        self.assertEqual([e["kind"] for e in report["events"]], types)
        last = Q(0)
        result = []
        for e in report["events"]:
            a, b = map(Q, e["time"])
            self.assertLessEqual(last, a)
            self.assertLess(a, b)
            self.assertLessEqual(b - a, Q("1e-15"))
            self.assertGreater(signal(turns, a) * e["before"], 0)
            self.assertGreater(signal(turns, b) * e["after"], 0)
            result.append((a, b))
            last = b
        self.assertLessEqual(last, 2 * max(map(Q, turns)))
        return result

    def test_delayed(self):
        for n in range(1, 7):
            self.check_events([12**i for i in range(n)], ["crossing"] * (2 * n - 1))

    def test_synchronous_and_exact_hit(self):
        for s in ["1/3", "1", "100000"]:
            [(a, b)] = self.check_events([s] * 4, ["crossing"])
            self.assertTrue(a < 3 * Q(s) / 2 < b)

    def test_touch_and_splitting(self):
        # With D_s=1+(t-s)^2 the sum is -6t²(t-4)²(t-15)/(D_2 D_11).
        base = [2] * 5 + [11] * 4
        for t in map(Q, ("0", "3/2", "4", "9", "15", "21")):
            self.assertEqual(
                signal(base, t),
                -6
                * t**2
                * (t - 4) ** 2
                * (t - 15)
                / ((1 + (t - 2) ** 2) * (1 + (t - 11) ** 2)),
            )
        [(a, b), (c, d)] = self.check_events(base, ["touch", "crossing"])
        self.assertTrue(a < 4 < b < c < 15 < d)
        [(a, b), (c, d), _] = self.check_events(
            [2] * 5 + [Q(11) + Q("1e-20")] * 4, ["crossing"] * 3
        )
        self.assertTrue(a < b < 4 < c < d)
        self.check_events([2] * 5 + [Q(11) - Q("1e-20")] * 4, ["crossing"])

    def test_tiny_time_and_coarse_width(self):
        for t, width in [(1, 2), ("1e-13", "1e-12")]:
            [event] = isolate([t], width)["events"]
            a, b = map(Q, event["time"])
            self.assertTrue(0 < a < 3 * Q(t) / 2 < b)
            self.assertGreater(signal([t], a), 0)
            self.assertLess(signal([t], b), 0)

    def test_preconditions(self):
        for args in [([], 1), ([1, 0], 1), ([-2], 1), ([1], 0)]:
            with self.assertRaises(ValueError):
                isolate(*args)
        with self.assertRaises(TypeError):
            isolate([2, 11.0])
