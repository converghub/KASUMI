"""Independent checks on the inversion of a noninitial heat zero."""

import unittest
from fractions import Fraction as Q

from scipy.integrate import quad
from scipy.optimize import brentq

from solvers import rebound as rv


class Rebound(unittest.TestCase):
    def test_unit_parameter(self):
        # Both rational times are proved in Rebound.time_bracket.
        t = Q("1.687807240304805")
        for err in [Q("5e-15"), Q(".0001")]:
            r = rv.estimate(t, err, 64)
            lo, hi = map(Q, r["compression"])
            a, b = map(Q, r["c"])
            self.assertLess(lo, Q(1, 2))
            self.assertGreater(hi, Q(1, 2))
            self.assertTrue(a < 1 < b)
            self.assertLess(hi - lo, 175 * (2 * err) + Q(2, rv.TICKS))
            self.assertEqual(list(map(Q, r["maxPressureError"])), [a / 128, b / 128])
        self.assertGreater(lo, Q(".498983"))
        self.assertLess(hi, Q(".501015"))
        self.assertLess(Q(rv.estimate("1.68780724030481")["c"][1]), 1)
        self.assertGreater(Q(rv.estimate("1.68780724030480")["c"][0]), 1)

    def test_quadrature(self):
        # Integrate the moment instead of evaluating the arctangent primitive.
        for c in (0.001, 0.1, 0.5, 2.0, 8.0, 120.0, 2500.0):

            def moment(u, c=c):
                return quad(
                    lambda x: (x * x - u * u) * x * x / (1 + c * x * x),
                    -1,
                    u,
                    points=[0],
                    epsabs=1e-14,
                    epsrel=1e-13,
                )[0]

            t = 1 + brentq(moment, 0.5, 0.73, xtol=1e-14)
            result = rv.estimate(str(t), "1e-9")
            a, b = map(Q, result["c"])
            self.assertTrue(a < c < b)
            self.assertLess(b - a, c * 0.0001)

    def test_limits(self):
        both = rv.estimate("1.6", "1")
        self.assertEqual(both["compression"], ["0", "1"])
        self.assertEqual(both["c"], ["0", None])
        self.assertEqual(both["maxPressureError"], ["0", None])
        left = rv.estimate("1.501", "0.001")
        self.assertTrue(left["clipped"])
        self.assertIsNone(left["c"][1])
        self.assertGreater(Q(left["c"][0]), 10000)
        right = rv.estimate("1.73", "0.01")
        self.assertTrue(right["clipped"])
        self.assertEqual(right["c"][0], "0")
        self.assertLess(Q(right["c"][1]), Q(".05"))
        for t, e, n in [
            ("1.5", 0, 8),
            ("1.3", ".2", 1),
            ("1.723", 0, 8),
            ("1.7", "-.01", 1),
            ("1.7", 0, 0),
        ]:
            with self.assertRaises(ValueError):
                rv.estimate(t, e, n)
        with self.assertRaises(TypeError):
            rv.estimate(1.7)

    def test_near_boundary_is_finite(self):
        r = rv.estimate("1.5000000000000000001")
        self.assertFalse(r["clipped"])
        lo, hi = map(Q, r["c"])
        self.assertTrue(2 * 10**37 < lo < hi < 4 * 10**37)
        self.assertEqual(Q(r["maxPressureError"][1]), hi / 16)

    def test_direction_and_width(self):
        prev = Q(1)
        for tick in range(1501, 1723):
            r = rv.estimate(Q(tick, 1000))
            lo, hi = map(Q, r["compression"])
            self.assertEqual(hi - lo, Q(1, rv.TICKS))
            self.assertLess(hi, prev)
            self.assertFalse(r["clipped"])
            prev = lo
