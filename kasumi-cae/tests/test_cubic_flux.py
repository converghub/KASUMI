"""Cross-check the cubic bounds by evaluating the physical jump directly."""

import json
import random
import unittest
from decimal import Decimal as D
from decimal import Inexact, localcontext
from fractions import Fraction as Q

from solvers.cubic_flux import bounds, evaluate, inverse, rational


def physical(g, m):
    # Unit upstream density and sound speed. Use either exact integer
    # powers or a high-precision decimal with an independent logarithm.
    p = 1 / g
    r = (g + 1) * m**2 / ((g - 1) * m**2 + 2)
    downstream = p * (2 * g * m**2 - (g - 1)) / (g + 1)
    isentropic = p * ((g * r.ln()).exp() if type(g) is D else r ** int(g))
    q = (downstream - isentropic) * m / (r * (g - 1))
    u = m - m / r
    return q * 12 / ((g + 1) * u**3)


def recurrence(g, m, n):
    a, w = Q(2, g + 1), 1 - 1 / m**2
    partial, term = Q(0), Q(2)
    for k in range(1, n + 1):
        partial += term
        term *= w * (2 + k * a) / (k + 3)
    rates = (a, (2 + (n + 1) * a) / (n + 4))
    return tuple(sorted(3 - (1 - w) * (partial + term / (1 - w * t)) for t in rates))


class CubicBounds(unittest.TestCase):
    def test_integer_polynomial_matches_recurrence(self):
        randomizer = random.Random(837)

        def draw():
            return 1 + Q(randomizer.randint(1, 3000), randomizer.randint(1, 3000))

        for _ in range(80):
            g, m, n = draw(), draw(), randomizer.choice((0, 1, 4, 32, 65))
            self.assertEqual(bounds(g, m, n), recurrence(g, m, n))

    def test_nested_bounds_and_exact_inverse_checks(self):
        for exponent in (2, 3, 4, 7, 13):
            g = Q(exponent)
            for m in (Q("1.01"), Q(4, 3), Q(5), Q(1000)):
                ratio = physical(g, m)
                w = 1 - 1 / m**2
                l, h = 1, 3
                for n in (0, 1, 4, 16, 64):
                    lo, hi = bounds(g, m, n)
                    self.assertTrue(l <= lo <= ratio <= hi <= h)
                    self.assertEqual(lo == hi, g == 2)
                    a, b = inverse(g, ratio, n)
                    self.assertTrue(0 < a <= w <= b < 1)
                    self.assertEqual(a == b, g == 2)
                    l, h = lo, hi

    def test_high_precision_postshock_excess(self):
        with localcontext() as ctx:
            ctx.prec = 720
            eps = D("1e-60")
            for g in (1 + eps, D("1.4"), 2 - eps, 2 + eps, D("1e60")):
                for m in (1 + eps, D("1.25"), D(2), D("1e60")):
                    ratio = Q(physical(g, m))
                    for n in (0, 1, 3):
                        lo, hi = bounds(Q(g), Q(m), n)
                        self.assertTrue(lo < ratio < hi, (g, m, n))

    def test_inverse_resolves_both_ends_of_the_strength_interval(self):
        # Both distances to the nearest endpoint are smaller than 2^-64.
        for m in (1 + Q(1, 10**60), Q(10**30)):
            w = 1 - 1 / m**2
            ratio = physical(Q(3), m)
            lo, hi = inverse(3, ratio, 64)
            self.assertTrue(0 < lo <= w <= hi < 1)
            self.assertLess((hi - lo) / min(w, 1 - w), Q(1, 10**19))

    def test_exact_inverse_noninteger_gamma(self):
        # Choose r so that r**g is rational even for fractional g.
        # Work in units of upstream density and shock-frame speed.
        for g, z in ((Q(7, 5), Q(6, 5)), (Q(9, 4), Q(21, 20))):
            r = z**g.denominator
            u = 1 - 1 / r
            p = (2 - (g + 1) * u) / (2 * g)
            heat = (p + u - p * z**g.numerator) / (r * (g - 1))
            result = evaluate(g, 1, u, None, 48, heat)
            self.assertEqual(result["compatibility"], "compatible")
            l, h = map(Q, result["inverse_w"])
            self.assertTrue(l <= 1 - g * p <= h)
            a, b = map(Q, result["inverse_mach"])
            self.assertTrue(a**2 * g * p <= 1 <= b**2 * g * p)

    def test_recovered_pressures_and_compression(self):
        for g, m in ((Q(7, 5), Q(8, 7)), (Q(3), Q("1234.5"))):
            rho, u = Q(23, 17), Q(100, 7)
            report = evaluate(g, rho, u, m, 32)
            state = report["state"]
            p, d, r = map(
                Q,
                (
                    state["effective_pressure"],
                    state["pressure_rise"],
                    state["compression"],
                ),
            )
            upstream = d / (rho * u)
            self.assertEqual(rho * upstream**2, g * p * m**2)
            self.assertEqual(upstream, r * (upstream - u))
            self.assertEqual(
                g * p / (rho * (g - 1)) + upstream**2 / 2,
                g * (p + d) / (r * rho * (g - 1)) + (upstream - u) ** 2 / 2,
            )
            self.assertEqual(Q(state["w"]), 1 - 1 / m**2)
            self.assertEqual(report["compatibility"], "unchecked")

    def test_known_mach_compatibility_uses_unrounded_values(self):
        # At g=2, Mach=4 the exact flux is 2/3. Neither printed endpoint
        # equals it, so reading one as exact must fail.
        report = evaluate(2, 1, 1, 4, 0, Q(2, 3))
        self.assertTrue(report["exact"])
        self.assertFalse(report["open"])
        self.assertEqual(report["compatibility"], "compatible")
        self.assertEqual(report["state"]["compression"], "8/3")
        self.assertIsNone(report["minimax"])
        self.assertIsNone(report["inverse_mach"])
        l, h = map(Q, report["heat"])
        self.assertTrue(l < Q(2, 3) < h)
        for measured in (l, h):
            result = evaluate(2, 1, 1, 4, 32, measured)
            self.assertEqual(result["compatibility"], "excluded")

        # The supplied heat equals the physical value, but a non-point
        # enclosure cannot by itself certify the equality.
        result = evaluate(3, 1, 1, 2, 32, Q(52, 75))
        self.assertFalse(result["exact"])
        self.assertEqual(result["compatibility"], "undetermined")
        self.assertEqual(evaluate(3, 1, 1, 2, 32, 1)["compatibility"], "excluded")

    def test_unknown_mach_open_interval_and_minimax(self):
        for q in (None, -1, 0, Q(1, 3), 1, 2):
            result = evaluate(3, 1, 1, None, 0, q)
            self.assertTrue(result["open"])
            self.assertIsNone(result["state"])
            self.assertEqual(result["baseline"], "1/3")
            self.assertEqual(result["minimax"], {"estimate": "2/3", "abs_error": "1/3"})
            self.assertEqual(result["correction"], ["1", "3"])
            self.assertIsNone(result["inverse_w"])
            self.assertIsNone(result["inverse_mach"])
            self.assertEqual(
                result["compatibility"], "unchecked" if q is None else "excluded"
            )
        for g in (2, 3, 4, 5):
            for m in (Q(1001, 1000), Q(5, 4), Q(15)):
                q = physical(Q(g), m) * (g + 1) / 12
                result = evaluate(g, 1, 1, None, 32, q)
                self.assertEqual(result["compatibility"], "compatible")
                lo, hi = map(Q, result["inverse_mach"])
                self.assertTrue(lo <= m <= hi)
                a, b = map(Q, result["inverse_w"])
                self.assertTrue(a <= 1 - 1 / m**2 <= b)

    def test_extreme_rational_and_directed_text(self):
        large = 10**63
        for g, m in ((1 + Q(1, large), large), (large, 1 + Q(1, large))):
            lo, hi = bounds(g, m, 256)
            with localcontext() as ctx:
                ctx.prec = 2
                ctx.Emax = 2
                ctx.traps[Inexact] = True
                result = evaluate(g, large, Q(1, large), m, 256)
            l, h = map(Q, result["correction"])
            self.assertTrue(l <= lo <= hi <= h)
            self.assertLess((lo - l) + (h - hi), Q(1, 10**34))
            self.assertLess(len(json.dumps(result)), 4096)
        # w can round to one while the independent Mach upper bound is finite.
        result = evaluate(2, 1, 1, None, 16, Q(3, 4) - Q(1, large))
        self.assertEqual(Q(result["inverse_w"][1]), 1)
        a, b = map(Q, result["inverse_mach"])
        self.assertTrue(1 < a < b)
        self.assertLess(b / a - 1, Q(1, 10**34))

    def test_input_limits(self):
        for text in ("1.25", "+1.250e+0", "5/4", " 12.5e-1 "):
            self.assertEqual(rational(text), Q(5, 4))
        for bad in (True, 1, "nan", "1/0", "1e999999", "1e64", "1e-64", "3" * 161):
            with self.assertRaises(ValueError):
                rational(bad)
        for args in (
            (1, 1, 1, None, 0),
            (2, 0, 1, 3, 1),
            (2, 1, -1, 3, 1),
            (2, 1, 1, 1, 1),
            (2, 1, 1, None, True),
            (2, 1, 1, None, 257),
            (2, 1, 1, 2, -1),
            (2.0, 1, 1, 3, 0),
            (2, True, 1, 3, 0),
            (2, 1, 1, 3, 0, 0.5),
        ):
            with self.assertRaises(ValueError):
                evaluate(*args)
        for ratio, bits in ((1, 64), (3, 64), (2, 0), (2, 129), (2, 1.0)):
            with self.assertRaises(ValueError):
                inverse(2, ratio, 0, bits=bits)
