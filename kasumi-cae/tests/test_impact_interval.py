"""Independent rational oracles for the impact solver's interval arithmetic."""

import itertools
import operator
import unittest
from concurrent.futures import ThreadPoolExecutor
from decimal import ROUND_UP, Decimal, Inexact, localcontext
from fractions import Fraction as Q
from threading import Barrier

from solvers.impact_interval import I, precision


def exp_bounds(x, count=96):
    """Taylor series on [-3, 3]. Tail ratios are at most 1/2 past count."""
    x = Q(x)
    term = total = Q(1)
    for k in range(1, count + 1):
        term *= abs(x) / k
        total += term
    upper = total + 2 * term * abs(x) / (count + 1)
    return (total, upper) if x >= 0 else (1 / upper, 1 / total)


def log_bounds(x, count=160):
    """log(x) = 2 atanh(z). Bound the omitted terms by a geometric sum."""
    x = Q(x)
    z = abs((x - 1) / (x + 1))
    term = 2 * z
    total = Q(0)
    for k in range(count):
        total += term / (2 * k + 1)
        term *= z * z
    upper = total + term / ((2 * count + 1) * (1 - z * z))
    return (total, upper) if x >= 1 else (-upper, -total)


class IntervalTests(unittest.TestCase):
    def encloses(self, value, lo, hi):
        self.assertLessEqual(value.lo, lo)
        self.assertLessEqual(lo, hi)
        self.assertLessEqual(hi, value.hi)

    def tight(self, value, bits=192):
        self.assertLessEqual(value.width * (1 << bits), abs(value.mid))

    def test_exact_fractions_and_points(self):
        x = I(Q(1, 3), Q(3, 7))
        for q in (x.lo, x.hi, x.mid, x.width):
            self.assertIs(type(q), Q)
        self.assertEqual((x.mid, x.width), (Q(8, 21), Q(2, 21)))
        p = Q(19, 41)
        for q in (3, Q(-4, 13)):
            for op in (operator.add, operator.sub, operator.mul, operator.truediv):
                self.assertEqual(op(I(p), q), I(op(p, q)))
                self.assertEqual(op(q, I(p)), I(op(q, p)))
        self.assertEqual(-x, I(Q(-3, 7), Q(-1, 3)))
        self.assertEqual(abs(-x), x)
        self.assertEqual(abs(x), x)
        self.assertEqual(abs(I(-4, 3)), I(0, 4))

    def test_arithmetic_rectangles(self):
        intervals = [
            I(a, b)
            for a, b in itertools.combinations_with_replacement(
                [Q(-3), Q(-1, 7), Q(0), Q(1, 3), Q(2)], 2
            )
        ]
        for x, y in itertools.product(intervals, repeat=2):
            for op in (operator.add, operator.sub, operator.mul, operator.truediv):
                if op is operator.truediv and y.lo <= 0 <= y.hi:
                    with self.assertRaises(ZeroDivisionError):
                        op(x, y)
                    continue
                corners = [op(a, b) for a in (x.lo, x.hi) for b in (y.lo, y.hi)]
                self.assertEqual(op(x, y), I(min(corners), max(corners)))

    def test_compression_rounds_outwards_at_both_scales(self):
        tiny = I(Q(1, (1 << 8191) + 13), 1)
        self.assertEqual(tiny + 0, tiny)
        for q in (Q(1, (1 << 500) + 1), Q((1 << 650) + 7, 3)):
            for point in (q, -q):
                lo, hi = point, point + abs(q) / (1 << 300)
                value = I(lo, hi) + 0
                self.encloses(value, lo, hi)
                self.tight(value)
        # A long chain of non-dyadic products should not accumulate the
        # full exact denominator, even though both true extrema are known.
        x, factor = I(Q(-1, 3), Q(1, 11)), Q(10002, 10001)
        y = x
        for _ in range(500):
            y *= factor
        lo, hi = x.lo * factor**500, x.hi * factor**500
        self.encloses(y, lo, hi)
        self.assertLess(y.width - (hi - lo), Q(1, 1 << 192))
        self.assertLess(y.lo.denominator.bit_length(), 512)

    def test_integer_powers(self):
        for y in (2, Q(2), I(2)):
            self.assertEqual(I(-5, 3) ** y, I(0, 25))
        self.assertEqual(I(-5, 3) ** 3, I(-125, 27))
        self.assertEqual(I(-5, -3) ** -2, I(Q(1, 25), Q(1, 9)))
        self.assertEqual(I(-5, -3) ** -3, I(Q(-1, 27), Q(-1, 125)))
        self.assertEqual(I(2, 5) ** -1, I(Q(1, 5), Q(1, 2)))
        self.assertEqual(I(0) ** 0, I(1))
        self.assertEqual(I(0) ** 5, I(0))
        self.assertEqual(I(Q(-1, 3)) ** 17, I(Q(-1, 3) ** 17))
        self.assertEqual(I(-1) ** (10**100 + 1), I(-1))

    def test_sqrt_integer_certificates(self):
        q = Q(123456789, 101)
        self.assertEqual(I(q * q).sqrt(), I(q))
        self.assertEqual(I(0, 9).sqrt(), I(0, 3))
        self.assertEqual(I(Q(4, 9)) ** Q(-1, 2), I(Q(3, 2)))
        self.assertEqual(Q(4, 9) ** I(Q(1, 2)), I(Q(2, 3)))
        for a in (Q(2), Q(7, 13), Q(5, 1 << 3201), Q(3 << 2900)):
            r = I(a).sqrt()
            self.assertGreater(r.lo, 0)
            self.assertLess(r.lo**2, a)
            self.assertGreater(r.hi**2, a)
            self.tight(r)

    def test_transcendentals_against_rational_series(self):
        self.assertEqual(I(0).exp(), I(1))
        self.assertEqual(I(1).log(), I(0))
        for q in (Q(1, 3), Q(9, 10), Q(11, 10), Q(2), Q(3)):
            r = I(q).log()
            self.encloses(r, *log_bounds(q))
            self.tight(r)
            for x in (q, -q):
                r = I(x).exp()
                self.encloses(r, *exp_bounds(x))
                self.tight(r)
        self.encloses(I(-2, 3).exp(), exp_bounds(Q(-2))[0], exp_bounds(Q(3))[1])
        self.encloses(I(Q(1, 3), 2).log(), log_bounds(Q(1, 3))[0], log_bounds(Q(2))[1])
        with precision(1024):
            r = I(2).log()
            self.encloses(r, *log_bounds(Q(2), 400))
            self.tight(r, 1024)
            r = I(-1).exp()
            self.encloses(r, *exp_bounds(Q(-1), 200))
            self.tight(r, 1024)

    def test_log_near_one_and_extreme_scales(self):
        for k in (128, 1800):
            for sign in (-1, 1):
                q = 1 + Q(sign, (1 << k) + 3)
                r = I(q).log()
                self.encloses(r, *log_bounds(q, 3))
                self.assertGreater((sign * r).lo, 0)
                self.tight(r)
        for x in (4096, -4096):
            r = I(x).exp()
            self.tight(r)
            self.encloses(r.log(), x, x)

    def test_exp_near_zero_preserves_small_pressure_differences(self):
        for sign in (-1, 1):
            x = Q(sign, (1 << 900) + 7)
            r = I(x).exp()
            self.encloses(r, *exp_bounds(x, 4))
            self.assertGreater((sign * (r - 1)).lo, 0)
            self.tight(r - 1)
            power = I(1 + x) ** Q(1, 7)
            self.assertLessEqual(power.lo**7, 1 + x)
            self.assertGreaterEqual(power.hi**7, 1 + x)
            self.tight(power - 1)

    def test_real_powers_at_all_rectangle_corners(self):
        for x in (I(Q(3, 5), Q(7, 4)), I(Q(1, 4), Q(2, 3)), I(2, 3)):
            for y in (I(Q(-2, 3), Q(5, 7)), I(Q(-3, 4), Q(-2, 5)), I(Q(1, 7))):
                r = x**y
                self.assertGreater(r.lo, 0)
                for a, b in itertools.product((x.lo, x.hi), (y.lo, y.hi)):
                    # Raise to the positive integer denominator to check
                    # each corner without using a floating power operation.
                    self.assertLessEqual(r.lo**b.denominator, a**b.numerator)
                    self.assertGreaterEqual(r.hi**b.denominator, a**b.numerator)
        self.assertEqual(1 ** I(-3, 7), I(1))
        self.assertEqual(I(1) ** Q(97, 103), I(1))

    def test_large_denominator_power(self):
        x, y = Q(4, 3), Q((1 << 223) + 7, (1 << 226) + 31)
        scale = 1 << 300
        lo, hi = log_bounds(x)
        # Bound the exponent by simple rationals before the Taylor series.
        a = Q((lo * y * scale) // 1, scale)
        b = Q((hi * y * scale) // 1 + 1, scale)
        r = I(x) ** y
        self.encloses(r, exp_bounds(a, 50)[0], exp_bounds(b, 50)[1])
        self.tight(r)

    def test_precision_restored_and_thread_local(self):
        default = I(2).sqrt()
        with precision(192):
            self.assertEqual(default, I(2).sqrt())
        with precision(80):
            low = I(2).sqrt()
            self.assertGreater(low.width, default.width)
            with self.assertRaises(ValueError), precision(1024):
                self.assertLess(I(2).sqrt().width, default.width)
                I(0).log()
            self.assertEqual(low, I(2).sqrt())
        self.assertEqual(default, I(2).sqrt())
        barrier = Barrier(2, timeout=10)

        def sample(bits):
            with precision(bits):
                barrier.wait()
                value = I(2).sqrt()
                barrier.wait()
            return value, I(2).sqrt()

        with ThreadPoolExecutor(max_workers=2) as pool:
            a, b = pool.map(sample, (80, 192))
        self.assertEqual(a, (low, default))
        self.assertEqual(b, (default, default))

    def test_decimal_context_is_isolated(self):
        x = I(Q(5, 7), Q(7, 5))
        expected = (x.log(), x.exp())
        with localcontext() as ctx:
            ctx.clear_flags()
            ctx.prec, ctx.rounding = 3, ROUND_UP
            ctx.Emin, ctx.Emax = -1, 1
            ctx.traps[Inexact] = True
            self.assertEqual((x.log(), x.exp()), expected)
            self.assertFalse(any(ctx.flags.values()))

    def test_invalid_inputs_and_domains(self):
        for bad in (True, False, 1.0, float("nan"), "2", None, Decimal("1.5")):
            with self.assertRaises(ValueError):
                I(bad)
            with self.assertRaises(ValueError):
                I(0, bad)
            for op in (operator.add, operator.sub, operator.mul, operator.truediv, pow):
                with self.assertRaises(ValueError):
                    op(I(2), bad)
                with self.assertRaises(ValueError):
                    op(bad, I(2))
        for bits in (79, 1025, True, 80.0, Q(192)):
            with self.assertRaises(ValueError), precision(bits):
                self.fail("invalid precision accepted")
        with self.assertRaises(ValueError):
            I(1, 0)
        with self.assertRaises(ValueError):
            I(-1, 2).sqrt()
        with self.assertRaises(ValueError):
            I(0, 2).log()
        with self.assertRaises(ValueError):
            I(-3, -1) ** Q(1, 3)
        with self.assertRaises(ValueError):
            I(-1, 1) ** I(-2, 2)
        for x in (I(-1, 0), I(0), I(0, 1), I(-1, 1)):
            with self.assertRaises(ZeroDivisionError):
                1 / x
            with self.assertRaises(ZeroDivisionError):
                x**-2

    def test_resource_limits(self):
        for x in (-4097, 4097, 1 << 1024):
            with self.assertRaises(OverflowError):
                I(x).exp()
        with self.assertRaises(OverflowError):
            I(1 << 8192)
        with self.assertRaises(OverflowError):
            I(Q(1, 1 << 8192))
        with self.assertRaises(OverflowError):
            I(1 << 5000) * (1 << 5000)
        for n in (10**100, -(10**100)):
            with self.assertRaises(OverflowError):
                I(Q(2, 3)) ** n
