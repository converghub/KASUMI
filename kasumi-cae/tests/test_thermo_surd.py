"""Exact arithmetic, order and decimal enclosure tests for the caloric solver."""

import operator
import unittest
from dataclasses import FrozenInstanceError
from fractions import Fraction as Q
from random import Random

from solvers.thermo_surd import Surd, quadratic_roots

_ARITHMETIC = (operator.add, operator.sub, operator.mul, operator.truediv)
_ORDER = (operator.lt, operator.le, operator.eq, operator.ne, operator.ge, operator.gt)


def between_integers(rng, n):
    """Build an irrational strictly between n and n+1 with either radical sign."""
    p, q = rng.randrange(1000), rng.randrange(2, 100)
    # p/q < sqrt(d) < (p+1)/q, and the factor |b| is strictly below q.
    d = Q(2 * p * p + 1, 2 * q * q)
    b = Q(rng.choice((-1, 1)) * rng.randrange(1, q), rng.randrange(1, 7))
    return Surd(n - b * Q(p if b > 0 else p + 1, q), b, d)


class SurdTests(unittest.TestCase):
    def test_normalization_and_immutability(self):
        huge = Q(10**1500 + 7, 10**1200 + 3)
        for x, expected in (
            (Surd(3), 3),
            (Surd(4, -3, 0), 4),
            (Surd(-1, 0, 2), -1),
            (Surd(0, -3, Q(9, 16)), Q(-9, 4)),
            (Surd(-huge, 1, huge**2), 0),
        ):
            self.assertEqual((x.a, x.b, x.d), (expected, 0, 0))
            self.assertEqual(x.coefficients(5), (expected, 0))
            self.assertIs(bool(x), bool(expected))
            for field in (x.a, x.b, x.d):
                self.assertIs(type(field), Q)
        x = Surd(0, 1, Q(1, 3))
        self.assertTrue(x)
        self.assertEqual((x.a, x.b, x.d), (0, 1, Q(1, 3)))
        self.assertFalse(hasattr(x, "__dict__"))
        with self.assertRaises(FrozenInstanceError):
            x.a = Q(2)
        self.assertIsNone(Surd.__hash__)
        with self.assertRaises(TypeError):
            hash(x)

    def test_invalid_inputs(self):
        x = Surd(1)
        for bad in (False, True, 1.0, float("nan"), "1", None):
            for i in range(3):
                args = [1, 0, 0]
                args[i] = bad
                self.assertRaises(TypeError, Surd, *args)
                self.assertRaises(TypeError, quadratic_roots, *args)
            self.assertRaises(TypeError, x.coefficients, bad)
            self.assertRaises(TypeError, x.bracket, bad)
            self.assertRaises(TypeError, operator.pow, x, bad)
            for left, right in ((x, bad), (bad, x)):
                self.assertNotEqual(left, right)
                for op in (
                    *_ARITHMETIC,
                    operator.lt,
                    operator.le,
                    operator.gt,
                    operator.ge,
                ):
                    self.assertRaises(TypeError, op, left, right)
        self.assertRaises(TypeError, x.bracket, Q(2))
        self.assertRaises(TypeError, operator.pow, x, Q(1, 2))
        self.assertRaises(ValueError, Surd, 1, 0, -1)
        self.assertRaises(ValueError, x.coefficients, Q(-1, 3))
        for digits in (-1, 1001):
            self.assertRaises(ValueError, x.bracket, digits)

    def test_basis_and_field_arithmetic(self):
        x, y = Surd(1, 1, 8), Surd(2, -3, 2)
        self.assertEqual(x.coefficients(2), (1, 2))
        self.assertEqual(x.coefficients(Q(8, 9)), (1, 3))
        self.assertEqual(x + y, Surd(3, -1, 2))
        self.assertEqual(y + x, x + y)
        self.assertEqual(x - y, Surd(-1, 5, 2))
        self.assertEqual(y - x, -(x - y))
        self.assertEqual(x * y, Surd(-10, 1, 2))
        self.assertEqual(y * x, x * y)
        self.assertEqual(x / y, Surd(-1, Q(-1, 2), 2))
        self.assertEqual(y / x, Surd(-2, 1, 2))
        self.assertEqual(abs(y), -y)
        self.assertEqual(abs(x), x)
        self.assertEqual(x - Surd(1, 2, 2), 0)
        self.assertEqual((x / Surd(1, 2, 2)).d, 0)
        for d in (0, 1, 3, Q(1, 9)):
            self.assertRaises(ValueError, x.coefficients, d)
        z = Surd(0, 1, 3)
        for op in _ARITHMETIC:
            self.assertRaises(ValueError, op, x, z)
            self.assertRaises(ValueError, op, z, x)

    def test_rational_operands_in_both_orders(self):
        x = Surd(1, 2, 2)
        for q in (2, Q(-3, 5)):
            for c in (q, Surd(q)):
                self.assertEqual(x + c, Surd(1 + q, 2, 2))
                self.assertEqual(c + x, x + c)
                self.assertEqual(x - c, Surd(1 - q, 2, 2))
                self.assertEqual(c - x, Surd(q - 1, -2, 2))
                self.assertEqual(x * c, Surd(q, 2 * q, 2))
                self.assertEqual(c * x, x * c)
                self.assertEqual(x / c, Surd(Q(1) / q, Q(2) / q, 2))
                self.assertEqual(c / x, Surd(-Q(q) / 7, 2 * Q(q) / 7, 2))
                self.assertOrder(c, x, -1)
                self.assertOrder(c, Surd(q), 0)
        self.assertEqual(sum((x, -x, x)), x)
        for zero in (0, Q(0), Surd(0), Surd(-2, 1, 4)):
            self.assertRaises(ZeroDivisionError, operator.truediv, x, zero)
        for numerator in (0, 1, Q(-1, 2), x):
            self.assertRaises(ZeroDivisionError, operator.truediv, numerator, Surd(0))

    def test_integer_powers(self):
        x = Surd(1, 1, 2)
        self.assertEqual(x**0, 1)
        self.assertEqual(Surd(0) ** 0, 1)
        self.assertEqual(Surd(Q(-2, 3)) ** -3, Q(-27, 8))
        self.assertEqual(x**3, Surd(7, 5, 2))
        self.assertEqual(x**-3, Surd(-7, 5, 2))
        self.assertEqual(x**123 * x**-123, 1)
        self.assertEqual(Surd(0, 1, 2) ** 2048, 2**1024)
        self.assertRaises(ZeroDivisionError, operator.pow, Surd(0), -1)

    def assertOrder(self, x, y, sign):
        for op in _ORDER:
            self.assertIs(op(x, y), op(sign, 0), (op, x, y))
            self.assertIs(op(y, x), op(0, sign), (op, y, x))

    def test_random_order_from_known_integer_gaps(self):
        rng = Random(784219)
        for _ in range(120):
            n = rng.randrange(-100, 101)
            x, y = between_integers(rng, n), between_integers(rng, n + 1)
            self.assertOrder(x, y, -1)
            self.assertOrder(x, n, 1)
            self.assertOrder(x, Q(n + 1), -1)
            factor = Q(rng.randrange(2, 100), rng.randrange(1, 100))
            same = Surd(x.a, x.b / factor, x.d * factor**2)
            self.assertOrder(x, same, 0)
            self.assertEqual(x / same, 1)

    def test_random_arithmetic_with_equivalent_bases(self):
        rng = Random(219278)
        for _ in range(60):
            x = between_integers(rng, rng.randrange(-100, 101))
            factor = Q(rng.randrange(1, 100), rng.randrange(1, 100))
            y = Surd(Q(rng.randrange(-50, 50), 7), -x.b / factor, x.d * factor**2)
            self.assertEqual((x + y).d, 0)
            self.assertEqual((x + y) - y, x)
            self.assertEqual((x * y) / y, x)
            self.assertEqual((x / y) * y, x)
            self.assertEqual((x - y) * (x + y), x**2 - y**2)
            self.assertEqual(x**-3 * x * x * x, 1)

    def test_large_cancellation_beyond_decimal_limit(self):
        n = 10**1300
        x = Surd(-n, 1, n * n + 1)
        y = Surd(-n - 1, 1, (n + 1) ** 2 + 1)
        # x = 1 / (sqrt(n²+1) + n), strictly decreasing in n.
        self.assertOrder(x, y, 1)
        self.assertOrder(-x, -y, -1)
        self.assertOrder(x, Q(1, 2 * n + 1), 1)
        self.assertOrder(x, Q(1, 2 * n), -1)
        step = Q(1, 10**1000)
        for t in (x, y):
            self.assertEqual(t.bracket(1000), (0, step))
            self.assertEqual((-t).bracket(1000), (-step, 0))
        factor = Q(n + 1, n - 1)
        self.assertEqual(x.coefficients(x.d * factor**2), (-n, 1 / factor))

    def test_exact_grid_hits_and_outward_rounding(self):
        self.assertEqual(Surd(-7).bracket(0), (-7, -7))
        self.assertEqual(Surd(Q(-1, 8)).bracket(3), (Q(-1, 8), Q(-1, 8)))
        self.assertEqual(Surd(Q(-1, 8)).bracket(2), (Q(-13, 100), Q(-12, 100)))
        self.assertEqual(Surd(Q(1, 3)).bracket(0), (0, 1))
        self.assertEqual(
            Surd(0, 1, 2).bracket(),
            (Q(1414213562373, 10**12), Q(1414213562374, 10**12)),
        )
        rng = Random(34281)
        for _ in range(100):
            x = between_integers(rng, rng.randrange(-100, 101))
            digits = rng.randrange(0, 1001)
            lo, hi = x.bracket(digits)
            self.assertIs(type(lo), Q)
            self.assertIs(type(hi), Q)
            self.assertEqual(hi - lo, Q(1, 10**digits))
            self.assertEqual((lo * 10**digits).denominator, 1)
            # Check the endpoints by rational squares, independent of Surd order.
            low, high = (lo - x.a, hi - x.a) if x.b > 0 else (x.a - hi, x.a - lo)
            self.assertGreater(high, 0)
            self.assertLess(max(0, low) ** 2, x.b * x.b * x.d)
            self.assertGreater(high**2, x.b * x.b * x.d)


class QuadraticRootTests(unittest.TestCase):
    def test_constant_linear_and_repeated_roots(self):
        self.assertRaises(ValueError, quadratic_roots, 0, 0, 0)
        self.assertEqual(quadratic_roots(0, 0, 1), ())
        self.assertEqual(quadratic_roots(0, Q(2, 3), 1), (Q(-3, 2),))
        self.assertEqual(quadratic_roots(-1, 2, -1), (1,))
        self.assertEqual(quadratic_roots(1, 0, 1), ())
        self.assertEqual(quadratic_roots(-2, 1, 1), (Q(-1, 2), 1))
        self.assertEqual(quadratic_roots(-1, 0, 2), (Surd(0, -1, 2), Surd(0, 1, 2)))

    def test_substitution_and_vieta(self):
        rng = Random(67234)
        for _ in range(120):
            a = Q(rng.choice((-1, 1)) * rng.randrange(1, 20), rng.randrange(1, 20))
            b, c = (Q(rng.randrange(-20, 21), rng.randrange(1, 20)) for _ in range(2))
            roots = quadratic_roots(a, b, c)
            self.assertIs(type(roots), tuple)
            self.assertEqual(len(roots), (b * b >= 4 * a * c) + (b * b > 4 * a * c))
            for x in roots:
                self.assertIs(type(x), Surd)
                self.assertEqual((a * x + b) * x + c, 0)
            if len(roots) == 2:
                x, y = roots
                self.assertLess(x, y)
                self.assertEqual(x + y, -b / a)
                self.assertEqual(x * y, c / a)


if __name__ == "__main__":
    unittest.main()
