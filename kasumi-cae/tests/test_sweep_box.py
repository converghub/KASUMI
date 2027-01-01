"""Check outward rounding against exact endpoint arithmetic and powers."""

import operator
import unittest
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import ceil, floor

from solvers.sweep_box import BITS, ONE, Box, icbrt


def endpoints(box):
    if type(box) is int:
        return (Q(box),)
    return (Q(box.lo, ONE), Q(box.hi, ONE))


class SweepBoxTests(unittest.TestCase):
    def check_hull(self, interval, values):
        self.assertEqual(
            (interval.lo, interval.hi),
            (floor(min(values) * ONE), ceil(max(values) * ONE)),
        )

    def test_units_and_radius(self):
        self.assertEqual(BITS, 112)
        self.assertEqual(ONE, 2**112)
        self.assertEqual(Box.point(1).float(), 2**-112)
        self.assertEqual(Box.of(1).mid, ONE)
        for value in (Q(-1, 3), Q(2, 21), Q(7, 8), Q(2**180, 7), Q(-1, 2**260)):
            self.check_hull(Box.of(value), [value])
        for a, b in ((-5, -2), (-1, 0), (-3, 3), (0, 0), (77, 91)):
            x = Box(a, b)
            self.assertEqual(x.mid, floor(Q(a + b, 2)))
            self.assertEqual(x.rad, ceil(Q(b - a, 2)))
            self.assertEqual(x.rad, max(x.mid - a, b - x.mid))
            self.assertEqual(x.mag, max(abs(a), abs(b)))
            self.assertEqual(x.float(), x.mid / ONE)

    def test_closed_binary_hulls(self):
        ticks = [-3 * ONE - 5, -ONE // 3, -3, 0, 1, ONE // 7, 4 * ONE, 9 * ONE + 1]
        boxes = [Box(a, b) for a, b in combinations_with_replacement(ticks, 2)]
        values = boxes + [-3, 0, 7]
        for a, b in product(values, repeat=2):
            if type(a) is int and type(b) is int:
                continue
            corners = list(product(endpoints(a), endpoints(b)))
            for op in (operator.add, operator.sub, operator.mul, operator.truediv):
                if op is operator.truediv and min(endpoints(b)) <= 0 <= max(
                    endpoints(b)
                ):
                    with self.assertRaises(ZeroDivisionError):
                        op(a, b)
                else:
                    self.check_hull(op(a, b), [op(x, y) for x, y in corners])

    def test_square_retains_dependency(self):
        for a, b in combinations_with_replacement(
            [-4 * ONE + 3, -1, 0, 3, ONE // 5, 2 * ONE], 2
        ):
            x = Box(a, b)
            lo, hi = endpoints(x)
            squares = [lo**2, hi**2]
            if lo <= 0 <= hi:
                squares.append(Q(0))
            self.check_hull(x**2, squares)
            self.check_hull(x.square(), squares)
            self.check_hull(-x, [-lo, -hi])
            self.check_hull(x.positive_part(), [max(0, lo), max(0, hi)])
        x = Box(-ONE, ONE)
        self.assertEqual((x * x).lo, -ONE)
        self.assertEqual(x.square().lo, 0)

    def test_integer_cube_floor(self):
        for x in [*range(4096), 2**7168 + 1, 10**2200 - 1]:
            y = icbrt(x)
            self.assertLessEqual(y**3, x)
            self.assertGreater((y + 1) ** 3, x)
        a = 2**730 + 773
        for delta in (-1, 0, 1):
            self.assertEqual(icbrt(a**3 + delta), a - (delta < 0))

    def test_root_bounds_by_adjacent_ticks(self):
        values = (
            0,
            1,
            2,
            ONE // 16,
            ONE - 1,
            ONE,
            ONE + 1,
            8 * ONE,
            27 * ONE,
            2**800 + 1,
        )
        for a, b in combinations_with_replacement(values, 2):
            x = Box(a, b)
            lo, hi = endpoints(x)
            for k, y in ((2, x.sqrt()), (3, x.cbrt())):
                u, v = endpoints(y)
                self.assertLessEqual(u**k, lo)
                self.assertGreater(Q(y.lo + 1, ONE) ** k, lo)
                self.assertGreaterEqual(v**k, hi)
                if y.hi > 0:
                    self.assertLess(Q(y.hi - 1, ONE) ** k, hi)

    def test_invalid_construction_and_arithmetic(self):
        x = Box(-3, 1)
        with self.assertRaises(ValueError):
            Box(0, -1)
        for op in (x.sqrt, x.cbrt, lambda: icbrt(-1)):
            with self.assertRaises(ValueError):
                op()
        for wrong in (True, 0.0, "0", None):
            for op in (Box.point, Box.of, icbrt):
                with self.assertRaises(TypeError):
                    op(wrong)
            with self.assertRaises(TypeError):
                Box(0, wrong)
            for op in (operator.add, operator.sub, operator.mul, operator.truediv):
                with self.assertRaises(TypeError):
                    op(x, wrong)
                with self.assertRaises(TypeError):
                    op(wrong, x)
        for exponent in (2.0, 3, -1, True):
            with self.assertRaises(TypeError):
                x**exponent
        for name in ("lo", "hi"):
            with self.assertRaises(AttributeError):
                setattr(x, name, 42)
            with self.assertRaises(AttributeError):
                delattr(x, name)
