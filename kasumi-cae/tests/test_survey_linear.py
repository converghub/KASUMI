"""Exact primal and dual solutions checked against independent small problems."""

import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from solvers import survey_linear as lp


def value(u, x):
    return sum(a * b for a, b in zip(u, x, strict=True))


def vertices(A, b):
    """All pairwise intersections in the closed first quadrant, by Cramer's rule."""
    lines = [(*row, y) for row, y in zip(A, b, strict=True)] + [(-1, 0, 0), (0, -1, 0)]
    for (a, c, e), (d, f, h) in combinations(lines, 2):
        det = a * f - c * d
        if det:
            x, y = Q(e * f - c * h, det), Q(a * h - e * d, det)
            if all(j * x + k * y <= q for j, k, q in lines):
                yield x, y


class LinearProgram(unittest.TestCase):
    def maxima(self, A, b, objectives):
        solutions = lp.optimize(A, b, objectives)
        self.assertIsInstance(solutions, list)
        out = []
        for u, (x, v) in zip(objectives, solutions, strict=True):
            self.assertIsInstance(x, tuple)
            self.assertIsInstance(v, tuple)
            self.assertTrue(all(type(t) is Q and t >= 0 for t in x + v))
            for row, rhs in zip(A, b, strict=True):
                self.assertLessEqual(value(row, x), rhs)
            for col, c in zip(zip(*A, strict=True), u, strict=True):
                self.assertGreaterEqual(value(col, v), c)
            optimum = value(u, x)
            self.assertEqual(optimum, value(v, b))
            out.append(optimum)
        return out

    def test_enumerated_polygons(self):
        rng = Random(7181)
        objectives = list(product((-1, 0, 1), repeat=2))
        for _ in range(64):
            A = [(1, 0), (0, 1)]
            b = [4, 4]
            for _ in range(4):
                A.append(
                    tuple(Q(rng.randint(-5, 5), rng.randint(1, 5)) for _ in range(2))
                )
                b.append(rng.randint(-2, 5))
            points = list(vertices(A, b))
            if not points:
                with self.assertRaises(ValueError):
                    lp.optimize(A, b, objectives)
            else:
                expected = [max(value(u, x) for x in points) for u in objectives]
                self.assertEqual(self.maxima(A, b, objectives), expected)

    def test_scalar_boxes_and_rays(self):
        for a, c, e, f in product(range(-2, 3), repeat=4):
            A, b = [(a,), (c,)], [e, f]
            lower = max([Q(0), *(Q(v, k) for k, v in ((a, e), (c, f)) if k < 0)])
            upper = min((Q(v, k) for k, v in ((a, e), (c, f)) if k > 0), default=None)
            if (
                (a == 0 and e < 0)
                or (c == 0 and f < 0)
                or (upper is not None and lower > upper)
            ):
                with self.assertRaises(ValueError):
                    lp.optimize(A, b, [(1,)])
            elif upper is None:
                self.assertEqual(self.maxima(A, b, [(-1,), (0,)]), [-lower, 0])
                with self.assertRaises(lp.UnboundedError):
                    lp.optimize(A, b, [(-1,), (0,), (1,)])
            else:
                self.assertEqual(
                    self.maxima(A, b, [(1,), (-1,), (0,)]), [upper, -lower, 0]
                )

    def test_zero_artificial_remains_basic(self):
        # Initial lower and upper bound tie. Only negative spare pivots
        # are available to expel the basic artificial at value zero.
        A = [(-1, 0), (1, 0), (0, 1), (0, 1), (0, 0)]
        b = [-1, 1, 3, 3, 0]
        self.assertEqual(self.maxima(A, b, [(2, 1), (-2, 0), (1, -1)]), [5, -2, 1])

    def test_degenerate_pivots(self):
        # A largest-coefficient pivot rule can cycle on these data.
        A = [(1, -11, -5, 18), (1, -3, -1, 2), (1, 0, 0, 0)]
        u = (10, -57, -9, -24)
        self.assertEqual(self.maxima(A, [0, 0, 1], [u, (0, 0, 0, 0), u]), [1, 0, 1])

    def test_sixteen_extrema_from_five_measurements(self):
        # Each observed y_i = x_i + x_(i+1) is near 6, with cyclic indices.
        # Alternating sums invert this map. All box corners have x > 0.
        A, b, intervals = [], [], []
        for i in range(5):
            row = tuple(int(j in (i, (i + 1) % 5)) for j in range(5))
            lo, hi = 6 - Q(i + 1, 7), 6 + Q(i + 1, 7)
            intervals.append((lo, hi))
            A.extend((row, tuple(-z for z in row)))
            b.extend((hi, -lo))
        corners = [
            tuple(
                sum((-1) ** k * y[(i + k) % 5] for k in range(5)) / 2 for i in range(5)
            )
            for y in product(*intervals)
        ]
        self.assertTrue(all(min(x) > 0 for x in corners))
        costs = [tuple(int(i == j) for j in range(5)) for i in range(5)]
        costs.extend(((0, 0, -2, -3, 0), (0, 5, 0, 1, 0), (0, -9, 0, 0, 0)))
        objectives = [tuple(s * t for t in u) for u in costs for s in (1, -1)]
        expected = [max(value(u, x) for x in corners) for u in objectives]
        self.assertEqual(self.maxima(A, b, objectives), expected)

    def test_tiny_cost_difference_at_huge_scale(self):
        large = 10**800
        tiny = Q(1, large)
        A = [(-1, -1), (1, 1), (-1, 0)]
        b = [-large, large, tiny - large]
        u = [(1, 1 + tiny), (1 + tiny, 1), (0, 1)]
        self.assertEqual(self.maxima(A, b, u), [large + tiny**2, large + 1, tiny])

    def test_reuse_with_immutable_results(self):
        A, b = [(1, 1)], [3]
        objectives = [(k, 0) for k in range(1, 17)]
        before = deepcopy((A, b, objectives))
        with (
            patch.object(lp, "_phase_one", wraps=lp._phase_one) as initial,
            patch.object(lp, "_pivot", wraps=lp._pivot) as pivot,
        ):
            self.assertEqual(self.maxima(A, b, objectives), list(range(3, 49, 3)))
        self.assertEqual(initial.call_count, 1)
        self.assertEqual(pivot.call_count, 1)
        self.assertEqual(before, (A, b, objectives))

    def test_reject_invalid_shape_or_scalar(self):
        for args in (
            ([], [], [(1,)]),
            ([()], [0], [()]),
            ([(1,)], [], [(1,)]),
            ([(1,), (1, 1)], [0, 1], [(1,)]),
            ([(1,)], [0], []),
            ([(1,)], [0], [(1,), (1, 1)]),
        ):
            with self.assertRaises(ValueError):
                lp.optimize(*args)
        for args in (
            ([(1.0,)], [1], [(1,)]),
            ([(1,)], [0.5], [(1,)]),
            ([(1,)], [1], [(0.1,)]),
        ):
            with self.assertRaises(TypeError):
                lp.optimize(*args)

    def test_bad_certificates_do_not_escape(self):
        for point in ((Q(2),), (Q(0),)):
            # First violates feasibility. Second fails the duality test.
            with (
                patch.object(lp, "_point", return_value=point),
                self.assertRaises(ArithmeticError),
            ):
                lp.optimize([(1,)], [1], [(1,)])
        with (
            patch.object(lp, "_phase_one", return_value=(None, (Q(0),))),
            self.assertRaises(ArithmeticError),
        ):
            lp.optimize([(0,)], [-1], [(1,)])
        with (
            patch.object(lp, "_ray", return_value=(Q(0),)),
            self.assertRaises(ArithmeticError) as caught,
        ):
            lp.optimize([(0,)], [1], [(1,)])
        self.assertNotIsInstance(caught.exception, lp.UnboundedError)

    def test_zero_gap_alone_does_not_certify_optimality(self):
        # x = b = 0 forces zero gap for every putative dual price. First
        # break nonnegativity alone, then break the dual inequality alone.
        for cost, price in ((-1, -1), (1, 0)):
            with (
                patch.object(lp, "_objective", return_value=[Q(0), Q(price), Q(0)]),
                patch.object(lp, "_maximize", return_value=None),
                self.assertRaises(ArithmeticError),
            ):
                lp.optimize([(1,)], [0], [(cost,)])
