"""Rational oracle and certificate regressions for the caloric envelope."""

import unittest
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from solvers.thermo_bounds import Bound, Reading, compute, validate


def reading(*fields):
    return Reading(*map(Q, fields))


TABLE = (
    reading(5, 0, 7, 4, 2),
    reading(2, 3, 43, 20, 10),
    reading(1, -1, 38, 11, 1),
    reading(3, 0, 20, 9, 2),
    reading(2, 1, 32, 15, 5),
    reading(4, 2, 16, Q(93, 10), Q(27, 10)),
)
QUERY = Q(2), Q(0)
CENTER = Q(4), Q(0)


def quadratic(a, b):
    """A strictly convex energy with positive pressure and temperature here."""
    x, y = Q(4) + a, -Q(b)
    return reading(
        x, y, (x - 20) ** 2 + (y + 20) ** 2 - 700, 2 * (20 - x), 2 * (20 + y)
    )


def solve(matrix):
    """Exact Gauss-Jordan elimination on the augmented weight system."""
    n = len(matrix)
    for j in range(n):
        pivot = next((i for i in range(j, n) if matrix[i][j]), None)
        if pivot is None:
            return None
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        row = [x / matrix[j][j] for x in matrix[j]]
        for i in range(n):
            if i != j:
                matrix[i] = [x - matrix[i][j] * y for x, y in zip(matrix[i], row)]
        matrix[j] = row
    return [r[-1] for r in matrix]


def oracle(rows, volume, entropy):
    # Enumerate vertices of the weight polytope directly. For k positive
    # coordinates, k-1 of the two physical inequalities must be tight.
    upper = None
    for k in (1, 2, 3):
        for subset in combinations(rows, k):
            v = [r.volume for r in subset]
            s = [r.entropy for r in subset]
            for tight in combinations((v + [volume], s + [entropy]), k - 1):
                w = solve([[Q(1)] * (k + 1), *tight])
                if w is None or min(w) < 0:
                    continue
                if sum(x * z for x, z in zip(w, v)) > volume:
                    continue
                if sum(x * z for x, z in zip(w, s)) < entropy:
                    continue
                value = sum(x * r.energy for x, r in zip(w, subset))
                upper = value if upper is None else min(value, upper)
    return upper


class ThermoBoundsTests(unittest.TestCase):
    def test_six_readings_and_leave_one_out(self):
        bound = compute(TABLE, *QUERY)
        third = Q(1, 3)
        self.assertEqual(
            bound,
            Bound(
                Q(146, 5),
                Q(30),
                Q(10),
                Q(2),
                5,
                ((2, third), (3, third), (4, third)),
            ),
        )
        self.assertEqual(TABLE[5].plane(*QUERY), Q(146, 5))
        self.assertIsNone(validate(TABLE, *QUERY, bound))
        pair = compute(TABLE[:2], *QUERY)
        self.assertEqual((pair.lower, pair.upper), (19, 43))
        self.assertEqual(pair.weights, ((1, Q(1)),))
        for i, width in enumerate((Q(14, 5), Q(22, 15), Q(22, 15), Q(1)), 2):
            small = TABLE[:i] + TABLE[i + 1 :]
            result = compute(small, *QUERY)
            self.assertEqual(result.upper - result.lower, width)
            self.assertGreater(width, bound.upper - bound.lower)

    def test_opposite_pair_and_clipped_line(self):
        rows = tuple(quadratic(*p) for p in ((-1, 2), (1, -2), (3, 0), (-3, 0)))
        for n in (2, 3, 4):
            b = compute(rows[:n], *CENTER)
            self.assertEqual((b.lower, b.upper), (-49, -39))
            self.assertEqual(b.weights, ((0, Q(1, 2)), (1, Q(1, 2))))
            self.assertEqual(2 * b.thermal - b.price, 48)
            if n > 2:
                self.assertGreaterEqual(b.price, Q(92, 3))
            if n == 4:
                self.assertLessEqual(b.price, Q(100, 3))
        # A second tangent and a different point on the same price line
        # are valid witnesses. The checker must not rerun the optimizer.
        alternate = replace(b, tangent=1, price=Q(32), thermal=Q(40))
        with patch("solvers.thermo_bounds._upper", side_effect=AssertionError):
            validate(rows, *CENTER, alternate)

    def test_axes_and_slack(self):
        for a, b in ((-1, 0), (0, -1), (-1, -1)):
            r = quadratic(a, b)
            single = compute((r,), *CENTER)
            self.assertEqual((single.upper, single.weights), (r.energy, ((0, Q(1)),)))
            validate((r,), *CENTER, single)
        for a, b in ((1, 0), (0, 1)):
            pair = compute((quadratic(a, b), quadratic(-a, -b)), *CENTER)
            self.assertEqual((pair.lower, pair.upper), (-45, -43))
        for points, prices in (
            (((-2, 1), (1, -2)), (0, 8)),
            (((-3, 2), (1, -1)), (Q(19, 4), 0)),
        ):
            rows = tuple(quadratic(*p) for p in points)
            result = compute(rows, *CENTER)
            self.assertEqual((result.price, result.thermal), prices)
            self.assertEqual(result.upper, oracle(rows, *CENTER))

    def test_multiple_optimal_supports(self):
        rows = tuple(quadratic(a, b) for a, b in product((-1, 1), repeat=2))
        bound = compute(rows, *CENTER)
        self.assertEqual((bound.lower, bound.upper), (-46, -42))
        for pair in ((0, 3), (1, 2)):
            weights = tuple((i, Q(1, 2)) for i in pair)
            validate(rows, *CENTER, replace(bound, weights=weights))
        # A uniform mixture is also optimal but exceeds the certificate size.
        weights = tuple((i, Q(1, 4)) for i in range(4))
        with self.assertRaises(ValueError):
            validate(rows, *CENTER, replace(bound, weights=weights))

    def test_rational_vertex_oracle(self):
        rng = Random(64321)
        sites = [p for p in product(range(-5, 6), repeat=2) if p != (0, 0)]
        for _ in range(100):
            points = rng.sample(sites, rng.randrange(1, 8))
            rows = tuple(quadratic(Q(a, 3), Q(b, 5)) for a, b in points)
            query = Q(4) + Q(rng.choice((-1, 1)), 7), Q(1, 13)
            expected = oracle(rows, *query)
            with self.subTest(points=points, query=query):
                if expected is None:
                    with self.assertRaisesRegex(ValueError, "非有界"):
                        compute(rows, *query)
                    continue
                result = compute(rows, *query)
                self.assertEqual(result.upper, expected)
                self.assertEqual(result.lower, max(r.plane(*query) for r in rows))
                validate(rows, *query, result)

    def test_unbounded_including_nearly_opposite(self):
        eps = Q(1, 10**48)
        for points in (
            ((0, 1),),
            ((1, 0),),
            ((1, 1), (-1, 2), (2, -1)),
            ((-1, 1 + eps), (1, -1)),
        ):
            rows = tuple(quadratic(*p) for p in points)
            with self.assertRaisesRegex(ValueError, "非有界"):
                compute(rows, *CENTER)
        rows = (quadratic(-1, 1 - eps), quadratic(1, -1))
        self.assertEqual(compute(rows, *CENTER).upper, oracle(rows, *CENTER))

    def test_strict_separation_in_both_directions(self):
        eps = Q(1, 10**50)
        rows = reading(1, 0, 10, 3, 1), reading(2, 0, 7 + eps, 2, 1)
        query = Q(3), Q(0)
        result = compute(rows, *query)
        self.assertEqual((result.lower, result.upper), (5 + eps, 7 + eps))
        for bad in (
            (rows[0], replace(rows[1], energy=Q(7))),
            (rows[0], replace(rows[1], energy=7 - eps)),
            (replace(rows[0], energy=9 + eps), rows[1]),
        ):
            with self.assertRaisesRegex(ValueError, "支持平面"):
                compute(bad, *query)
            with self.assertRaisesRegex(ValueError, "支持平面"):
                validate(bad, *query, result)

    def test_invalid_table_and_query(self):
        r = TABLE[1]
        result = compute((r,), *QUERY)
        bad_tables = [(), [r], (None,), (r, r)]
        for field in ("volume", "entropy", "energy", "pressure", "temperature"):
            for value in (False, 1, float("nan"), float("inf"), "1"):
                bad_tables.append((replace(r, **{field: value}),))
        for field in ("volume", "pressure", "temperature"):
            for value in (Q(0), Q(-1)):
                bad_tables.append((replace(r, **{field: value}),))
        for rows in bad_tables:
            with self.assertRaisesRegex(ValueError, "物性表"):
                compute(rows, *QUERY)
            with self.assertRaisesRegex(ValueError, "物性表"):
                validate(rows, *QUERY, result)
        result = compute(TABLE, *QUERY)
        for query in (
            (Q(5), Q(0)),
            (Q(0), Q(1)),
            (Q(-1), Q(0)),
            (True, Q(0)),
            (Q(2), False),
            (Q(2), float("nan")),
            (float("inf"), Q(0)),
        ):
            with self.assertRaisesRegex(ValueError, "評価点"):
                compute(TABLE, *query)
            with self.assertRaisesRegex(ValueError, "評価点"):
                validate(TABLE, *query, result)

    def test_reject_forged_bound(self):
        b = compute(TABLE, *QUERY)
        for field in ("lower", "upper", "price", "thermal"):
            for value in (True, 1, float("nan"), float("inf"), "1"):
                with self.assertRaises(ValueError):
                    validate(TABLE, *QUERY, replace(b, **{field: value}))
        for bad in (
            None,
            (),
            replace(b, tangent=-1),
            replace(b, tangent=6),
            replace(b, tangent=3),
            replace(b, tangent=Q(5)),
            replace(b, lower=Q(29), tangent=3),
            replace(b, lower=b.upper),
            replace(b, upper=b.upper - Q(1, 100)),
            replace(b, upper=Q(31)),
            replace(b, price=Q(-1)),
            replace(b, thermal=Q(-1)),
            replace(b, price=b.price - Q(1, 10**50)),
            replace(b, thermal=Q(3)),
        ):
            with self.assertRaises(ValueError):
                validate(TABLE, *QUERY, bad)
        first = compute(TABLE[:2], *QUERY)
        for bad in (
            replace(first, tangent=False),
            replace(first, weights=((True, Q(1)),)),
            replace(first, weights=((1, True),)),
            replace(first, weights=((1, 1),)),
            replace(first, weights=((1, Q(1, 2)), (1, Q(1, 2)))),
            replace(first, weights=((0, Q(0)), (1, Q(1)))),
        ):
            with self.assertRaises(ValueError):
                validate(TABLE[:2], *QUERY, bad)
        # With slack in both constraints, negative prices would satisfy
        # all the row inequalities if their signs were not checked.
        rows = (quadratic(-1, -1),)
        single = compute(rows, *CENTER)
        for field in ("price", "thermal"):
            with self.assertRaises(ValueError):
                validate(rows, *CENTER, replace(single, **{field: Q(-1)}))

    def test_reject_forged_weights(self):
        b = compute(TABLE, *QUERY)
        for weights in (
            None,
            (),
            list(b.weights),
            ([1, Q(1)],),
            ((1,),),
            ((1, Q(1), 2),),
            tuple(reversed(b.weights)),
            ((-1, Q(1)),),
            ((6, Q(1)),),
            ((1, float("nan")),),
            ((1, Q(-1)),),
            b.weights + ((5, Q(1)),),
            ((1, Q(1)),),  # Incorrect energy.
            ((4, Q(15, 16)),),  # Correct energy but incorrect total mass.
            ((0, Q(13, 36)), (1, Q(23, 36))),  # Excess volume.
            ((2, Q(5, 9)), (3, Q(4, 9))),  # Insufficient entropy.
        ):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                validate(TABLE, *QUERY, replace(b, weights=weights))

    def test_full_table(self):
        rows = tuple(
            quadratic(Q(i, 10), Q(j, 10))
            for i, j in product(range(-15, 16, 2), repeat=2)
        )
        result = compute(rows, *CENTER)
        self.assertEqual((result.lower, result.upper), (-44 - Q(1, 50), -44 + Q(1, 50)))
        validate(rows, *CENTER, result)
        far = tuple(quadratic(Q(i, 100), 1) for i in range(1, 257))
        with self.assertRaisesRegex(ValueError, "非有界"):
            compute(far, *CENTER)


if __name__ == "__main__":
    unittest.main()
