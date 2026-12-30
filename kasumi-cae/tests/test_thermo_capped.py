"""Independent geometric oracles and exact mixed-threshold cases."""

import unittest
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
from unittest.mock import patch

from solvers import thermo_capped as tc
from solvers.thermo_bounds import Reading, compute_floor, validate_floor
from solvers.thermo_case import read_table
from solvers.thermo_surd import Surd

SAMPLES = Path(__file__).resolve().parents[1] / "examples"
SENSOR = read_table((SAMPLES / "thermo-sensor.csv").read_text())
LENS = read_table((SAMPLES / "thermo-lens.csv").read_text())
DOUBLE = read_table((SAMPLES / "thermo-double.csv").read_text())
POINT = Q(1), Q(0)
ZERO = Q(0), Q(0)


def minimax(centres, t):
    """Minimum of the maximum of shifted squared distances on a quadrant.

    Examine every centre, its projections onto the axes and the bisectors,
    and all intersections of two lines. No multipliers or exchange steps.
    """

    def distance(p, q, r):
        x, y, c = r
        return c + t * ((x - p) ** 2 + (y - q) ** 2) / 2

    def value(p, q):
        return max(distance(p, q, r) for r in centres)

    lines = [(Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0))]
    for a, b in combinations(centres, 2):
        x, y = t * (a[0] - b[0]), t * (a[1] - b[1])
        if x or y:
            lines.append((x, y, distance(0, 0, a) - distance(0, 0, b)))
    options = [(p, q) for p, q, _ in centres]
    for x, y, z in lines:
        for p, q, _ in centres:
            k = (z - p * x - q * y) / (x * x + y * y)
            options.append((p + k * x, q + k * y))
    for (x, y, z), (u, v, w) in combinations(lines, 2):
        det = x * v - y * u
        if det:
            options.append(((z * v - w * y) / det, (x * w - u * z) / det))
    return min((value(p, q), p, q) for p, q in options if min(p, q) >= 0)


def independent(rows, v, s, t):
    low, high = [], []
    for r in rows:
        dv, ds = r.volume - v, s - r.entropy
        low.append((r.pressure, r.temperature, r.plane(v, s)))
        high.append(
            (
                r.pressure + dv / t,
                r.temperature + ds / t,
                -r.energy
                - r.pressure * dv
                - r.temperature * ds
                - (dv**2 + ds**2) / (2 * t),
            )
        )
    a, p, q = minimax(low, t)
    b, u, w = minimax(high, t)
    return (a, p, q), (-b, u, w)


def random_table(rng):
    def coord():
        return Q(rng.randint(-59, 59), 10)

    sites = sorted({(coord(), coord()) for _ in range(rng.randint(1, 6))})
    table = tuple(
        Reading(6 + a, b, (6 - a) ** 2 / 2 + (6 + b) ** 2 / 2, 6 - a, 6 + b)
        for a, b in sites
    )
    v, s = Q(6) + coord() + Q(1, 71), coord()
    return table, v, s, Q(1, rng.randint(2, 8))


class CappedTests(unittest.TestCase):
    def test_two_endpoints_and_six_indispensable_constraints(self):
        v, s, t = Q(4), Q(0), Q(1)
        pair = tc.compute_capped(LENS, v, s, t)
        self.assertEqual((pair.lower.energy, pair.upper.energy), (500, 501))
        for end, indices in [(pair.lower, [4, 6, 8]), (pair.upper, [11, 13, 15])]:
            self.assertEqual([i for i, w in end.weights], indices)
            self.assertEqual((end.pressure, end.temperature), (20, 2))
        for i in range(2, 8):
            small = tc.compute_capped(LENS[:i] + LENS[i + 1 :], v, s, t)
            self.assertLess(small.lower.energy - small.upper.energy, -1)

    def test_geometry_oracle(self):
        for k in range(45):
            args = random_table(Random(367 + k))
            found = tc.compute_capped(*args)
            expected = independent(*args)
            for i, z in enumerate([found.lower, found.upper]):
                self.assertEqual((z.energy, z.pressure, z.temperature), expected[i])
                self.assertTrue(all(not x.b for j, x in z.weights))
            rows, v, s, t = args
            value = ((12 - v) ** 2 + (6 + s) ** 2) / 2
            self.assertLess(found.lower.energy, value)
            self.assertLess(value, found.upper.energy)
            inverse = tc.compute_capped(rows[::-1], v, s, t)
            self.assertEqual(inverse.lower.energy, found.lower.energy)
            self.assertEqual(inverse.upper.energy, found.upper.energy)

    def test_two_different_roots(self):
        result = tc.compute_capped(DOUBLE, *POINT, Q(1), floor=(Q(0), Q(3)))
        self.assertEqual(64 - result.upper.energy, Surd(Q(81, 2), -3, 2))
        self.assertEqual(64 - result.lower.energy, Surd(Q(781, 20), Q(1, 4), 185))
        self.assertRaises(ValueError, result.upper.energy.coefficients, 185)
        self.assertEqual(result.lower.temperature, 3)
        self.assertEqual(result.upper.temperature, 3)
        self.assertEqual(result.lower.pressure, Surd(Q(9, 2), Q(-1, 10), 185))

    def test_sensor_exact_curve(self):
        pair = tc.compute_capped(SENSOR, *POINT, Q(1))
        self.assertEqual(
            (64 - pair.upper.energy, 64 - pair.lower.energy), (Q(49, 2), Q(719, 16))
        )
        critical = Surd(Q(-1, 2), Q(1, 2), 57)
        low, high = critical.bracket(48)
        for T in (Q(3), Q(13, 4), Q(3274, 1000), low):
            end = tc.compute_capped(SENSOR, *POINT, Q(1), floor=(Q(0), T))
            for z, k in ((end.upper, -3), (end.lower, 3)):
                self.assertEqual(64 - z.energy, Surd(36 + 3 * T / 2, k, 14 - T - T * T))
                self.assertEqual(len(z.weights), 3)
                self.assertEqual(z.temperature, T)
                self.assertNotEqual(z.energy.b, 0)
        for T in (high, Q(4), Q(10**36)):
            floor = (Q(0), T)
            with self.assertRaises(tc.Incompatible) as cm:
                tc.compute_capped(SENSOR, *POINT, Q(1), floor=floor)
            tc.validate_obstruction(
                SENSOR, *POINT, Q(1), cm.exception.obstruction, floor=floor
            )

    def test_touch_with_one_row(self):
        data = (Reading(*map(Q, (2, 0, 0, 1, 1))),)
        eps = Q(1, 10**60)
        # Feasible prices lie strictly in (P-3/2)^2+(T-1)^2 < 1/4.
        for p in (Q(2), Q(2) + eps):
            floor = (p, Q(0))
            with self.assertRaises(tc.Incompatible) as cm:
                tc.compute_capped(data, *POINT, Q(1), floor=floor)
            tc.validate_obstruction(
                data, *POINT, Q(1), cm.exception.obstruction, floor=floor
            )
        result = tc.compute_capped(data, *POINT, Q(1), floor=(2 - eps, Q(0)))
        # The two extrema are attained in the closure at *different*
        # pressures. Width at the lower limit alone is eps - eps**2.
        self.assertEqual(result.lower.pressure, 2 - eps)
        self.assertEqual(result.upper.pressure, 2)
        self.assertEqual(result.lower.energy, 1 + (1 - eps) ** 2 / 2)
        self.assertEqual(result.upper.energy, Q(3, 2))
        self.assertEqual(result.upper.energy - result.lower.energy, eps - eps**2 / 2)

    def test_replay_independent_of_pivot(self):
        rng = Random(221321)
        count = [0, 0]
        for _ in range(150):
            args = random_table(rng)
            floor = Q(rng.randrange(26), 2), Q(rng.randrange(26), 2)
            try:
                result = tc.compute_capped(*args, floor=floor)
                with patch.object(tc, "_pivot", side_effect=AssertionError):
                    tc.validate_capped(*args, result, floor=floor)
                count[0] += 1
            except tc.Incompatible as exc:
                with patch.object(tc, "_pivot", side_effect=AssertionError):
                    tc.validate_obstruction(*args, exc.obstruction, floor=floor)
                count[1] += 1
        self.assertGreater(min(count), 20)

    def test_forged_upper_and_obstruction(self):
        args = SENSOR, *POINT, Q(1)
        floor = Q(0), Q(3)
        c = tc.compute_capped(*args, floor=floor)
        z = c.lower
        w = z.weights
        eps = Q(1, 10**60)
        bad = [
            None,
            replace(z, energy=4),
            replace(z, pressure=z.pressure + eps),
            replace(z, temperature=Surd(3 - eps)),
            replace(z, energy=z.energy + eps),
        ]
        for f in (
            (),
            list(w),
            w[::-1],
            w[:-1],
            w + w[:1],
            ((True, Surd(1)),) + w[1:],
            ((0, Q(1)),) + w[1:],
            ((0, w[0][1] + eps),) + w[1:],
            ((0, Surd(0)),) + w[1:],
            w[:-1] + ((8, Surd(1)),),
        ):
            bad.append(replace(z, weights=f))
        for zz in bad + [c.upper]:
            with self.assertRaises(ValueError):
                tc.validate_capped(*args, replace(c, lower=zz), floor=floor)
        with self.assertRaises(tc.Incompatible) as cm:
            tc.compute_capped(*args, floor=(Q(0), Q(4)))
        obstruction = cm.exception.obstruction
        for w in [
            obstruction.weights,
            (),
            ((1, Q(1)),),
            ((5, Q(1)),),
            ((6, Q(1)),),
            ((True, Q(1)),),
            ((1, True),),
            ((1, Q(0)),),
            ((1, Q(1)), (1, Q(1))),
        ]:
            with self.assertRaises(ValueError):
                tc.validate_obstruction(*args, tc.Obstruction(w), floor=floor)

    def test_preconditions(self):
        for data, v, s, t, fl in (
            (SENSOR, Q(1), Q(9), Q(1), ZERO),
            (SENSOR, *POINT, Q(0), ZERO),
            (SENSOR, *POINT, 1, ZERO),
            (SENSOR, *POINT, Q(2), ZERO),
            (SENSOR, *POINT, Q(1), (Q(0),)),
            (SENSOR, *POINT, Q(1), [Q(0), Q(0)]),
            (SENSOR, *POINT, Q(1), (Q(0), True)),
            (SENSOR, *POINT, Q(1), (Q(0), Q(-1))),
        ):
            with self.assertRaises(ValueError):
                tc.compute_capped(data, v, s, t, floor=fl)

    def test_linear_floor_and_empty_interval(self):
        for t in (Q(0), Q(2), Q(16, 3), Q(16, 3) + Q(1, 10**80)):
            q = (Q(3), t)
            b = compute_floor(SENSOR, *POINT, floor=q)
            self.assertEqual((b.lower, b.upper), (16, 64 - 9 * t))
            validate_floor(SENSOR, *POINT, b, floor=q)
            if t:
                with self.assertRaises(ValueError):
                    validate_floor(SENSOR, *POINT, b, floor=ZERO)
        for floor in (None, [Q(0), Q(0)], (False, Q(1)), (Q(-1), Q(0))):
            with self.assertRaises(ValueError):
                compute_floor(SENSOR, *POINT, floor=floor)


if __name__ == "__main__":
    unittest.main()
