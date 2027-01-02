"""Independent arithmetic, power, resolution and failure checks."""

import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import permutations, product

from flint import arb, ctx

from solvers.material_box import (
    RADIUS,
    SCALE,
    TICKS,
    cofactor,
    corner_bounds,
    decode,
    det,
    field,
    solve,
)
from solvers.material_domain import cube_cells, domain, skew_cells
from solvers.material_enclosure import certify, unresolved
from solvers.material_run import examples, parse_mesh, reference_mesh

IDENTITY = [int(i == j) for i, j in product(range(3), repeat=2)]


def permutation_det(a):
    def term(p):
        sign = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        return sign * a[p[0]] * a[3 + p[1]] * a[6 + p[2]]

    return sum(map(term, permutations(range(3))))


class MaterialCalculation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs = examples()["runs"]

    def test_exact_corners(self):
        lower = [Q(i - 3, 17) for i in range(9)]
        upper = [x + Q(1, 3 + i) for i, x in enumerate(lower)]
        pad = Q(1, 23)
        corners = product(
            *[(x - pad, y + pad) for x, y in zip(lower, upper, strict=True)]
        )
        values = list(map(permutation_det, corners))
        self.assertEqual(len(values), 512)
        self.assertEqual(corner_bounds(lower, upper, pad), (min(values), max(values)))
        self.assertEqual(corner_bounds(IDENTITY, IDENTITY), (1, 1))
        self.assertLess(corner_bounds(IDENTITY, IDENTITY, Q(1, 2))[0], 0)
        with self.assertRaises(TypeError):
            corner_bounds(IDENTITY, IDENTITY, 0.125)
        with self.assertRaises(ValueError):
            corner_bounds(upper, lower)

    def test_interior_inversion_between_identity_samples(self):
        # F00(u) = 1 - 8 u (1-u). The two sampled matrices are identical.
        y, d = solve(1, 0)[0]
        a = [y, d.copy()]
        b = [y, d.copy()]
        a[1][0], b[1][0] = -64 * SCALE, 64 * SCALE
        self.assertEqual(det(y[:9]), SCALE**3)
        with self.assertRaisesRegex(ValueError, "corner test"):
            certify([a, b], 0)

    def test_energy_differential(self):
        # Differentiate kinetic and stored energy along the computed RHS.
        for cells in (cube_cells(), skew_cells()):
            body = domain(cells)
            with ctx.workprec(144):
                r = arb(1) / 16384
                for y, _ in solve(8, Q(1, 16384), cells=cells):
                    z = decode(y)
                    f, v = z[:9], z[9:18]
                    j = det(f)
                    a = j.root(3)

                    def dot(x, y):
                        return sum(u * w for u, w in zip(x, y, strict=True))

                    I = dot(f, f)
                    di = 2 * dot(f, v)
                    dj = dot(cofactor(f), v)
                    elastic = di * (2 * I / 3 - a * a) - 2 * I * dj / (3 * a)
                    bulk = (1 - 1 / j**2) * dj
                    extra = (
                        8 * r * (4 * (j - 1) ** 3 / j**3 - 3 * (j - 1) ** 4 / j**4) * dj
                    )
                    for wind in (arb(0), arb(3) / 2):
                        rhs = field(z, wind, r, body)
                        kinetic = sum(
                            v[s + i] * rhs[9 + s + k] * m.numerator / m.denominator
                            for s in (0, 3, 6)
                            for i, k in product(range(3), repeat=2)
                            for m in (body.moment[3 * i + k],)
                        )
                        power = (
                            kinetic + bulk + elastic * 8 / 3
                            if cells == skew_cells()
                            else kinetic + bulk + elastic
                        )
                        balance = power + extra + sum(rhs[18:24]) - rhs[24]
                        self.assertTrue(balance.contains(0))
                        self.assertTrue(balance.abs_upper() < arb("1e-30"))

    def test_trial_rejection(self):
        r = Q(1, 16384)
        knots = self.runs[0]["knots"]
        bad = deepcopy(knots)
        bad[0][0][1] += 1
        with self.assertRaisesRegex(ValueError, "initial"):
            certify(bad, r)
        bad = deepcopy(knots)
        bad[22][0][18] += SCALE
        with self.assertRaisesRegex(ValueError, "Gronwall"):
            certify(bad, r)
        with self.assertRaisesRegex(ValueError, "Gronwall"):
            certify(knots, r, radius=Q(1, 10**9))
        with self.assertRaises(TypeError):
            certify(knots, 0.1)

    def test_common_and_component_bounds(self):
        base, skew, plain, trigger, detached, fast, coarse, medium = self.runs
        for run in self.runs:
            c = run["certificate"]
            self.assertLessEqual(Q(c["state_error"][-1], TICKS), RADIUS)
            self.assertGreater(min(t[0] for t in c["tube_determinants"]), 0)
            self.assertGreater(min(t[0] for t in c["curl_z"]), 0)
            for heat, common in zip(c["heat_error"], c["state_error"], strict=True):
                self.assertLessEqual(max(heat), common)
        c = base["certificate"]
        self.assertEqual(c["common_unresolved"][-1], [[2, 3]])
        self.assertEqual(c["unresolved"][-1], [])
        self.assertEqual(skew["certificate"]["unresolved"][-1], [])
        self.assertEqual(coarse["certificate"]["unresolved"][-1], [[2, 3]])
        self.assertEqual(medium["certificate"]["unresolved"][-1], [])
        self.assertEqual(trigger["certificate"]["direct_slabs"], 1)
        self.assertEqual(detached["knots"][-1][0][22], 0)
        self.assertEqual(fast["certificate"]["end"], "1/2048")
        self.assertEqual(plain["certificate"]["correction"], 0)
        self.assertGreater(c["correction"], c["epsilon"])
        self.assertLess(c["state_error"][-1], 10**6)
        self.assertLess(plain["certificate"]["state_error"][-1], 21000)
        self.assertLess(base["balances"][-1][0][1], 0)
        self.assertEqual(base["balances"][-1][2], [0, 1])
        self.assertEqual(len(unresolved([0] * 25, [0] * 5)), 10)

    def test_input_exactness(self):
        cells = skew_cells()
        self.assertEqual(parse_mesh(reference_mesh(cells)), cells)
        bad = reference_mesh(cells)
        bad[0][1][0][0] = 0.1
        with self.assertRaises(TypeError):
            parse_mesh(bad)
