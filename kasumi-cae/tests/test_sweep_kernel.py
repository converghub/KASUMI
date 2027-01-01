"""Independent coordinate tests for the directional sweep.

Construct exact roots by prescribing midpoint speed and shock Mach number
and solving for the old velocity.  The oracle never calls the residual.
"""

import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import permutations, product
from types import SimpleNamespace

from solvers.sweep_box import ONE, Box
from solvers.sweep_kernel import (
    UNIT,
    ZERO,
    enclose,
    force,
    gradient,
    incidence,
    line,
    propose,
    receiver,
    stored,
)


def boxes(a):
    return [[Box.of(x) for x in row] for row in a]


IDENTITY = boxes(((1, 0, 0), (0, 1, 0), (0, 0, 1)))


def direct(a, k):
    """Leibniz determinant and mechanical energy in decimal arithmetic."""
    f = [[Decimal(t.numerator) / t.denominator for t in row] for row in a]
    jac = sum(
        f[0][i] * f[1][j] * f[2][l] * (j - i) * (l - i) * (l - j) / 2
        for i, j, l in permutations(range(3))
    )
    norm = sum(t * t for row in f for t in row)
    value = (jac + 1 / jac) / 2 - 1 + k * norm * (norm / 3 - jac ** (Decimal(2) / 3))
    return jac, value


class KernelTests(unittest.TestCase):
    def contains(self, box, value):
        self.assertLessEqual(Q(box.lo, ONE), value)
        self.assertLessEqual(value, Q(box.hi, ONE))

    def test_each_row_and_shape_on_all_six_orientations(self):
        a = ((1, 2, -1), (3, -4, 5), (0, 6, 2))
        for order in permutations(range(3)):
            points = [(0, 0, 0)]
            for j in order:
                points.append(tuple(x + int(i == j) for i, x in enumerate(points[-1])))
            mesh = SimpleNamespace(n=7, nodes=points, tets=[(0, 1, 2, 3)], axes=[order])
            q = [
                Box.of(Q(11 + sum(c * x for c, x in zip(row, p, strict=True)), 7))
                for p in points
                for row in a
            ]
            for identity in (False, True):
                F = gradient(mesh, 0, q, identity=identity)
                for i, j in product(range(3), repeat=2):
                    self.contains(F[i][j], a[i][j] + int(i == j and identity))
            # The shape functions must reproduce Kronecker nodal data.
            for i, [(t, g)] in enumerate(incidence(mesh)):
                self.assertEqual(t, 0)
                for j, p in enumerate(points):
                    self.assertEqual(
                        sum(x * y for x, y in zip(p, g, strict=True)),
                        7 * (int(i == j) - int(i == 0)),
                    )

    def test_tilted_volume_secant_and_work(self):
        a = [[Q(t, 9) for t in row] for row in ((10, 1, -2), (3, 8, 1), (-1, 2, 11))]
        g = (3, -1, 2)
        with localcontext() as ctx:
            ctx.prec = 90
            for k, i, x in product((0, 6), range(3), (Q(-1, 17), Q(1, 19))):
                b = [row.copy() for row in a]
                b[i] = [u + x * d for u, d in zip(a[i], g, strict=True)]
                j0, p0 = direct(a, k)
                j1, p1 = direct(b, k)
                F = boxes(a)
                e = line(F, i, g, Box.of(k))
                j, p = stored(F, Box.of(k))
                self.contains(j, j0)
                self.contains(p, p0)
                self.contains(e.J + e.D * Box.of(x), j1)
                self.contains(force(e, Box.of(x)) * Box.of(x), p1 - p0)

    def test_nonzero_stress_at_stationary_trial(self):
        f = boxes(((2, 1, 0), (0, 2, 0), (0, 0, 2)))
        e = line(f, 0, (1, 2, 0), Box.of(Q(3, 2)))
        # J=8, norm²=13 and their first variations are 4 and 8.
        self.contains(force(e, ZERO), 30 + Q(63, 32))
        rest = line(IDENTITY, 1, (3, -2, 1), Box.of(6))
        self.contains(force(rest, ZERO), 0)
        args = ([rest], 7, UNIT, ZERO, UNIT, Box.of(-5))
        self.assertEqual(propose(*args), 0)
        self.contains(enclose(*args, 0)[0], 0)

    def test_exact_roots_and_velocity_enclosure(self):
        m, area = Q(7, 3), Q(13, 5)
        patch = [
            line(IDENTITY, 0, (1, 1, -2), Box.of(6)),
            line(IDENTITY, 0, (-1, 0, 0), ZERO),
        ]
        for j, M, step in product(
            (Q(31, 32), Q(33, 32)), (Q(0), Q(9, 8), Q(25)), (1, 37)
        ):
            x = j**3 - 1
            w = step * x
            r = 2 * (M**2 - 1) / (3 * M) if M else -100
            S = 3 + 2 * x + 6 * x * x
            # Both cells start at zero shifted energy. End volumes are
            # j³ and 1−x, so no numerical cube root enters the oracle.
            work = (
                2 * S * (S - 3 * j * j) + x * x / (2 * (1 + x)) + x * x / (2 * (1 - x))
            )
            v = w + (work / x - area * M * r) / (2 * m * step)
            args = (patch, step, Box.of(m), Box.of(v), Box.of(area), Box.of(w + r))
            trial = propose(*args)
            # Strong monotonicity also bounds the absolute trial work
            # from below, even for an intentionally imprecise proposal.
            for tick in (trial, trial + ONE // 10**9):
                point = Q(tick, ONE)
                result, budget = enclose(*args, tick)
                self.contains(result, w)
                self.contains(2 * result - Box.of(v), 2 * w - v)
                if tick == trial:
                    self.assertLess(result.rad, ONE // 10**23)
                self.assertGreaterEqual(
                    Q(budget, ONE), abs(2 * m * (point - w) * point)
                )

    def test_inherited_velocity_box_and_trial_work(self):
        # Flat patch, no receiver. The exact midpoint is the old velocity.
        v = Box(-ONE, 2 * ONE)
        trial = ONE // 2
        mid, err = enclose([], 3, Box.of(2), v, ZERO, ZERO, trial)
        for u in (-1, 2):
            self.contains(mid, u)
            self.assertGreaterEqual(Q(err, ONE), abs((1 - u) ** 2 - u * u))

    def test_inlet_energy_and_disconnection(self):
        scale = Q(5, 19)
        for M, w in product((Q(5, 4), Q(51)), (Q(-7, 3), Q(1, 9))):
            r = 2 * (M * M - 1) / (3 * M)
            mach, loss, rev, supply = receiver(Box.of(w + r), Box.of(w), Box.of(scale))
            self.contains(mach, M)
            self.assertGreater(loss.lo, 0)
            self.contains(loss, scale * M * r * r * (M * M - 1) / (2 * (M * M + 2)))
            self.contains(rev, scale * M * (M * M - 1) / (M * M + 2))
            self.contains(supply - loss - rev, scale * M * r * w)
        for U in (-20, 1):
            for value in receiver(Box.of(U), UNIT, UNIT):
                self.assertEqual(value.mag, 0)

    def test_inlet_with_indeterminate_compression(self):
        # A speed box crossing zero includes both the disconnected
        # reading 0 and the compression branch with Mach above one.
        for velocity in (Box(-1, 1), Box(-ONE, ONE), Box(-ONE, 0)):
            mach, loss, rev, supply = receiver(ZERO, velocity, UNIT)
            for item in (mach, loss, rev, supply):
                self.contains(item, 0)
            self.assertGreater(mach.hi, ONE)
        self.contains(receiver(ZERO, Box(-ONE, ONE), UNIT)[0], 2)

    def test_fail_closed_at_inversion(self):
        e = line(IDENTITY, 0, (-1, 0, 0), UNIT)
        for x in (1, 2):
            with self.assertRaises(ArithmeticError):
                force(e, Box.of(x))
        # Admissible trial, but its propagated box crosses J=0.
        with self.assertRaises(ArithmeticError):
            enclose([e], 1, UNIT, Box.of(2), ZERO, ZERO, 0)
        with self.assertRaises(ArithmeticError):
            stored(boxes(((1, 0, 0), (0, 0, 1), (0, 1, 0))), UNIT)
        for step, m, A in [(0, UNIT, ZERO), (1, ZERO, UNIT), (1, UNIT, -UNIT)]:
            with self.assertRaises(ValueError):
                enclose([e], step, m, ZERO, A, ZERO, 0)
