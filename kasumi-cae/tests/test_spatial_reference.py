"""Independent cubature and complex-step checks of the shear weak form."""

import unittest
from fractions import Fraction
from itertools import pairwise, product
from math import factorial

import numpy as np
from flint import arb, ctx

from solvers import spatial
from solvers.material_box import SCALE, TICKS
from solvers.spatial_enclosure import certify


def material_gram(p):
    # Integrate over boxes on which the phase is constant. The integrand
    # depends on X only, so one midpoint suffices in both Y and Z.
    sides = list(pairwise((-1, -0.5, 0, 0.5, 1)))
    u, w = np.polynomial.legendre.leggauss(p + 1)
    g = np.zeros((p + 1, p + 1))
    # Accumulate reflected X boxes consecutively for odd powers.
    for (b, t), (a, c), (l, r) in product(
        sides, sides, (sides[0], sides[-1], sides[1], sides[-2])
    ):
        if max(abs(l + r), abs(b + t), abs(a + c)) < 1:
            rho = 3
        else:
            rho = 2 if t <= 0 else 1
        x = (l + r + (r - l) * (u if l >= 0 else -u)) / 2
        weight = rho * (r - l) * (t - b) * (c - a) * w / 2
        g[0, 0] += weight @ (x * x)
        v = np.vander(x, p + 1, increasing=True)[:, 1:].T
        g[1:, 1:] += (v * weight) @ v.T
    return g


def variational_force(q):
    # The quartic density has X-degree <= 4(p-1). Differentiate the
    # integrated scalar energy, without using the implementation's stress.
    p = len(q) - 1
    u, w = np.polynomial.legendre.leggauss(2 * p)
    basis = np.stack([(u / 2) ** i / factorial(i) for i in range(p)])

    def energy(y):
        j = 1 + y[0]
        invariant = j * j + 2 + (y[1:] @ basis) ** 2
        return j + 1 / j + (w / 2) @ (invariant * (invariant / 3 - j ** (2 / 3)))

    h = 1e-18
    return np.array([-energy(q + 1j * h * e).imag / h for e in np.eye(p + 1)])


def weights(p):
    return np.array([factorial(i) for i in range(p + 1)], dtype=float)


class SpatialReference(unittest.TestCase):
    def test_three_phase_mass(self):
        for p in (3, 6, 15):
            with self.subTest(p=p):
                m, _ = spatial.matrices(p)
                # Subtract the unit inertia exactly, then undo factorial
                # scaling to keep the smallest entries visible in binary64.
                material = np.array(
                    [
                        [float(arb(x - int(i == j))) for j, x in enumerate(row)]
                        for i, row in enumerate(m)
                    ]
                )
                actual = material * np.outer(weights(p), weights(p))
                np.testing.assert_allclose(
                    actual, material_gram(p), rtol=1e-13, atol=1e-15
                )

    def test_elastic_virtual_work(self):
        with ctx.workprec(160):
            for p, q0 in product((3, 9, 15), (-0.75, 0.0, 0.375)):
                with self.subTest(p=p, q0=q0):
                    q = np.array([q0, *((i % 5 - 2) / 4 for i in range(p))])
                    force = spatial.forces([arb(float(x)) for x in q])
                    actual = np.array([float(x) for x in force])
                    np.testing.assert_allclose(
                        actual, variational_force(q), rtol=2e-12, atol=1e-32
                    )

    def test_work_in_omitted_modes(self):
        # Evaluate the first eight untested balances at each slab midpoint.
        # The inlet and four loss ports have no component in these directions.
        p, n, end = 6, 8, Fraction(1, 32)
        knots = spatial.solve(p, n, 2, end)
        bound = certify(knots, p, n, 2, end)["spatial"] / TICKS
        w = weights(p + 8)
        m = (material_gram(p + 8) / np.outer(w, w))[p + 1 :, : p + 1]
        h = float(end / n)
        norms = []
        for (y, d), (z, e) in pairwise(np.array(knots) / SCALE):
            mid = (y + z) / 2 + h * (d - e) / 8
            rate = 1.5 * (z - y) / h - (d + e) / 4
            work = variational_force(np.pad(mid[: p + 1], (0, 8)))[p + 1 :]
            norms.append(np.linalg.norm(m @ rate[p + 1 : -7] - work))
        self.assertGreater(min(norms), 1e-8)
        self.assertLess(max(norms), bound)
