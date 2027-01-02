"""Geometry and exact moment checks for the affine material model."""

import unittest
from fractions import Fraction as Q
from itertools import product

from solvers.material_domain import box_cells, cube_cells, domain, skew_cells

UNIT = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))


class MaterialDomain(unittest.TestCase):
    def test_cube(self):
        region = domain(cube_cells())
        self.assertEqual(region.bound, 2)
        self.assertEqual(region.volumes, (Q(7, 2), Q(7, 2), 1))
        # Each half of the background cube gives 4/3. The solid gives
        # 1/12 and displaces 1/24 of each background second moment.
        self.assertEqual(
            region.inverse,
            tuple(Q(8, 33) if i == j else 0 for i, j in product(range(3), repeat=2)),
        )

    def test_inclined_interfaces(self):
        cells = skew_cells()
        region = domain(cells)
        self.assertEqual(region.volumes, (Q(8, 3),) * 3)
        # Integrating y,z from -1 to x in the x-dominant wedge gives
        # diag(16,12,12)/15 and xy,xz,yz=(-2,-2,4)/15. Permute for y,z.
        moment = ((84, -6, 0), (-6, 80, 6), (0, 6, 76))
        for i, j in product(range(3), repeat=2):
            self.assertEqual(
                sum(moment[i][k] * region.inverse[3 * k + j] for k in range(3)),
                15 * (i == j),
            )
        self.assertEqual(domain([(p, v[::-1]) for p, v in reversed(cells)]), region)

    def test_simplex_scaling_and_density(self):
        for s in (Q(1, 13), Q(5, 3)):
            vertices = [[x * s for x in v] for v in UNIT]
            for density, phase in enumerate(("gas", "liquid", "solid"), start=1):
                region = domain([(phase, vertices)])
                self.assertEqual(sum(region.volumes), s**3 / 6)
                self.assertEqual(region.bound, max(1, 2 * s))
                self.assertEqual(
                    region.inverse,
                    tuple(
                        (90 if i == j else -30) / (density * s**5)
                        for i, j in product(range(3), repeat=2)
                    ),
                )

    def test_touching_and_sub_float_overlap(self):
        def pair(dx):
            return [("gas", UNIT), ("solid", ((1, 1, 1), (1 + dx, 0, 0), *UNIT[2:]))]

        tiny = Q(1, 10**40)
        self.assertEqual(domain(pair(0)).volumes, (Q(1, 6), 0, Q(1, 3)))
        self.assertEqual(domain(pair(tiny)).volumes[2], (2 + tiny) / 6)
        with self.assertRaisesRegex(ValueError, "overlap"):
            domain(pair(-tiny))

    def test_edge_separation(self):
        # No face separates these two tetrahedra. The cross product of
        # two edges gives (2,3,-2), with projections <= 2 and >= 3.
        a = ((0, 0, 2), (0, 2, 2), (2, 0, 1), (1, 1, 2))
        b = ((0, 2, 0), (2, 1, 2), (2, 1, 0), (0, 1, 0))
        self.assertEqual(
            sum(domain([("gas", a), ("solid", b)]).volumes),
            sum(domain([("gas", a)]).volumes) + sum(domain([("solid", b)]).volumes),
        )

    def test_reject_overlap(self):
        small = box_cells("solid", (Q(1, 16),) * 3, (Q(1, 8),) * 3)
        for extra in ([("gas", UNIT)], [("solid", UNIT[::-1])], small):
            with self.assertRaisesRegex(ValueError, "overlap"):
                domain([("gas", UNIT), *extra])

    def test_invalid_data(self):
        for cells in (
            [],
            [("air", UNIT)],
            [("gas", UNIT[:3])],
            [("gas", (*UNIT[1:], (1, 1, -1)))],
            [("gas", (*UNIT[1:], (1, 1)))],
        ):
            with self.assertRaises(ValueError):
                domain(cells)
        for value in (False, 1.0, "1", float("nan")):
            with self.assertRaises(TypeError):
                domain([("solid", ((value, 0, 0), *UNIT[1:]))])
        with self.assertRaises(ValueError):
            box_cells("solid", (0, 0, 0), (1, 0, 1))
