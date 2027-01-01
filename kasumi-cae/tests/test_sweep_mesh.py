"""Topology and rational measures for the directional tetrahedral sweep."""

import json
import unittest
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, pairwise
from pathlib import Path

from solvers.coupled_grid import GAS, SOLID, WATER, geometry
from solvers.sweep_mesh import build, seed


def case(**overrides):
    path = Path(__file__).resolve().parents[1] / "examples" / "receiver" / "case.json"
    data = json.loads(path.read_text())["parameters"]
    data.update(grid=4, size=0.60, cx=1, cy=0.5)
    return data | overrides


class SweepMeshTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mesh = build(case())

    def test_phase_mass_and_volume(self):
        m = self.mesh
        self.assertEqual(len(m.nodes), 225)
        self.assertEqual(len(set(m.nodes)), len(m.nodes))
        self.assertEqual(len(set(m.tets)), 6 * 2 * m.n**3)
        self.assertEqual(Counter(m.phase), {GAS: 360, WATER: 360, SOLID: 48})
        self.assertEqual(sum(m.mass), 1176)
        self.assertTrue(all(isinstance(x, Q) and x > 0 for x in m.mass))
        self.assertTrue(all(isinstance(x, Q) and x >= 0 for x in m.port))
        self.assertEqual(sum(m.port) / (6 * m.n**3), Q(1, 2))
        self.assertEqual(len(m.surface), 44)
        self.assertEqual(len(m.active), 460)
        self.assertEqual(m, build(case()))

    def test_conforming_faces(self):
        m = self.mesh
        faces = defaultdict(list)
        for tet, phase in zip(m.tets, m.phase, strict=True):
            for face in combinations(tet, 3):
                faces[tuple(sorted(face))].append(phase)
        area = [0] * len(m.nodes)
        free_surface = set()
        count = 0
        for face, phases in faces.items():
            self.assertIn(len(phases), (1, 2))
            if len(phases) == 1:
                count += 1
                self.assertTrue(
                    any(
                        all(m.nodes[i][axis] == side for i in face)
                        for axis, length in enumerate((2 * m.n, m.n, m.n))
                        for side in (0, length)
                    )
                )
                if phases[0] == GAS and all(m.nodes[i][0] == 0 for i in face):
                    for i in face:
                        area[i] += m.n
            elif set(phases) == {GAS, WATER}:
                free_surface.update(face)
        self.assertEqual(count, 20 * m.n**2)
        self.assertEqual(tuple(area), m.port)
        self.assertEqual(tuple(sorted(free_surface)), m.surface)

    def test_affine_gradient_all_permutations(self):
        m = self.mesh
        linear = ((1, 2, 3), (-5, 7, 4), (3, -9, 8))
        shifts = [
            tuple(
                13 + sum(c * x for c, x in zip(row, p, strict=True)) for row in linear
            )
            for p in m.nodes
        ]
        for tet, order in zip(m.tets, m.axes, strict=True):
            self.assertEqual(sorted(order), [0, 1, 2])
            for axis, (u, v) in zip(order, pairwise(tet), strict=True):
                for k in range(3):
                    self.assertEqual(m.nodes[v][k] - m.nodes[u][k], int(axis == k))
                    self.assertEqual(shifts[v][k] - shifts[u][k], linear[k][axis])

    def test_channels_use_free_tangents(self):
        m = self.mesh
        free = set(m.active)
        self.assertEqual(tuple(sorted(set(m.edges))), m.edges)
        self.assertEqual(
            Counter(c for c, _, _ in m.edges), {1: 60, 2: 1085, 3: 162, 4: 108}
        )
        for idx, pt in enumerate(m.nodes):
            for j, bound in enumerate((2 * m.n, m.n, m.n)):
                movable = 0 < pt[j] < bound or (
                    j == 0 and pt[0] == 0 and m.port[idx] > 0
                )
                self.assertEqual(3 * idx + j in free, movable)
        for kind, i, j in m.edges:
            self.assertTrue(i < j and i in free and j in free and i % 3 == j % 3)
            diff = [
                b - a for a, b in zip(m.nodes[i // 3], m.nodes[j // 3], strict=True)
            ]
            if kind in (1, 4):
                self.assertEqual(sorted(diff), [0, 0, 2])
                self.assertEqual(diff[i % 3], 0)
            else:
                self.assertEqual(sorted(diff), [0, 0, 1])

    def test_exact_gas_rotation_at_inlet(self):
        m = self.mesh
        strength = Q(2, 25)
        w = seed(m, strength)
        self.assertTrue(all(isinstance(x, Q) for x in w))
        self.assertEqual(len(w), 3 * len(m.nodes))
        self.assertEqual(seed(m, -strength), tuple(-x for x in w))
        self.assertFalse(any(seed(m, Q(0))))
        self.assertLess(max(map(abs, w)), strength)
        self.assertLessEqual({j for j, x in enumerate(w) if x}, set(m.active))
        for t, k in zip(m.tets, m.phase, strict=True):
            if k != GAS:
                self.assertFalse(any(w[3 * i + j] for i in t for j in range(3)))
        self.assertGreater(len({w[3 * i] for i, r in enumerate(m.port) if r}), 2)

        # Centered circulation around the spin centre is nonzero.
        def u(x, y, j):
            return w[3 * m.nodes.index((x, y, 2)) + j]

        curl = u(2, 3, 1) - u(0, 3, 1) - u(1, 4, 0) + u(1, 2, 0)
        self.assertGreater(curl, 0)

    def test_inherits_rotated_body(self):
        p = case(shape="cuboid", grid=6, angle=20, pitch=7, density=Q(7, 3))
        m = build(p)
        raw = geometry(p)
        density = {GAS: 1, WATER: 2, SOLID: Q(7, 3)}
        self.assertEqual(sum(m.mass), 6 * sum(density[c] for c in raw.flat))
        for tet, kind in zip(m.tets, m.phase, strict=True):
            x, y, z = m.nodes[tet[0]]
            self.assertEqual(kind, raw[z, y, x])

    def test_invalid_parameters(self):
        for change in [
            {"grid": True},
            {"grid": 3},
            {"density": 0},
            {"density": -1},
            {"fill": 0},
            {"fill": 1},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                build(case(**change))
