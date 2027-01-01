"""Verify the complete moving-boundary proof graph and the material reconstruction."""
import unittest
from fractions import Fraction as Q
from hashlib import sha256

from examples import free_surface as grid
from test_general_records import GraphArticle


class FreeSurfaceRecords(GraphArticle, unittest.TestCase):
    entry = "free_result"
    reused = set()
    new_count = 229
    graph = {
        "free_body": (),
        "free_elastic": (),
        "free_tests": (),
        "free_virial": (),
        "free_pde": ('free_body', 'free_elastic', 'free_tests', 'free_virial'),
        "free_dilation": ('free_pde',),
        "free_balance": ('free_pde',),
        "free_labels": ('free_pde',),
        "free_kinetic": ('free_pde',),
        "free_rigidity": ('free_dilation', 'free_balance', 'free_labels', 'free_kinetic'),
        "free_transport": ('free_rigidity',),
        "free_profile": ('free_transport',),
        "free_flight": ('free_profile',),
        "free_launch": ('free_flight',),
        "free_sufficient": ('free_launch',),
        "free_spectrum": ('free_launch',),
        "free_bound": ('free_virial',),
        "free_transfer": ('free_launch', 'free_bound'),
        "free_map": ('free_profile',),
        "free_jac": ('free_flight', 'free_map'),
        "free_necessity": ('free_jac',),
        "free_criterion": ('free_sufficient', 'free_spectrum', 'free_transfer', 'free_necessity'),
        "free_launch_time": ('free_criterion',),
        "free_frontier": ('free_launch',),
        "free_geometry": ('free_launch_time', 'free_frontier'),
        "free_relative": ('free_profile',),
        "free_estimate": ('free_relative',),
        "free_corrected": ('free_estimate', 'free_bound', 'free_flight'),
        "free_path": ('free_profile',),
        "free_bootstrap": ('free_corrected', 'free_map', 'free_path'),
        "free_lifespan": ('free_transport',),
        "free_motion": ('free_bootstrap', 'free_jac', 'free_lifespan'),
        "free_grid": ('free_motion',),
        "free_contact": ('free_transport',),
        "free_benchmark": ('free_grid', 'free_contact'),
        "free_result": ('free_geometry', 'free_benchmark'),
    }

    def test_reconstruction(self):
        rows = list(grid.nodes())
        self.assertEqual(len(rows), 17 * 33 * 17)
        self.assertEqual({row[3] for row in rows}, {0, 1, 2})
        maximum = (Q(1, 512), Q(1, 256))
        self.assertEqual(tuple(max(row[i] for row in rows) for i in (5, 6)), maximum)
        witness = (0, Q(1, 16), 0)
        self.assertEqual([row[-2:] for row in rows if row[2] == witness], [maximum])
        self.assertEqual(grid.sample(Q(-1, 2), Q(-1, 2), Q(0))[3], 2)
        for p, u, label, _, _, dx, du in rows:
            x, y, z = label
            reference = (x + y*y if y > 0 else x, y, z)
            self.assertEqual(du, max(abs(a-b) for a, b in zip(u, reference, strict=True)))
            self.assertEqual(dx, max(abs(a-b-c/2) for a, b, c in
                                     zip(p, label, reference, strict=True)))
            self.assertEqual((dx, du), maximum if y > 0 and (16*y) % 2 else (0, 0))

    def test_vtk_receipt(self):
        expected = (self.records / "benchmark.sha256").read_text().split()[0]
        self.assertEqual(sha256(grid.vtk().encode("ascii")).hexdigest(), expected)
        with self.assertRaises(ValueError):
            grid.sample(Q(0), Q(2), Q(0))
        with self.assertRaises(ArithmeticError):
            grid.exact(Q(1, 3))


if __name__ == "__main__":
    unittest.main()
