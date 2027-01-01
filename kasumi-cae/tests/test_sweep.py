"""Integration and failure tests for the ordered thermoelastic sweep."""

import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import project
from solvers.coupled_grid import GAS, SOLID
from solvers.sweep import BASE, decimal_bound, difference, parameters, run, witness
from solvers.sweep_box import ONE, Box
from solvers.sweep_kernel import UNIT, ZERO
from solvers.sweep_mesh import build
from solvers.sweep_state import State, pair


class SweepTests(unittest.TestCase):
    def test_coupling_and_display(self):
        r, data, s = run(parameters(), steps=2, display=True)
        self.assertEqual(len(data["frames"]), 3)
        for frame, row in zip(data["frames"], r["frames"], strict=True):
            self.assertGreater(row["min_J"], 0)
            self.assertLess(row["row_upper"], ONE)
            self.assertLessEqual(row["closure"][0], 0)
            self.assertGreaterEqual(row["closure"][1], 0)
            for field, total in zip(
                frame["heat"], frame["summary"]["heat"], strict=True
            ):
                self.assertAlmostEqual(sum(field), total, delta=1e-15)
            for i, k in enumerate(data["phase"]):
                if k != GAS:
                    self.assertEqual(frame["heat"][0][i], 0)
                if k != SOLID:
                    self.assertEqual(frame["heat"][3][i], 0)
                else:
                    self.assertEqual(frame["heat"][1][i] + frame["heat"][2][i], 0)
            for name, col in (
                ("error", "max_v_radius"),
                ("defect", "trial_work_upper"),
                ("row", "row_upper"),
            ):
                self.assertGreaterEqual(Q(frame["summary"][name]), Q(row[col], ONE))
        row = r["frames"][-1]
        self.assertTrue(all(x > 0 for x, _ in row["heat"]))
        self.assertGreater(row["surface_y"], 0)
        self.assertGreater(row["max_mach"][0], ONE)
        self.assertGreater(row["gas_curl_lower"], 0)
        # Each constrained wall component stays fixed throughout both orders.
        for i in set(range(len(s.q))) - set(s.mesh.active):
            self.assertEqual((s.v[i].mag, s.q[i].mag), (0, 0))
        self.assertEqual(row["max_v_radius"], max(x.rad for x in s.v))

    def test_exact_rest_and_no_incident_heat(self):
        r, _, _ = run(parameters() | {"swirl": 0}, steps=1, speed=Q(-1))
        row = r["frames"][-1]
        self.assertEqual(row["heat"], [[0, 0]] * 5)
        for k in ["energy", "closure", "max_mach", "input"]:
            self.assertEqual(row[k], [0, 0])
        self.assertEqual(row["row_upper"], 0)

    def test_damping_and_signs(self):
        m, n, u, v, hd = map(Box.of, (3, 5, -2, 1, Q(7, 23)))
        a, b, D = pair(m, n, u, v, hd)
        dv = Q(-3) / (1 + Q(7, 23) * (Q(1, 3) + Q(1, 5)) / 2)
        for x, value in [
            (D, Q(7, 23) * dv**2),
            (m * a + n * b, -1),
            ((m * a**2 + n * b**2) / 2 + D, Q(17, 2)),
        ]:
            self.assertLessEqual(x.lo, ONE * value)
            self.assertGreaterEqual(x.hi, ONE * value)
        with self.assertRaises(ValueError):
            pair(m, n, u, v, -hd)
        p = parameters()
        mesh = build(p)
        for step, mod, gain in [(64, -1, 1), (0, 1, 1), (8, 1, -1)]:
            with self.assertRaises(ValueError):
                State(mesh, p | {"modulus": mod}, step, Q(1), Q(gain))

    def test_outward_labels_gap_and_overlap(self):
        for ticks in [0, 1, 4, 321, 98765432123456789, ONE + 1, 10**71]:
            self.assertLessEqual(Q(decimal_bound(ticks, upward=False)), Q(ticks, ONE))
            self.assertGreaterEqual(Q(decimal_bound(ticks)), Q(ticks, ONE))
        a = [Box(-1, 4), Box(-11, -7)]
        b = [Box(1, 2), Box(-5, 1)]
        self.assertEqual(witness(range(2), a, b)["gap"], 2)
        self.assertEqual(witness([0], a, b)["gap"], 0)
        self.assertIsNone(witness([], a, b))
        self.assertEqual(difference(a, b), [2, 12])
        self.assertEqual(difference([UNIT], [ZERO]), [ONE, ONE])

    def test_exact_decimal_parameter(self):
        with tempfile.TemporaryDirectory() as root:
            case = Path(root) / "case.json"
            case.write_text(
                BASE.read_text().replace(
                    '"modulus": 6,', '"modulus": 6.0000000000000001,'
                )
            )
            self.assertEqual(Q(parameters(Path(root))["modulus"]), 6 + Q(1, 10**16))

    def test_cad_identity(self):
        with tempfile.TemporaryDirectory() as root:
            folder = Path(root) / "case"
            p = json.loads(BASE.read_text())["parameters"]
            p.update(shape="solid", size=0.60, cx=1.0, cy=0.5, grid=6)
            obj = BASE.parents[1] / "bevel.obj"
            project.create(folder, "coupled", p, "bevel", ".obj", obj.read_bytes())
            params = parameters(folder)
            mesh = build(params)
            self.assertIn(SOLID, mesh.phase)
            (folder / "model.obj").write_bytes(obj.read_bytes() + b"\n")
            with self.assertRaises(ValueError):
                parameters(folder)
            with self.assertRaisesRegex(ValueError, "changed"):
                run(params, steps=1)
