"""Thermal contact geometry, motion and error fields read from the VTK file."""

import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

from solvers import thermal_piston, thermal_rays, thermal_vtk
from tests.test_antiplane_vtk import _read


class ThermalMeshTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        text = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_vtk",
                "--cells",
                "400",
            ],
            cwd=Path(__file__).resolve().parents[1],
        ).decode("ascii")
        cls.p, cls.cells, cls.meta, cls.labels, cls.values = _read(text)
        cls.report = thermal_rays.solve(400)

    def test_geometry(self):
        self.assertEqual((len(self.p), len(self.cells)), (4820, 1202))
        self.assertEqual(self.meta["time"], 1 / 16)
        self.assertEqual(min(x for x, _, _ in self.labels), -2.5)
        self.assertEqual(max(x for x, _, _ in self.labels), 1)
        xs = {row[0] for row in self.p}
        for key in ("water_shock_x", "solid_front_x", "slip_x", "surface_x"):
            self.assertIn(self.meta[key], xs)
        for i, cell in enumerate(self.cells):
            self.assertEqual(cell[0], 8)
            self.assertEqual(len(set(cell[1:])), 8)
            a, b = cell[1], cell[5]
            self.assertLess(self.p[a][0], self.p[b][0])
            self.assertAlmostEqual(
                self.p[b][0] - self.p[a][0],
                self.values["stretch"][i] * (self.labels[b][0] - self.labels[a][0]),
                14,
            )
            for point, side in ((a, "left"), (b, "right")):
                self.assertEqual(self.p[point][1], self.values["shift_" + side][i])
                self.assertGreaterEqual(self.values["shift_" + side + "_radius"][i], 0)
            self.assertEqual(
                self.values["velocity"][i][1], self.values["velocity_y"][i]
            )
            self.assertGreater(self.values["velocity_y_radius"][i], 0)
            self.assertGreaterEqual(self.values["relaxation_density"][i], 0)
        self.assertGreater(max(row[1] for row in self.p), 1.03)

    def test_two_distinct_slips(self):
        transitions = []
        for i in range(1, len(self.cells)):
            a, b = self.cells[i - 1][5], self.cells[i][1]
            if a == b:
                continue
            self.assertEqual(self.labels[a], self.labels[b])
            self.assertEqual(self.p[a][0], self.p[b][0])
            transitions.append(self.labels[a][0])
            separation = abs(self.p[a][1] - self.p[b][1])
            margin = (
                self.values["shift_right_radius"][i - 1]
                + self.values["shift_left_radius"][i]
            )
            self.assertGreater(separation, margin)
        self.assertEqual(transitions, [-0.5, 0])
        for k in (
            "gas_water_power",
            "water_solid_power",
            "water_shock_power",
            "solid_front_power",
        ):
            self.assertGreater(self.meta[k], self.meta[k + "_radius"])

    def test_enclosures_survive_export(self):
        def contains(name, pair):
            center = Q(self.meta[name])
            radius = Q(self.meta[name + "_radius"])
            self.assertLessEqual(center - radius, Q(pair[0]))
            self.assertGreaterEqual(center + radius, Q(pair[1]))

        for side in ("upstream", "downstream"):
            contains("omega_" + side, self.report["curl"]["hot"][side])
            contains(
                "omega_change_" + side, self.report["curl"]["hot_minus_frozen"][side]
            )
        for key, box in self.report["hot"]["heat"].items():
            contains("t1_" + key, box)
            contains("t1_change_" + key, self.report["heat_change"][key])
        contains("t1_residual", self.report["hot"]["balance"])
        for bad in (0, 33, 2064, 400.0, True):
            with self.assertRaises(ValueError):
                thermal_vtk.snapshot(bad)

    def test_piston_snapshot(self):
        text = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_vtk",
                "--piston",
                "--cells",
                "400",
            ],
            cwd=Path(__file__).resolve().parents[1],
        ).decode("ascii")
        p, cells, meta, labels, values = _read(text)
        result = thermal_piston.solve(400)
        sample = result["history"][25]
        self.assertEqual(Q(meta["time"]), Q(sample["time"]))
        self.assertEqual(cells, self.cells)
        self.assertEqual(labels, self.labels)
        self.assertNotIn("pressure", values)
        self.assertEqual(values["base_pressure"], self.values["pressure"])
        self.assertFalse(any("change_" in name for name in meta))

        def contains(name, pair):
            center, radius = Q(meta[name]), Q(meta[name + "_radius"])
            self.assertLessEqual(center - radius, Q(pair[0]))
            self.assertGreaterEqual(center + radius, Q(pair[1]))

        for field, key in (
            ("surface_x", "surface"),
            ("slip_x", "contact"),
            ("normal_shift", "shift"),
            ("normal_speed", "speed"),
        ):
            contains(field, sample[key])
        for field, key in (
            ("water_shock_x", "position"),
            ("omega_upstream", "left"),
            ("omega_downstream", "right"),
        ):
            contains(field, result["curl"][key])
        for prefix, reading in (("", sample), ("t1_", result["history"][-1])):
            for key in ("gross", "theta", "kinetic", "pressure_increment", "rate"):
                contains(prefix + key, reading[key])
            for key, box in reading["heat"].items():
                contains(prefix + key, box)
        for key in ("work", "work_balance", "rate_drop"):
            contains("t1_" + key, result[key])
        contains("t1_residual", result["balance"])
        contains("base_contact_pressure", result["pressure"])
        self.assertGreater(meta["pressure_increment"], 0)
        self.assertLess(meta["pressure_increment"], meta["t1_pressure_increment"])
        self.assertLess(meta["omega_downstream"], meta["omega_upstream"])
        self.assertLess(meta["omega_upstream"], 0)
        xs = {row[0] for row in p}
        for key in ("water_shock_x", "solid_front_x", "slip_x", "surface_x"):
            self.assertIn(meta[key], xs)
            self.assertGreater(meta[key + "_radius"], 0)

        def shape(x):
            return -1 if x <= -0.5 else 1 if x >= 0 else 4 * x + 1

        for (x, _, _), (x0, _, _), (label, _, _) in zip(p, self.p, labels, strict=True):
            self.assertAlmostEqual(x - x0, shape(label) * meta["normal_shift"], 14)
        for i, cell in enumerate(cells):
            a, b = cell[1], cell[5]
            self.assertLess(p[a][0], p[b][0])
            dx = labels[b][0] - labels[a][0]
            self.assertAlmostEqual(p[b][0] - p[a][0], values["stretch"][i] * dx, 14)
            material = values["material"][i]
            correction = 4 * meta["normal_shift"] if material == 2 else 0
            self.assertAlmostEqual(
                values["stretch"][i], self.values["stretch"][i] + correction, 14
            )
            vx = values["velocity_x"][i]
            expected = (
                self.values["velocity"][i][0]
                + shape(values["label_X"][i]) * meta["normal_speed"]
            )
            self.assertAlmostEqual(vx, expected, 14)
            self.assertEqual(values["velocity"][i], (vx, values["velocity_y"][i], 0))
            self.assertGreaterEqual(values["velocity_x_radius"][i], 0)
            self.assertEqual(p[a][1], values["shift_left"][i])
            self.assertEqual(p[b][1], values["shift_right"][i])
        for bad in (0, 33, 2064, 400.0, True):
            with self.assertRaises(ValueError):
                thermal_vtk.snapshot(bad, piston=True)
