"""Read back the moving elastic mesh and check it against the captured rays."""

import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

from solvers import elastic_echo as echo
from solvers import elastic_vtk
from solvers import thermal_rays as rays
from solvers.impact_interval import I, precision
from tests.test_antiplane_vtk import _read


class ElasticMeshTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.n = 80
        output = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.elastic_vtk",
                "--cells",
                str(cls.n),
                "--step",
                str(cls.n),
            ],
            cwd=Path(__file__).resolve().parents[1],
        )
        cls.points, cls.cells, cls.meta, cls.ref, cls.data = _read(
            output.decode("ascii")
        )
        cls.motion = [I(0)] * 3

        def capture(step, tube, cells, nodes, k, column):
            # At the left of each layer y=1. The mirrored incoming ray
            # has index zero there. The time integral uses every slab.
            for i in range(3):
                even = rays._unpack(tube[:, 2 * i, -1])
                odd = rays._unpack(tube[:, 2 * i + 1, 0])
                cls.motion[i] += (even + odd) / cls.n
            if step == cls.n:
                cls.final, cls.column = cells, column

        cls.report = echo.solve(cls.n, capture=capture)["active"]["frames"][-1]

    def contains(self, row, name, interval):
        center = Q(row[name])
        radius = Q(row[name + "_radius"])
        self.assertLessEqual(center - radius, interval.lo, name)
        self.assertGreaterEqual(center + radius, interval.hi, name)

    def test_geometry_and_slip(self):
        self.assertEqual(len(self.cells), 3 * self.n + 1)
        self.assertEqual(len(self.points), 4 * (3 * self.n + 4))
        self.assertEqual((self.ref[0][0], self.ref[-1][0]), (-0.5, 1.5))
        xs = {p[0] for p in self.points}
        for face in ("left", "driver", "contact", "surface", "front"):
            self.assertIn(self.meta[face + "_x"], xs)
        traces = []
        for j, cell in enumerate(self.cells):
            a, b = cell[1], cell[5]
            self.assertEqual(cell[0], 8)
            self.assertEqual(cell[1:], tuple(range(a, a + 8)))
            self.assertLess(self.points[a][0], self.points[b][0])
            self.assertLess(self.ref[a][0], self.ref[b][0])
            self.assertEqual(self.points[a + 1][1] - self.points[a][1], 1.0)
            self.assertEqual(self.points[a + 2][2] - self.points[a][2], 1.0)
            for p, key in ((a, "left"), (b, "right")):
                self.assertEqual(self.data["position_" + key][j], self.points[p][0])
                self.assertEqual(self.data["shift_" + key][j], self.points[p][1])
            self.assertEqual(
                self.data["velocity"][j],
                (self.data["velocity_x"][j], self.data["velocity_y"][j], 0),
            )
            if j and a != self.cells[j - 1][5]:
                prev = self.cells[j - 1][5]
                self.assertEqual(self.ref[prev], self.ref[a])
                self.assertEqual(self.points[prev][0], self.points[a][0])
                traces.append(self.ref[a][0])
                self.assertGreater(
                    abs(self.points[prev][1] - self.points[a][1]),
                    self.data["shift_right_radius"][j - 1]
                    + self.data["shift_left_radius"][j],
                )
        self.assertEqual(traces, [0, 0.5])

    def test_active_heat_and_shock_location(self):
        for key in ("time", "thermal", "spent", "front"):
            self.contains(self.meta, key, rays._interval(self.report[key]))
        for key in ("left", "driver", "contact", "surface"):
            self.contains(self.meta, key + "_x", rays._interval(self.report[key]))
        self.assertEqual(
            set(self.report["heat"]), {"shock", "drag", "fluid", "solid", "slip"}
        )
        for key, pair in self.report["heat"].items():
            self.contains(self.meta, key, rays._interval(pair))
            self.assertGreater(self.meta[key], self.meta[key + "_radius"])
        self.assertGreater(self.meta["front"], 0.5)
        self.contains(
            self.meta, "front_x", 2 * rays._interval(self.report["front"]) - Q(1, 2)
        )
        self.assertGreater(self.meta["front_x"], self.meta["surface_x"])
        self.assertEqual(self.data["pressure"][-1], 0)
        self.assertEqual(self.data["velocity_x"][-1], 0)

    def test_midpoints_and_integrated_motion(self):
        with precision(256):
            for i in range(3):
                idx = self.data["material"].index(i + 1)
                row = {key: values[idx] for key, values in self.data.items()}
                x = Q(1 - i, 2) + Q(1, 4 * self.n)
                self.assertEqual(row["label_X"], float(x))
                physical = x + max(0, x - Q(1, 2))
                position, speed, pressure = self.column.fields(Q(1), x)
                self.contains(row, "displacement_x", position - physical)
                self.contains(row, "pressure", pressure)
                self.contains(row, "velocity_x", speed)
                even = rays._unpack(self.final[:, 2 * i, -1])
                odd = rays._unpack(self.final[:, 2 * i + 1, 0])
                self.contains(row, "velocity_y", even + odd)
                self.contains(row, "shift_left", self.motion[i])
                self.contains(row, "displacement_y", self.motion[i])
                rate = (1 + rays._interval(self.report["thermal"])) / 32
                self.contains(row, "relaxation_per_mass", 2 * rate * (odd - even) ** 2)

    def test_early_time_without_drive(self):
        run = echo.solve(40, gain="0", beta="0")["active"]
        points, cells, meta, _, values = _read(
            elastic_vtk.snapshot(40, step=4, gain="0", beta="0")
        )
        self.assertEqual(meta["time"], 0.1)
        self.assertEqual(meta["rate"], 1 / 32)
        self.assertEqual(meta["spent"], 0)
        self.assertEqual(meta["surface_x"], 0.5)
        self.assertEqual(meta["front_x"], meta["front"])
        self.assertEqual(values["material"].count(2), 41)
        self.assertTrue(any(points[c[5]][0] == meta["front_x"] for c in cells))
        for key, pair in run["frames"][4]["heat"].items():
            self.contains(meta, key, rays._interval(pair))
        self.assertLess(
            meta["thermal"] + meta["thermal_radius"], Q(run["frames"][-1]["thermal"][0])
        )

    def test_bad_inputs(self):
        for bad in (True, 0, 79, 80.0, 2050):
            with self.assertRaises(ValueError):
                elastic_vtk.snapshot(bad)
        for bad in (True, 0, -1, 81, 1.0):
            with self.assertRaises(ValueError):
                elastic_vtk.snapshot(80, step=bad)
        for key, value in (("gain", "-1/4"), ("beta", "3/2")):
            with self.assertRaises(ValueError):
                elastic_vtk.snapshot(80, **{key: value})


if __name__ == "__main__":
    unittest.main()
