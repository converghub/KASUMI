"""Read the emitted legacy file without adding a VTK runtime dependency."""

import itertools
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

from solvers import antiplane
from solvers import antiplane_vtk as vtk

ROOT = Path(__file__).resolve().parents[1]


def _read(data):
    lines = iter(data.splitlines())

    def require(line):
        actual = next(lines)
        if actual != line:
            raise AssertionError((line, actual))

    def rows(n):
        return [tuple(map(float, next(lines).split())) for _ in range(n)]

    require("# vtk DataFile Version 3.0")
    next(lines)
    require("ASCII")
    require("DATASET UNSTRUCTURED_GRID")
    _, count, _ = next(lines).split()
    points = rows(int(count))
    _, count, _ = next(lines).split()
    n = int(count)
    cells = [tuple(map(int, next(lines).split())) for _ in range(n)]
    require(f"CELL_TYPES {n}")
    for _ in cells:
        require("12")
    _, _, count = next(lines).split()
    fields = {}
    for _ in range(int(count)):
        key, spec = next(lines).split(" ", 1)
        if spec != "1 1 double":
            raise AssertionError(spec)
        fields[key] = float(next(lines))
    require(f"POINT_DATA {len(points)}")
    require("VECTORS reference_xyz double")
    reference = rows(len(points))
    require(f"CELL_DATA {n}")
    require("VECTORS velocity double")
    samples = {"velocity": rows(n)}
    for line in lines:
        _, name, _, _ = line.split()
        require("LOOKUP_TABLE default")
        samples[name] = [float(next(lines)) for _ in range(n)]
    return points, cells, fields, reference, samples


class AntiplaneVTK(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.antiplane_vtk",
                "--cells",
                "128",
                "--time",
                "1/16",
            ],
            cwd=ROOT,
        ).decode("ascii")
        cls.points, cls.cells, cls.fields, cls.ref, cls.samples = _read(cls.record)

    def test_mesh_metric_and_interfaces(self):
        self.assertEqual(self.record, vtk.snapshot())
        self.assertEqual((len(self.points), len(self.cells)), (656, 162))
        s = self.samples
        self.assertEqual(set(s["material"]), {1, 2, 3})
        end = -0.75
        for i, cell in enumerate(self.cells):
            self.assertEqual(cell[0], 8)
            self.assertEqual(len(set(cell[1:])), 8)
            a, b = cell[1], cell[5]
            x0, x1 = self.ref[a][0], self.ref[b][0]
            self.assertEqual(end, x0)
            self.assertAlmostEqual(s["label_X"][i], (x0 + x1) / 2)
            end = x1
            # The cross section is a positively oriented unit square.
            for k in (a, b):
                self.assertEqual(
                    [p[1:] for p in self.ref[k : k + 4]], list(vtk.CORNERS)
                )
                for j, (y, z) in enumerate(vtk.CORNERS):
                    self.assertEqual(self.points[k + j][0], self.points[k][0])
                    self.assertAlmostEqual(self.points[k + j][1], self.points[k][1] + y)
                    self.assertEqual(self.points[k + j][2], z)
            width = self.points[b][0] - self.points[a][0]
            self.assertGreater(width, 0)
            self.assertAlmostEqual(width, (x1 - x0) * s["stretch"][i])
        self.assertEqual(end, 0.5)
        for name in ("surface_x", "water_shock_x", "solid_front_x", "slip_x"):
            self.assertIn(self.fields[name], {p[0] for p in self.points})
        joints = [
            (a[5], b[1]) for a, b in itertools.pairwise(self.cells) if a[5] != b[1]
        ]
        self.assertEqual(len(joints), 1)
        a, b = joints[0]
        self.assertEqual(self.ref[a], self.ref[b])
        self.assertEqual(self.points[a][0], self.points[b][0])
        self.assertGreater(self.points[a][1], self.points[b][1])

    def test_vortex_and_heat_support(self):
        f, s = self.fields, self.samples
        j = next(i for i, x in enumerate(s["label_X"]) if x > f["water_shock_x"])
        self.assertEqual(s["stretch"][j - 1], 1)
        self.assertLess(s["stretch"][j], 1)
        self.assertLess(s["vorticity_z"][j], s["vorticity_z"][j - 1])
        self.assertLess(s["vorticity_z"][j - 1], 0)
        for key in ("water_shock_rate", "solid_front_rate", "slip_rate"):
            self.assertGreater(f[key], 0)
            self.assertNotIn(key, s)
        for i, m in enumerate(s["material"]):
            self.assertEqual(s["velocity"][i][2], 0)
            if m != vtk.WATER:
                self.assertEqual(s["fluid_relax_rate"][i], 0)
            if m != vtk.SOLID:
                self.assertEqual(s["solid_relax_rate"][i], 0)
            if m == vtk.GAS:
                self.assertEqual(s["drag_rate"][i], 0)
        for key in ("drag_rate", "fluid_relax_rate", "solid_relax_rate"):
            self.assertGreater(max(s[key]), 0)
            self.assertGreaterEqual(min(s[key]), 0)

    def test_primitive_against_independent_quadrature(self):
        # Integrate over the exact knot preimages of all characteristics.
        n, t, T = 7, Q(3, 7), Q(3, 7)
        shift = vtk._shifts(n, t, T)
        for x, m in (
            (Q(-1, 15), vtk.WATER),
            (Q(-1, 4), vtk.WATER),
            (Q(0), vtk.WATER),
            (Q(0), vtk.SOLID),
            (Q(1, 11), vtk.SOLID),
        ):
            knots = {Q(0), t}
            args = (
                ((-4 * x, 1), (-4 * x, -1), (4 * x, 1))
                if m == vtk.WATER
                else ((-x, 1),)
            )
            for a, sign in args:
                for j in range(n + 1):
                    u = (Q(j, n) - a) * sign
                    if 0 < u < t:
                        knots.add(u)

            def value(s, args=args, m=m):
                terms = [antiplane._jet(a + sign * s, n)[0] for a, sign in args]
                v = (
                    terms[0] * T
                    if m == vtk.SOLID
                    else terms[0] + terms[1] + (1 - 2 * T) * terms[2]
                )
                return (1 - s / 2) * v

            total = Q(0)
            for l, r in itertools.pairwise(sorted(knots)):
                total += (
                    (r - l)
                    / 90
                    * sum(
                        w * value(l + i * (r - l) / 4)
                        for i, w in enumerate((7, 32, 12, 32, 7))
                    )
                )
            self.assertEqual(shift(x, m), total)

    def test_interpolation_radii(self):
        # A non-dyadic pulse grid tests outward conversion to binary64.
        _, _, f, _, s = _read(vtk.snapshot(7, "1/2"))
        run = antiplane.solve(7)
        grid = run["direct"]["grid"]["heat"]
        for k in antiplane.CHANNELS:
            self.assertEqual(f["t1_" + k], float(vtk._mid(grid[k])))
            self.assertGreaterEqual(
                Q(f["t1_" + k + "_interp_upper"]), Q(run["error_bounds"]["7"][k])
            )
        self.assertEqual(f["t1_shock_interp_upper"], 0)
        self.assertEqual(f["slip_rate_interp_upper"], f["t1_slip_interp_upper"])
        T = antiplane._box(run["direct"]["T"])
        for i, m in enumerate(s["material"]):
            if m == vtk.GAS:
                continue
            x = Q(s["label_X"][i])
            exact = antiplane._field(Q(1, 2), x, T, None)[0]
            v, stress, grad = (
                float(vtk._mid(exact[k])) for k in ("velocity", "stress", "velocity_X")
            )
            self.assertLessEqual(
                abs(s["velocity"][i][1] - v), s["velocity_y_interp_upper"][i]
            )
            self.assertLessEqual(
                abs(s["shear_stress"][i] - stress), s["stress_interp_upper"][i]
            )
            self.assertLessEqual(
                abs(s["vorticity_z"][i] - grad / s["stretch"][i]),
                s["vorticity_interp_upper"][i],
            )
            bound = s["each_volume_rate_interp_upper"][i]
            self.assertLessEqual(
                abs(s["drag_rate"][i] - (4 if m == vtk.WATER else 2) * v**2 / 1.5),
                bound,
            )
            expected = stress**2 / ((0.25 if m == vtk.WATER else 2) * 1.5)
            self.assertLessEqual(
                abs(s["fluid_relax_rate"][i] + s["solid_relax_rate"][i] - expected),
                bound,
            )

    def test_invalid_input(self):
        for t in ("-1/4", "0", "0.5001", "inf", "bad", 0.1):
            with self.assertRaises(ValueError):
                vtk.snapshot(128, t)
        for cells in (1, 4097, False, 8.5):
            with self.assertRaises(ValueError):
                vtk.snapshot(cells)
