"""Closed-interval contact and the exported Lagrangian hexahedra."""

import json
import subprocess
import sys
import unittest
from collections import Counter
from fractions import Fraction as Q
from itertools import batched
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET

from solvers.horizon import analyze

ROOT = Path(__file__).resolve().parents[1]


class HorizonTests(unittest.TestCase):
    def run_cli(self, time, *args):
        return subprocess.run(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.horizon",
                "--mach",
                "1.5",
                "--sound",
                "2",
                "--time",
                time,
                *args,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_closed_interval(self):
        for time, status, gap in (
            ("0", "separated", "2"),
            ("1/4", "separated", "1/2"),
            ("1/3", "contact", "0"),
            # Even if the two extrapolated cubes have passed through
            # each other, the requested interval still contains contact.
            ("10", "past_contact", None),
        ):
            with self.subTest(time=time):
                r = analyze("1.5", "2", time)
                self.assertEqual(r["input"]["mach"], "3/2")
                self.assertEqual(r["speed"], "3")
                self.assertEqual(r["contact_time"], "1/3")
                self.assertEqual(r["status"], status)
                self.assertEqual(r["face_gap"], gap)
                self.assertIs(r["injective_on_interval"], Q(time) < Q(1, 3))
                self.assertIs(r["nonpenetrating_on_interval"], Q(time) <= Q(1, 3))
                self.assertEqual(
                    r["initial_mach"], {"gas_squared": "9/2", "liquid": "3"}
                )

    def test_mach_reference_and_fluid_thresholds(self):
        for speed, gas, liquid in (
            ("0", "0", "0"),
            ("1", "1/2", "1"),
            ("6/5", "18/25", "6/5"),
            ("2", "2", "2"),
        ):
            with self.subTest(speed=speed):
                r = analyze(speed, "1", "0")
                self.assertEqual(
                    r["initial_mach"], {"gas_squared": gas, "liquid": liquid}
                )
                self.assertEqual(
                    analyze(str(Q(speed) / 2), "2", "0")["initial_mach"],
                    r["initial_mach"],
                )

    def test_stationary_and_speed_range(self):
        still = analyze("0", "1/2", "1e60")
        self.assertIsNone(still["contact_time"])
        self.assertIs(still["injective_on_interval"], True)
        self.assertEqual(still["face_gap"], "2")
        for mach in ("1e-60", "1", "1e60"):
            time = 1 / (Q(mach) * Q(7, 3))
            r = analyze(mach, "7/3", str(time))
            self.assertEqual(r["contact_time"], str(time))
            self.assertEqual(r["status"], "contact")

    def test_exact_threshold_and_vtk_rounding(self):
        epsilon = Q(1, 10**40)
        before, after = str(1 - epsilon), str(1 + epsilon)
        self.assertEqual(float(Q(before)), float(Q(after)))
        self.assertEqual(analyze("1", "1", before)["face_gap"], str(2 * epsilon))
        self.assertEqual(analyze("1", "1", after)["status"], "past_contact")
        with TemporaryDirectory() as folder:
            path = Path(folder) / "frame.vtu"
            for time in (before, str(epsilon)):
                with self.assertRaisesRegex(ValueError, "Float64"):
                    analyze("1", "1", time, vtk=path)
                self.assertFalse(path.exists())

    def test_invalid_parameters(self):
        for args in (
            ("-1", "1", "1"),
            ("1", "0", "1"),
            ("0", "-1", "0"),
            ("1", "1", "-1/10"),
            ("nan", "1", "0"),
            ("1", "inf", "0"),
            ("1", "1", "1/0"),
            ("1e64", "1", "0"),
            (0.1, "1", "0"),
        ):
            with self.subTest(args=args), self.assertRaises(ValueError):
                analyze(*args)

    def test_vtk_refuses_overwrite_and_contact(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "result.vtu"
            for time in ("1/3", "5/11"):
                result = self.run_cli(time, "--vtk", path)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("接触", result.stderr)
                self.assertFalse(path.exists())
            path.write_bytes(b"old")
            for time in ("1/4", "1/3", "1"):
                result = self.run_cli(time, "--vtk", path)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(path.read_bytes(), b"old")
            with self.assertRaisesRegex(ValueError, ".vtu"):
                analyze("1", "1", "0", vtk=path.with_suffix(".txt"))

    def test_cli_and_material_mesh(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "mesh.vtu"
            result = self.run_cli("1/4", "--vtk", path)
            self.assertEqual(result.returncode, 0, result.stderr)
            expected = dict(analyze("3/2", "2", "1/4"), vtk=str(path))
            self.assertEqual(json.loads(result.stdout), expected)
            piece = ET.parse(path).find("UnstructuredGrid/Piece")
        self.assertEqual(piece.get("NumberOfPoints"), "250")
        self.assertEqual(piece.get("NumberOfCells"), "128")

        def array(group, name, scalar=int, size=1):
            data = piece.find(f"{group}/DataArray[@Name='{name}']")
            self.assertEqual(data.get("NumberOfComponents"), str(size))
            values = list(map(scalar, data.text.split()))
            return list(batched(values, size)) if size > 1 else values

        labels = array("PointData", "reference_position", Q, 3)
        points = array("Points", "position", Q, 3)
        velocities = array("PointData", "velocity", Q, 3)
        self.assertEqual(len(set(points)), 250)
        self.assertEqual(len(set(labels)), 250)
        for (x, y, z), pos, vel in zip(labels, points, velocities, strict=True):
            self.assertTrue(1 <= abs(x) <= 3 and max(abs(y), abs(z)) <= 1)
            u = 3 if x < 0 else -3
            self.assertEqual(vel, (u, 0, 0))
            self.assertEqual(pos, (x + Q(u, 4), y, z))
        self.assertEqual(min(abs(p[0]) for p in points), Q(1, 4))

        self.assertEqual(array("Cells", "types"), [12] * 128)
        self.assertEqual(array("Cells", "offsets"), list(range(8, 1025, 8)))
        cells = list(batched(array("Cells", "connectivity"), 8))
        phases = array("CellData", "phase")
        densities = array("CellData", "density")
        self.assertEqual(len(set(cells)), 128)
        self.assertEqual({i for cell in cells for i in cell}, set(range(250)))
        volumes = Counter()
        h = Q(1, 2)
        for cell, phase, density in zip(cells, phases, densities, strict=True):
            x, y, z = labels[cell[0]]
            self.assertEqual(
                [labels[i] for i in cell],
                [
                    (x + dx, y + dy, z + dz)
                    for dz in (0, h)
                    for dx, dy in ((0, 0), (h, 0), (h, h), (0, h))
                ],
            )
            cx, cy, cz = x + h / 2, y + h / 2, z + h / 2
            solid = max(abs(abs(cx) - 2), abs(cy), abs(cz)) < h
            self.assertEqual(phase, 2 if solid else int(cz < 0))
            self.assertEqual(density, 1 + phase)
            volumes[phase] += h**3
        self.assertEqual(volumes, {0: 7, 1: 7, 2: 2})


if __name__ == "__main__":
    unittest.main()
