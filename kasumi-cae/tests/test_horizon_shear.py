"""Check the chord reconstruction against the exact solution in tests only."""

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

from solvers.horizon_lean import certificate
from solvers.horizon_shear import analyze

ROOT = Path(__file__).resolve().parents[1]


def errors(label, velocity, point, c, t):
    x, y, z = label
    exact = c * x + max(y, 0) ** 2, c * y + max(z, 0) ** 2, c * z
    current = [a + t * u for a, u in zip(label, exact, strict=True)]

    def norm(a, b):
        return max(abs(x - y) for x, y in zip(a, b, strict=True))

    return norm(velocity, exact), norm(point, current)


class HorizonShearTests(unittest.TestCase):
    def test_lean_readout_reports_supplied_values(self):
        report = analyze("1", "1/2", 16)
        before = certificate(report)
        self.assertIn("Readout 1 (1/2) 16 (1/8) (3/2) (27/8) (1/512) (1/256)", before)
        report["velocity_error_bound"] = "1/257"
        report["sample"]["position"][1] = "24/256"
        mutated = certificate(report)
        self.assertIn("(1/512) (1/257)", mutated)
        self.assertIn("![(1/256),(3/32),(3/32)]", mutated)
        self.assertEqual(
            before.replace("(1/256)\n", "(1/257)\n").replace("(25/256)", "(3/32)"),
            mutated,
        )

    def test_lean_readout_only_rationals(self):
        report = analyze("-7/11", "3/5", 24)
        self.assertIn("Readout (-7/11) (3/5) 24 (1/12)", certificate(report))
        for value in (1.5, "1/0", "1\nend", "1e-4", "1/2 extra", "0" * 1025):
            with self.subTest(value=value), self.assertRaises(ValueError):
                certificate(dict(report, dilation=value))
        report["sample"]["position"].pop()
        with self.assertRaises(ValueError):
            certificate(report)

    def test_sharp_for_compression_and_expansion(self):
        for c, t in (("1", "1/2"), ("-7/11", "3/5"), ("0", "0")):
            for n in (8, 16, 24, 32):
                result = analyze(c, t, n)
                self.assertEqual(Q(result["cell_width"]), Q(2, n))
                self.assertEqual(Q(result["volume_ratio"]), (1 + Q(c) * Q(t)) ** 3)
                bounds = (
                    Q(result["velocity_error_bound"]),
                    Q(result["position_error_bound"]),
                )
                self.assertEqual(bounds, (Q(1, n**2), Q(t) / n**2))
                sample = result["sample"]
                a, v, p = (
                    tuple(map(Q, sample[k]))
                    for k in ("reference_position", "velocity", "position")
                )
                self.assertEqual(a, (0, Q(1, n), Q(1, n)))
                self.assertEqual(errors(a, v, p, Q(c), Q(t)), bounds)

    def test_parameters(self):
        for c, t, n in (
            ("-1", "1", 8),
            ("-2", "1", 8),
            ("0", "-1", 8),
            ("nan", "0", 8),
            ("1", "0", 0),
            ("0", "0", 9),
            ("0", "0", 40),
            ("0", "0", 8.0),
        ):
            with self.subTest(c=c, t=t, n=n), self.assertRaises(ValueError):
                analyze(c, t, n)

    def test_vtk_rejection(self):
        with TemporaryDirectory() as work:
            path = Path(work) / "frame.vtu"
            d = 10**63
            for c, t in (
                ("1e63", "1e63"),
                ("-1", str(1 - Q(1, 10**40))),
                (str(Q(1 - d, d)), str(Q(d + 1, d))),
            ):
                # The rational result remains valid even if Float64 cannot carry it.
                self.assertGreater(Q(analyze(c, t, 8)["dilation"]), 0)
                with self.assertRaisesRegex(ValueError, "Float64"):
                    analyze(c, t, 8, vtk=path)
                self.assertFalse(path.exists())
            path.write_bytes(b"previous")
            with self.assertRaises(FileExistsError):
                analyze("1", "0", 8, vtk=path)
            self.assertEqual(path.read_bytes(), b"previous")

    def test_negative_fraction_cli_and_mesh(self):
        with TemporaryDirectory() as work:
            path = Path(work) / "frame.vtu"
            cmd = [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.horizon_shear",
                "--rate",
                "-1/2",
                "--time",
                "1/2",
                "--cells",
                "8",
                "--vtk",
                path,
            ]
            run = subprocess.run(
                cmd, cwd=ROOT, text=True, capture_output=True, check=False
            )
            self.assertEqual(run.returncode, 0, run.stderr)
            report = json.loads(run.stdout)
            piece = ET.parse(path).find("UnstructuredGrid/Piece")
        self.assertEqual(report["dilation"], "3/4")
        self.assertEqual(report["vtk"], str(path))
        self.assertEqual(piece.get("NumberOfCells"), "1024")
        self.assertEqual(piece.get("NumberOfPoints"), "1445")

        def array(name, size=1, scalar=Q):
            node = piece.find(f".//DataArray[@Name='{name}']")
            values = list(map(scalar, node.text.split()))
            return list(batched(values, size)) if size > 1 else values

        # All numbers here are dyadic, so this snapshot is exact in binary64.
        labels = array("reference_position", 3)
        points = array("position", 3)
        velocities = array("velocity", 3)
        self.assertEqual(len(set(points)), 1445)
        observed = []
        for a, v, p in zip(labels, velocities, points, strict=True):
            self.assertEqual(p, tuple(x + u / 2 for x, u in zip(a, v, strict=True)))
            observed.append(errors(a, v, p, Q(-1, 2), Q(1, 2)))
        self.assertEqual(max(e[0] for e in observed), Q(report["velocity_error_bound"]))
        self.assertEqual(max(e[1] for e in observed), Q(report["position_error_bound"]))

        cells = array("connectivity", 8, int)
        self.assertEqual(len(set(cells)), 1024)
        self.assertEqual(array("offsets"), list(range(8, 8193, 8)))
        self.assertEqual(array("types"), [12] * 1024)
        volumes = Counter()
        for cell, phase, density, ratio in zip(
            cells,
            array("phase"),
            array("reference_density"),
            array("volume_ratio"),
            strict=True,
        ):
            x, y, z = labels[cell[0]]
            solid = all(Q(-3, 4) <= a < Q(-1, 4) for a in (x, y, z))
            self.assertEqual(phase, 2 if solid else int(x < 0))
            self.assertEqual(density, phase + 1)
            self.assertEqual(ratio, Q(27, 64))
            o, a, _, b, d, *_ = (points[i] for i in cell)
            self.assertEqual(a[1:], o[1:])
            self.assertEqual(b[2], o[2])
            volume = (a[0] - o[0]) * (b[1] - o[1]) * (d[2] - o[2])
            self.assertGreater(volume, 0)
            self.assertEqual(volume, (labels[cell[1]][0] - x) * Q(1, 64) * ratio)
            volumes[phase] += volume / ratio
        self.assertEqual(volumes, {0: 4, 1: Q(31, 8), 2: Q(1, 8)})


if __name__ == "__main__":
    unittest.main()
