"""Numerical and input boundaries of the continuum startup diagnostic."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from solvers.traction_check import analyze, check

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/traction/start.json"


class TractionCheckTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(EXAMPLE.read_text(encoding="utf-8"))

    def run_cli(self, path):
        return subprocess.run(
            [sys.executable, "-B", "-W", "error", "-m", "solvers.traction_check", path],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_cli_exact_example(self):
        result = self.run_cli(EXAMPLE.relative_to(ROOT))
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report, check(EXAMPLE))
        self.assertEqual(report["input"], self.data)
        self.assertEqual(report["face"], "固液境界")
        self.assertEqual(report["status"], "incompatible")
        self.assertEqual(report["signed_increment"], "9/64")
        self.assertEqual(report["allowance"], "5/256")
        self.assertEqual(report["excess"], "31/256")
        self.assertEqual(report["lower_bound"], "31/32")
        self.assertEqual(report["upper_bound"], "41/32")
        self.assertEqual(report["signed_interval"], ["31/32", "41/32"])

    def test_zero_uncertainty(self):
        self.data.update(ux_y="-1/8", uy_x="1/16", epsilon="0", Kx="0")
        report = analyze(self.data)
        self.assertEqual(report["signed_interval"], ["-1/2", "-1/2"])
        self.assertEqual(report["upper_bound"], report["lower_bound"])
        self.assertEqual(report["status"], "incompatible")

    def test_equality_and_roundoff(self):
        self.data.update(h="1", ux_y="1", Kx="0", epsilon=".25")
        exact = analyze(self.data)
        self.assertEqual(exact["status"], "inconclusive")
        self.assertEqual(exact["excess"], "0")
        self.assertEqual(exact["signed_interval"], ["0", "2"])
        self.assertEqual(exact["lower_bound"], "0")
        # A binary64 conversion would erase the strict inequality.
        self.data["ux_y"] = "1.00000000000000000001"
        above = analyze(self.data)
        self.assertEqual(above["status"], "incompatible")
        self.assertEqual(above["lower_bound"], "1/100000000000000000000")

    def test_bottom_negative_increment(self):
        self.data.update(y0="-1", ux_y="-9/64", Kx="0.5", Ky="3/2")
        report = analyze(self.data)
        self.assertEqual(report["face"], "固体底面")
        self.assertEqual(report["status"], "incompatible")
        self.assertEqual(report["signed_increment"], "-9/64")
        self.assertEqual(report["input"]["Kx"], "1/2")
        self.assertEqual(report["lower_bound"], "31/32")
        self.assertEqual(report["upper_bound"], "41/32")
        self.assertEqual(report["signed_interval"], ["-41/32", "-31/32"])

    def test_rigid_rotation_with_translation(self):
        # (-2y + 3, 2x - 1) at y=0 is shear free despite nonzero curl.
        self.data.update(ux0="3", ux_y="11/4", uy0="-1", uy_x="-3/4", Kx="0")
        report = analyze(self.data)
        self.assertEqual(report["status"], "inconclusive")
        self.assertEqual(report["signed_increment"], "0")
        self.assertEqual(report["excess"], "-1/256")
        self.assertEqual(report["signed_interval"], ["-1/32", "1/32"])
        self.assertEqual(report["upper_bound"], "1/32")
        self.assertEqual(report["lower_bound"], "0")

    def test_curvature_can_explain_signal(self):
        # ux=y² and uy=2x² at the origin attain the two curvature costs.
        self.data.update(ux_y="1/64", uy_x="1/32", Ky="4", epsilon="0")
        report = analyze(self.data)
        self.assertEqual(report["status"], "inconclusive")
        self.assertEqual(report["allowance"], "3/64")
        self.assertEqual(report["excess"], "0")

    def test_realizable_extremes(self):
        # Independent extremization over the four error corners and
        # the two constant second derivatives of transverse quadratics.
        for h, err, kx, ky in product(
            ("1/17", "1"), ("0", "1/3"), ("0", "2"), ("0", "7/8")
        ):
            data = dict(
                self.data,
                h=h,
                epsilon=err,
                Kx=kx,
                Ky=ky,
                ux0="5/7",
                uy_x="-2/5",
                uy0="1/6",
            )
            result = analyze(data)
            values = [Q(data[k]) for k in ("ux0", "ux_y", "uy0", "uy_x")]
            slopes = []
            for corner in product((-1, 1), repeat=6):
                a, b, c, d = [
                    v + e * Q(err) for v, e in zip(values, corner[:4], strict=True)
                ]
                sx = (b - a) / Q(h) - corner[4] * Q(kx) * Q(h) / 2
                sy = (d - c) / Q(h) - corner[5] * Q(ky) * Q(h) / 2
                slopes.append(sx + sy)
            lo, hi = min(slopes), max(slopes)
            self.assertEqual(result["signed_interval"], [str(lo), str(hi)])
            self.assertEqual(result["lower_bound"], str(max(0, lo, -hi)))
            self.assertEqual(result["upper_bound"], str(max(abs(lo), abs(hi))))

    def test_hidden_shear_on_finite_lattices(self):
        # A C² transverse velocity is zero on every layer y = k h.
        # At y = 0 its derivative is h, whereas the zero field has slope 0.
        for n in (2, 8, 32, 128):
            h = Q(1, n)

            def velocity(y, width=h):
                return width * y * max(0, 1 - (y / width) ** 2) ** 3

            self.assertTrue(all(velocity(k * h) == 0 for k in range(-n, n + 1)))
            data = dict(self.data, h=str(h), ux_y=str(velocity(h)), Kx="9", epsilon="0")
            report = analyze(data)
            self.assertEqual(report["status"], "inconclusive")
            lo, hi = map(Q, report["signed_interval"])
            self.assertTrue(lo <= 0 < h <= hi)
            # A sample inside the layer can detect a shear. For
            # 0 <= y <= h the derivative variation is at most 9 y.
            step = h / 16
            data.update(h=str(step), ux_y=str(velocity(step)))
            report = analyze(data)
            self.assertEqual(report["status"], "incompatible")
            lo, hi = map(Q, report["signed_interval"])
            self.assertTrue(0 < lo <= h <= hi)

    def test_invalid_fields(self):
        for key, bad in {
            "y0": ["1", "-1/2", "-2"],
            "h": ["0", "-1", "1.00000000000000000001"],
            "epsilon": ["-1/1024"],
            "Kx": ["-2"],
            "Ky": ["-.1"],
            "uy0": [
                1,
                True,
                None,
                [],
                "1/0",
                "NaN",
                "inf",
                "1e999999",
                "1" * 65,
                "1/" + "9" * 65,
                "0" * 161,
            ],
        }.items():
            for value in bad:
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    analyze({**self.data, key: value})
        for obj in ([], {**self.data, "extra": "0"}, {"h": "1"}):
            with self.subTest(obj=obj), self.assertRaises(ValueError):
                analyze(obj)

    def test_bad_file(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "bad.json"
            source = EXAMPLE.read_bytes()
            for raw in (
                source + b" " * 4096,
                source.replace(b'"9/64"', b"NaN"),
                source.replace(b'"1/8"', b"0.125"),
                source.replace(b'"1/8"', b"1"),
                b"\xff",
                b"[" * 1500 + b"]" * 1500,
            ):
                path.write_bytes(raw)
                with self.assertRaises(ValueError):
                    check(path)
            path.write_bytes(b'{"h":"1/8",' + source[1:])
            failed = self.run_cli(path)
            self.assertEqual(failed.returncode, 2)
            self.assertEqual(failed.stdout, "")
            self.assertNotIn("Traceback", failed.stderr)
            self.assertIn("重複", failed.stderr)
