"""End-to-end checks of the circular-strip model and its exported enclosures."""

import csv
import math
import unittest
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import project as pr
from solvers.arc_fields import frames, samples
from solvers.arc_report import results


def params(preset=0, **changes):
    return pr.checked("arc", pr.select("arc", preset) | changes)


def interpretations(v):
    return (F(v), F(str(v)))


class Arc(unittest.TestCase):
    def test_applicability_limits(self):
        # Decimal equality holds even when the binary product rounds up.
        self.assertGreater(0.1 * 0.2, 0.02)
        p = params(stiffness=0.2, nu=0.02, duration=0.1)
        report, _ = results(p)
        self.assertFalse(report["arc"]["within_horizon"])
        self.assertIn("強楕円性", report["notes"][0])
        self.assertEqual(len(pr.summary(report)["missed"]), 1)
        self.assertIn("強楕円性", pr.summary(report)["missed"][0])
        with self.assertRaisesRegex(ValueError, "ν/k"):
            pr.checked("arc", p | {"duration": math.nextafter(0.1, math.inf)})
        for name in ("fraction", "exchange", "variation"):
            for endpoint in (0, 1):
                with (
                    self.subTest(name=name, endpoint=endpoint),
                    self.assertRaises(ValueError),
                ):
                    params(**{name: endpoint})
        for name in ("shock_mach", "gamma", "material_gamma"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                params(**{name: 1})
        for name in (
            "duration",
            "radius",
            "tension",
            "density",
            "length",
            "alpha",
            "slip",
            "drift",
        ):
            with self.subTest(name=name), self.assertRaises(ValueError):
                params(**{name: 0})

    def test_pressure_sign_after_surface_tension(self):
        # Several legal decimal inputs put the Laplace pressure and the
        # prestress within one binary64 ulp. Round only their difference.
        for radius, tension in (
            (0.82, 0.5857142857142857),
            (0.17, 0.12142857142857143),
            (0.82, 2.6357142857142857),
            (0.7, 0.5),
        ):
            with self.subTest(radius=radius, tension=tension):
                p = params(radius=radius, tension=tension)
                data = samples(p, 0, False)
                low = F(5, 7) - F(str(tension)) / F(str(radius))
                for index, q in ((0, low), (-1, low + F(5, 2))):
                    self.assertEqual(data["pressure"][0, 0, index], float(q))
                    self.assertEqual(data["normal"][0, 0, index], -float(q))
                report, _ = results(p)
                self.assertEqual(
                    any("初期圧力はゼロ以下" in note for note in report["notes"]),
                    low <= 0,
                )

    def test_rounded_away_positive_heat_and_weakest_normal_shock(self):
        p = params(
            fraction=math.nextafter(0.0, 1.0),
            exchange=math.nextafter(1.0, 0.0),
            shock_mach=math.nextafter(1.0, 2.0),
            duration=1e-14,
            gamma=1000,
            material_gamma=1.0001,
            offset=1e6,
        )
        r, exact = results(p)
        self.assertTrue(pr.summary(r)["passed"])
        self.assertTrue(any("ゼロになる量" in note for note in r["notes"]))
        self.assertTrue(any("密度変化" in note for note in r["notes"]))
        self.assertGreater(F(exact["budget"]["solid_shock"][0]), 0)
        self.assertEqual(
            r["arc"]["budget"]["solid_shock"], [0.0, math.nextafter(0.0, 1.0)]
        )
        self.assertGreater(F(exact["state"]["ratio"][0]), 1)

    def test_exported_enclosures_and_risk(self):
        weak = params(
            shock_mach=1.000001,
            gamma=1000,
            material_gamma=1.0001,
            offset=1e6,
            alpha=0.0001,
            duration=1e-8,
        )
        for p in [*(params(i) for i in range(len(pr.SPECS["arc"]["presets"]))), weak]:
            with self.subTest(n=p["shock_mach"], fraction=p["fraction"]):
                report, exact = results(p)
                self.assertTrue(pr.summary(report)["passed"])
                public = report["arc"]
                metrics = {key: v for key, _, _, v in report["metrics"]}
                self.assertTrue(set(metrics).isdisjoint({"space", "time", "iteration"}))
                self.assertEqual(len(report["frames"]), 17)
                self.assertEqual(report["frames"][-1][1], p["duration"])
                for group in ("state", "budget", "inputs"):
                    for k, pair in exact[group].items():
                        lo, hi = map(F, pair)
                        a, b = public[group][k]
                        self.assertLessEqual(max(interpretations(a)), lo, k)
                        self.assertGreaterEqual(min(interpretations(b)), hi, k)
                        if group == "inputs":
                            self.assertEqual((lo, hi), (F(str(p[k])),) * 2)
                for key in ("shock", "total", "work"):
                    saved = public["printed"][key]
                    self.assertEqual(metrics[key + "_center"], saved["value"])
                    self.assertEqual(metrics[key + "_radius"], saved["radius"][1])
                    low = F(exact["budget"][key + "_lower"][0])
                    high = F(exact["budget"][key + "_upper"][1])
                    self.assertLessEqual(
                        max(interpretations(metrics[key + "_lower"])), low
                    )
                    self.assertGreaterEqual(
                        min(interpretations(metrics[key + "_upper"])), high
                    )
                    for v in interpretations(saved["value"]):
                        worst = max(abs(v - low), abs(v - high))
                        self.assertLessEqual(
                            worst, min(interpretations(saved["radius"][1]))
                        )
                if p == weak:
                    # A perfectly valid open interval narrower than one ulp.
                    saved = public["printed"]["total"]
                    self.assertGreater(
                        saved["allowance"][0], public["budget"]["radius"][1]
                    )
                    self.assertGreater(public["budget"]["width"][0], 0)
                for curve in report["curves"]:
                    self.assertEqual(curve["data"][0], [0, 0])
                    self.assertEqual(curve["data"][-1][0], p["duration"])
                    self.assertTrue(np.isfinite(curve["data"]).all())

    def test_unchanged_fields_and_mesh_independent_budget(self):
        a, b = params(0), params(1)
        self.assertNotEqual(a["fraction"], b["fraction"])
        self.assertEqual(a | {"fraction": b["fraction"]}, b)
        for _, t in frames(a):
            left, right = samples(a, t, False), samples(b, t, False)
            for key in left:
                np.testing.assert_array_equal(left[key], right[key])
        self.assertEqual(
            results(a)[1]["budget"], results(params(resolution=96))[1]["budget"]
        )

    def test_low_mach_translating_shock(self):
        for mach in (0.0, 1e-15, 1e-100, math.nextafter(0.0, math.inf)):
            with self.subTest(mach=mach):
                p = params(
                    mach=mach,
                    shock_mach=1000,
                    curl=0,
                    density=1,
                    offset=0,
                    material_gamma=1.4,
                )
                data = samples(p, 0, False)
                # With these parameters the incident gas, shifted liquid,
                # second liquid and solid have exactly the same axial velocity.
                np.testing.assert_array_equal(data["ux"][:, :, :2], mach)
                exact = F(str(mach)) - F(5, 6) * (1000 - F(1, 1000))
                np.testing.assert_array_equal(data["ux"][:, :, 2:], float(exact))

    def test_interface_and_wave_traces(self):
        p = params()
        t = p["duration"]
        data = samples(p, t, True)
        x, y, z = (data[k] for k in "xyz")
        for axis in (x, y, z):
            self.assertTrue((np.diff(axis) > 0).all())
        self.assertEqual(data["pressure"].shape, (len(z), len(y), len(x)))
        origin = int(np.flatnonzero(z == 0)[0])
        core = int(np.flatnonzero(y == -0.5)[0])
        face = int(np.flatnonzero(y == 1)[0])
        self.assertAlmostEqual(data["ux"][origin, core, 0], p["mach"])
        self.assertAlmostEqual(data["vorticity"][origin, core, 0], p["curl"])
        self.assertAlmostEqual(data["vorticity"][origin, core, -1], 0.75)
        self.assertAlmostEqual(x[1], (p["mach"] - p["shock_mach"]) * t)
        self.assertEqual(x[2], math.nextafter(x[1], math.inf))
        np.testing.assert_allclose(
            data["pressure"][:, :, 2] - data["pressure"][:, :, 1], 2.5
        )
        for j, depth in enumerate(z):
            arc = -1 - math.sqrt(p["radius"] ** 2 - depth**2)
            cut = int(np.flatnonzero(y == arc)[0])
            self.assertEqual(y[cut + 1], math.nextafter(arc, math.inf))
            self.assertEqual(
                tuple(data["material"][j, [cut, cut + 1, face, face + 1], 0]),
                (2, 1, 2, 3),
            )
            self.assertAlmostEqual(
                data["pressure"][j, cut + 1, 0] - data["pressure"][j, cut, 0], 0.5
            )
            self.assertAlmostEqual(
                data["temperature"][j, cut, 0], data["temperature"][j, cut + 1, 0]
            )
            self.assertAlmostEqual(
                (data["energy"][j, cut, 0] - data["temperature"][j, cut, 0])
                * data["density"][j, cut, 0],
                0.5,
            )
        for key in ("temperature", "temp_minus", "shear"):
            np.testing.assert_allclose(data[key][:, face, :], data[key][:, face + 1, :])
        for flux, speed in (("flux", "uz"), ("flux_minus", "uz_minus")):
            np.testing.assert_allclose(
                data[speed][:, face + 1, :] - data[speed][:, face, :], p["slip"]
            )
            np.testing.assert_allclose(
                data[flux][:, face + 1, :] - data[flux][:, face, :],
                data["shear"][:, face, :] * p["slip"],
            )
        solid = data["material"] == 3
        np.testing.assert_allclose(
            data["stored"][solid], p["stiffness"] * data["strain"][solid] ** 2 / 2
        )

    def test_replay_even_after_rewriting_receipt(self):
        root = Path(self.enterContext(TemporaryDirectory())) / "arc"
        pr.create(root, "arc", params(resolution=16))
        report = pr.execute(root, lambda *_: None)
        self.assertTrue(pr.verify(root)["arc"])
        self.assertEqual(report["primary"][0], "total_center")
        with (root / "arc-budget.csv").open(encoding="utf-8-sig", newline="") as f:
            exported = {
                r["id"]: [float(r["lower"]), float(r["upper"])]
                for r in csv.DictReader(f)
            }
        self.assertEqual(exported, report["arc"]["budget"])

        def change(name, mutate):
            with self.subTest(file=name):
                path = root / name
                original = path.read_bytes()
                receipt = pr.load(root / "receipt.json")
                try:
                    mutate(path)
                    changed = pr.load(root / "receipt.json")
                    changed["files"][name] = pr.digest(path)
                    pr.store(root / "receipt.json", changed)
                    with self.assertRaisesRegex(ValueError, "再計算"):
                        pr.verify(root)
                finally:
                    path.write_bytes(original)
                    pr.store(root / "receipt.json", receipt)

        def edit_frame(path):
            with np.load(path, allow_pickle=False) as data:
                fields = dict(data)
            fields["uy"][0, 0, 0] = -0.0
            np.savez(path, **fields)

        def edit_report(path):
            data = pr.load(path)
            data["arc"]["printed"]["shock"]["radius"] = [0, 0]
            pr.store(path, data)

        def edit_exact(path):
            data = pr.load(path)
            data["budget"]["entropy"] = ["0", "0"]
            pr.store(path, data)

        change("report.json", edit_report)
        change("arc-intervals.json", edit_exact)
        for name in ("metrics.csv", "checks.csv", "arc-budget.csv", "arc.vtk"):
            change(name, lambda path: path.write_bytes(path.read_bytes() + b"?"))
        change("frame-008.npz", edit_frame)
        change("fields.npz", edit_frame)
        self.assertTrue(pr.verify(root)["passed"])
