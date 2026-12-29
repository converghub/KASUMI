"""Boundary-only recovery, identifiability and box-noise checks."""

import json
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import product

import project as pr
from solvers.impact_core import evaluate
from solvers.impact_interval import I
from solvers.impact_report import encode
from solvers.impact_sensors import calibrate, recover, sensors

CHANNELS = ("shock", "drag", "viscous", "solid", "slip", "space", "time", "iteration")


def params(preset=0, **overrides):
    return pr.checked("impact", pr.select("impact", preset) | overrides)


def experiment(preset=0, noise=0.0, **overrides):
    return evaluate(params(preset, sensor_noise=noise, **overrides), sensors)


class BoundarySensors(unittest.TestCase):
    def encloses(self, v, x):
        self.assertLessEqual(v.lo, F(x))
        self.assertGreaterEqual(v.hi, F(x))

    def test_hand_calculation_and_default_noise(self):
        p = params()
        p.pop("sensor_noise", None)
        r, q, s = evaluate(p, sensors)
        self.assertEqual(s["first"], I(F(21, 32)))
        self.assertEqual(s["seam"], I(F(3, 80)))
        self.assertEqual(s["reading"], q["measured"])
        self.assertEqual(s["noise"], I(0))
        self.assertEqual(s["reading_noise"], I(0))
        self.assertEqual(s["status"], "positive")
        self.assertEqual(s["bounds"], s["estimate"])
        self.assertEqual(set(s["radius"].values()), {I(0)})
        self.assertEqual(r.start, I(F(-1, 2)))
        with localcontext() as ctx:
            ctx.prec = 112
            a = D(-1).exp()
            tail = D(".4") / D("2.5").sqrt()
            span = 1 + tail
            self.encloses(s["second"], D(".5625") * a + D(".09375"))
            self.encloses(s["contrast"], 1 - a)
            ref = {
                "drift_square": D(".5625"),
                "combined": D(".75") * span,
                "drag": D("2.25") * (1 - (-2 * span).exp()),
                "viscous": D(".45") * span,
                "solid": D(".2") * (D(".5") + 2 * tail) * span,
                "slip": D(".3") * span,
            }
            for k, x in ref.items():
                self.encloses(s["estimate"][k], x)

    def test_reflections_and_fan_exposure(self):
        for k, m in product((0.4, 1.0, 1.6), repeat=2):
            with self.subTest(ratio=k, solid_ratio=m):
                _, q, s = experiment(
                    ratio=k, solid_ratio=m, fraction=1, front_start=0.25, front_end=0.8
                )
                self.assertEqual(s["status"], "positive")
                for key in CHANNELS:
                    self.encloses(s["estimate"][key] - q[key], 0)
                    self.assertLess(s["estimate"][key].width, F(1, 10**22))
                self.encloses(s["estimate"]["combined"] - q["viscous"] - q["slip"], 0)

    def test_exterior_equivalence_and_manual_recovery(self):
        # Keep nu * alpha and alpha + V fixed, swapping the two heat shares.
        r, q, s = experiment()
        other, q2, t = experiment(nu=0.15, shear=0.5, slip=0.75)
        p = params()
        settings = {k: p[k] for k in ("steps", "bands", "front_start", "front_end")}
        c = calibrate(settings, r)
        self.assertEqual(c, calibrate(settings, other))
        self.assertEqual(s["first"], t["first"])
        self.encloses(s["second"] - t["second"], 0)
        self.encloses(s["reading"] - t["reading"], 0)
        self.assertNotEqual(s["seam"], t["seam"])
        wall = {"first": s["first"], "second": s["second"]}
        exterior = recover(c, **wall, reading=s["reading"])
        for field in ("estimate", "bounds", "radius"):
            self.assertNotIn("viscous", exterior[field])
            self.assertNotIn("slip", exterior[field])
        self.assertNotIn("solid", recover(c, **wall, seam=t["seam"])["estimate"])
        self.encloses(exterior["estimate"]["combined"] - q["viscous"] - q["slip"], 0)
        manual = recover(c, **wall, seam=t["seam"], reading=s["reading"])
        self.assertEqual(manual["estimate"]["solid"], exterior["estimate"]["solid"])
        self.assertGreater(manual["estimate"]["slip"].lo, q["slip"].hi)
        for key in CHANNELS:
            self.encloses(manual["estimate"][key] - q2[key], 0)

    def test_noise_extrema_are_attained_by_box_corners(self):
        # Both signs of the first solid gain and a tiny decay at long lead.
        eps, energy = F(1, 1000), F(1, 400)
        for lead in (0.001, 0.5, 100.0):
            with self.subTest(lead=lead):
                r, _, s = experiment(lead=lead)
                c = calibrate(params(lead=lead), r)
                y = {k: s[k] for k in ("first", "second", "seam", "reading")}
                nominal = recover(c, **y, noise=eps, reading_noise=energy)
                errors = {key: [] for key in nominal["radius"]}
                for signs in product((-1, 1), repeat=4):
                    z = {
                        k: y[k] + sign * (energy if k == "reading" else eps)
                        for k, sign in zip(y, signs, strict=True)
                    }
                    shifted = recover(c, **z)
                    for key, value in shifted["estimate"].items():
                        errors[key].append(abs(value - s["estimate"][key]))
                        self.encloses(value - nominal["bounds"][key], 0)
                for key, observed in errors.items():
                    radius = nominal["radius"][key]
                    self.assertLessEqual(max(d.lo for d in observed), radius.hi, key)
                    self.assertGreaterEqual(max(d.hi for d in observed), radius.lo, key)
                    self.assertLess(radius.width, F(1, 10**30), key)
                self.assertEqual(nominal["radius"]["space"], I(0))
                self.assertEqual(nominal["radius"]["shock"], I(0))

    def test_independent_energy_noise_and_seam_cancellation(self):
        r, _, s = experiment()
        c = calibrate(params(), r)
        y = {k: s[k] for k in ("first", "second", "reading")}
        a = recover(c, **y, noise=0.001)
        b = recover(c, **y, seam=I(0, 1), noise=0.001)
        d = recover(c, **y, reading_noise=0.005)
        self.assertEqual(a["bounds"]["solid"], b["bounds"]["solid"])
        self.assertEqual(a["radius"]["solid"], b["radius"]["solid"])
        self.assertEqual(d["radius"]["solid"], I(F(1, 200)))
        for k in d["radius"].keys() - {"solid"}:
            self.assertEqual(d["radius"][k], I(0))

    def test_synthetic_sampling_uses_only_one_auxiliary_signal(self):
        # Remove every budget entry except the instrument total, as
        # well as the unknown solid rate and damping from the parameters.
        def limited(p, r, q):
            visible = {k: v for k, v in p.items() if k not in ("rate", "damping")}
            return sensors(visible, r, {"measured": q["measured"] + 1})

        p = params(2, sensor_noise=0.001, drift=1.25, rate=0.375)
        r, _, shifted = evaluate(p, limited)
        _, q, original = evaluate(p, sensors)
        self.assertEqual(shifted["noise"], I(F(1, 1000)))
        self.assertEqual(shifted["radius"], original["radius"])
        for k in CHANNELS:
            self.encloses(shifted["estimate"][k] - q[k], int(k == "solid"))
        # A calibration with different film parameters can still recover
        # the observed W² and solid heat from these instrument reports.
        c = calibrate(params(2), r)
        measurements = {k: original[k] for k in ("first", "second", "seam", "reading")}
        manual = recover(c, **measurements, noise=0.001)
        self.assertEqual(manual, original)
        self.encloses(manual["estimate"]["drift_square"], F(25, 16))

    def test_conditioning_long_clock_and_serialization(self):
        _, _, short = experiment(noise=0.001, lead=0.001)
        self.assertEqual(short["status"], "unresolved")
        self.assertIn("drift_square", short["uncertain"])
        self.assertGreater(short["radius"]["drift_square"].lo, 1)
        r, q, long = experiment(
            noise=0.001, pressure=0.0001, jump=0.00002, depth=100.0, steps=10**6
        )
        self.assertGreater(r.span.lo, 2200)
        for key in CHANNELS:
            self.encloses(long["estimate"][key] - q[key], 0)
        for field in ("estimate", "bounds", "radius"):
            exact = encode(long[field], True)
            display = encode(long[field], False)
            json.dumps(display, allow_nan=False)
            for k, ends in exact.items():
                lo, hi = map(F, ends)
                a, b = map(F, display[k])
                self.assertTrue(a <= lo <= hi <= b, k)

    def test_inconsistent_unresolved_and_invalid(self):
        r, _, _ = experiment()
        c = calibrate(params(), r)
        y = {"first": 1, "second": 0.75}
        for overrides, reason in (
            ({"first": 0.75}, "drift_square"),
            ({"seam": 0}, "slip"),
            ({"seam": 1}, "viscous"),
            ({"reading": 0}, "solid"),
            ({"noise": 10, "reading": 0}, "net"),
        ):
            with self.subTest(overrides=overrides):
                bad = recover(c, **(y | overrides))
                self.assertEqual(bad["status"], "inconsistent")
                self.assertIn(reason, bad["impossible"])
        self.assertEqual(recover(c, **y)["status"], "positive")
        self.assertEqual(recover(c, **y, seam=0, noise=0.001)["status"], "unresolved")
        self.assertEqual(recover(c, **y, noise=100)["status"], "unresolved")
        for bad in (True, "1e999999999999", float("inf"), float("nan")):
            with self.assertRaises(ValueError):
                recover(c, first=bad, second=1)
        for invalid in (
            {"noise": I(-1, 0)},
            {"reading_noise": 1},
            {"reading_noise": -1},
        ):
            with self.assertRaises(ValueError):
                recover(c, **y, **invalid)
        for invalid in (
            {"steps": 0},
            {"bands": 0.5},
            {"front_end": 2},
            {"front_start": I(0, 1)},
        ):
            with self.assertRaises(ValueError):
                calibrate(params() | invalid, r)
