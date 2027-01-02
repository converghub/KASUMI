"""Independent integer checks of the pulse enclosures and the reported bounds."""

import json
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from math import ceil, sqrt
from pathlib import Path

from flint import arb, ctx

from solvers import feedback_verified as f
from solvers.feedback import HEATS
from solvers.feedback_view import _ceiling, render

ROOT = Path(__file__).resolve().parents[2] / "research/records/free_result"


class VerifiedFeedback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT / "feedback.json").read_bytes())
        cls.report = json.loads((ROOT / "feedback_verified.json").read_bytes())

    def test_integer_bounds(self):
        t = self.report["ticks"]
        self.assertEqual(
            (self.report["steps"], self.report["order"], self.report["bits"], t),
            (512, 42, 512, 10**20),
        )
        self.assertEqual(self.report["record"], f.digest(self.data))
        for model, case in zip(self.data["cases"], self.report["cases"], strict=True):
            self.assertEqual(len(case["rows"]), 33)
            for j, (z, cert) in enumerate(
                zip(model["rows"], case["rows"], strict=True)
            ):
                box = cert["interval"]
                errors = {}
                for k in (*f.FIELDS, *f.SCALARS):
                    if k in f.FIELDS:
                        values, limits = z[k], box[k]
                    else:
                        value = (
                            sqrt(z["Q"][-1])
                            if k == "radius"
                            else (z["heat"][k] if k in HEATS else z[k])
                        )
                        values, limits = [value], [box[k]]
                    err = 0
                    for reading, (lo, hi) in zip(values, limits, strict=True):
                        self.assertIn(hi - lo, (0, 1))
                        err = max(
                            err, ceil(max(abs(Q(reading) * t - x) for x in (lo, hi)))
                        )
                    errors[k] = err
                    self.assertGreaterEqual(Q(_ceiling(err)), Q(err, t))
                errors["heatL1"] = sum(errors[k] for k in HEATS)
                self.assertEqual(errors, cert["error"])
                self.assertEqual(box["slip"], [3 * j * t // 256] * 2)
                for k in HEATS:
                    self.assertGreaterEqual(box[k][0], 0)
                    if j:
                        self.assertGreaterEqual(
                            box[k][0], case["rows"][j - 1]["interval"][k][1]
                        )
                for k in ("excess", "bias", "biasRate"):
                    self.assertIn(box[k][1] - box[k][0], (0, 1))
                lo, hi = box["bias"]
                self.assertGreaterEqual(lo, box["excess"][0] - box["bulk"][1])
                self.assertLessEqual(hi, box["excess"][1] - box["bulk"][0])
            peaks = case["sampleMax"]
            for k, v in peaks.items():
                self.assertEqual(v, max(r["error"][k] for r in case["rows"]))
            self.assertLess(peaks["radius"], 27 * 10**8)
            self.assertLess(peaks["heatL1"], 22 * 10**7)
            self.assertLess(peaks["p"], 54 * 10**10)
            self.assertEqual(len(case["windows"]), 32)
            for i, bounds in enumerate(case["windows"]):
                for key, b in bounds.items():
                    for r in case["rows"][i : i + 2]:
                        self.assertGreaterEqual(b, r["error"][key])
            w = case["pressureWitness"]
            self.assertEqual(w["cell"], 1)
            self.assertGreater(w["lower"], t // 400)
            self.assertLess(w["lower"], case["linearMax"]["p"])

    def test_crossing(self):
        for c, direction, center in zip(
            self.report["cases"], (-1, 1), (13783531751, 15589647489), strict=True
        ):
            [event] = c["postPulseZeros"]
            self.assertEqual(event["direction"], direction)
            for value in event["rate"]:
                self.assertGreater(value * direction, 0)
            for j, s in [(16, -direction), (32, direction)]:
                for value in c["rows"][j]["interval"]["bias"]:
                    self.assertGreater(value * s, 0)
            lo, hi = event["time"]
            self.assertLess(center * 10**10, lo)
            self.assertLess(hi, (center + 1) * 10**10)
            self.assertLess(hi - lo, 2 * 10**6)
            self.assertEqual(lo * 256 // f.TICKS, event["slab"])

    def test_refuse(self):
        old = ctx.prec
        for n, p in [(33, 42), (512, 2), (0, 42)]:
            with self.assertRaises(ValueError):
                f.verify(self.data, n, p)
        with self.assertRaises(ArithmeticError):
            f.verify(self.data, 32, 42)
        self.assertEqual(ctx.prec, old)
        for key in ("reference", "liquid_density"):
            run = deepcopy(self.data)
            run["tube"][key] = True
            with self.assertRaises(ValueError):
                f.verify(run)
        for bad in (0, -1, float("nan")):
            z = f.seed()
            z[0] = arb(bad)
            with self.assertRaises(ArithmeticError):
                f.admissible(z)
        altered = deepcopy(self.data)
        altered["cases"][1]["rows"][31]["p"][2] = 0
        with self.assertRaises(ValueError):
            render(altered, self.report)
        report = deepcopy(self.report)
        report["cases"][1]["rows"][1]["error"]["p"] = 0
        with self.assertRaises(ValueError):
            render(self.data, report)

    def test_polynomial_probe(self):
        """Rebuild one complete slab across the pulse switch and bound its end."""
        with ctx.workprec(512):
            for c in self.report["cases"]:
                source = c["rows"][16]["interval"]
                z = [
                    arb(lo).union(arb(hi)) / f.TICKS
                    for lo, hi in [
                        *source["Q"],
                        *source["H"],
                        *source["K"],
                        *(source[k] for k in HEATS[:4]),
                    ]
                ]
                end, init, tail = f.step(z, 256, f.ball(Q(c["amplitude"])), 512, 42)
                block, bound = f.polynomials(init, tail, 256, 512)
                table = [block]
                test_case = {
                    "polynomialMax": bound,
                    "amplitude": c["amplitude"],
                    "polynomialDigest": f.curve_digest(c["amplitude"], bound, table),
                }
                # A single block uses normalized theta=t/2 in query.
                for time, state in (
                    (0, z),
                    (1, f.at(init, tail, arb(1) / 2)),
                    (2, end),
                ):
                    actual = f.snapshot(state, 1 + arb(time) / 512)
                    intervals = f.query(test_case, table, time)
                    for key, values in intervals.items():
                        pairs = (
                            zip(values, actual[key], strict=True)
                            if key in f.FIELDS
                            else [(values, actual[key])]
                        )
                        for (l, h), x in pairs:
                            a, b = f.ticks(x)
                            self.assertLessEqual(max(l, a), min(h, b))
                with self.assertRaises(ValueError):
                    f.query(test_case, table, 3)
                for changed in (
                    {"polynomialMax": dict(bound, Q=0)},
                    {"amplitude": "1"},
                ):
                    with self.assertRaises(ValueError):
                        f.query(test_case | changed, table, 0)
                table[0]["p"][0][0] += 1
                with self.assertRaises(ValueError):
                    f.query(test_case, table, 0)
