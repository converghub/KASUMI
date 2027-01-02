"""Independent checks of outward rounding and the saved comparison page."""

import json
import re
import unittest
from copy import deepcopy
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from pathlib import Path

from solvers.driven import encode
from solvers.feedback import HEATS
from solvers.feedback_certificate import certify
from solvers.feedback_view import render


class FeedbackCertificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parents[2] / "research/records/free_result"
        cls.record = json.loads((cls.root / "feedback.json").read_bytes())
        cls.report = certify(cls.record)

    def test_rounding(self):
        with localcontext() as ctx:
            ctx.prec = 85
            for c, run in zip(self.report, self.record["cases"], strict=True):
                k = 1 + D(str(run["amplitude"]))
                b = (k - 1) ** 2 / (2 * k)
                bulk = (16 * b + 2) ** 2 * b
                self.assertEqual(Q(c["amplitude"]), Q(str(run["amplitude"])))
                rad = sorted((k.sqrt(), 1 / k.sqrt()))
                self.assertLessEqual(D(c["radius"][0]), rad[0])
                self.assertGreaterEqual(D(c["radius"][1]), rad[1])
                for rr, row in zip(c["rows"], run["rows"], strict=True):
                    slip = D(3) * D(row["time"]) / 16
                    values = {
                        "radius": D(rr["radius"]),
                        **{k: D(v) for k, v in row["heat"].items()},
                    }
                    self.assertEqual(float(D(row["Q"][-1]).sqrt()), rr["radius"])
                    boxes = {
                        "radius": rad,
                        "bulk": (0, bulk),
                        "slip": (slip, slip),
                        **{k: (0, b) for k in ("drag", "liquid", "solid")},
                    }
                    self.assertEqual(set(rr["errors"]), set(boxes))
                    for key, (lo, hi) in boxes.items():
                        y = values[key]
                        exact = max(y - lo, hi - y)
                        err = D(rr["errors"][key])
                        self.assertGreaterEqual(err, exact)
                        self.assertLess(err - exact, D("2e-12"))
                    self.assertLessEqual(sum(D(row["heat"][k]) for k in HEATS[1:4]), b)
                    self.assertEqual(rr["errors"]["slip"], "0.000000000000")

    def test_foreign_inputs(self):
        for key in ("beta", "cells", "s0", "kappa", "steps", "masses", "tube"):
            with self.subTest(field=key), self.assertRaises(ValueError):
                certify(dict(self.record, **{key: 0}))
        for k in ("time", "Q", "heat"):
            d = deepcopy(self.record)
            row = d["cases"][0]["rows"][3]
            row[k] = {"time": 0.0, "Q": [1], "heat": {}}[k]
            with self.assertRaises(ValueError):
                certify(d)
        d = deepcopy(self.record)
        d["cases"][0]["amplitude"] = 0.600001
        with self.assertRaises(ValueError):
            certify(d)

    def test_arbitrary_reading(self):
        d = deepcopy(self.record)
        d["cases"][1]["rows"][12]["heat"]["drag"] = -1.25
        self.assertGreater(D(certify(d)[1]["rows"][12]["errors"]["drag"]), D("1.31"))

    def test_saved_view(self):
        self.assertEqual(
            (self.root / "feedback_certificate.json").read_bytes(),
            encode(self.report).encode(),
        )
        html = render(
            self.record, json.loads((self.root / "feedback_verified.json").read_bytes())
        )
        self.assertEqual((self.root / "feedback.html").read_bytes(), html.encode())
        self.assertNotIn("http", html)
        embedded = html.split('id="data" type="application/json">', 1)[1].split(
            "</script>", 1
        )[0]
        self.assertEqual(
            json.loads(embedded), {"run": self.record, "bounds": self.report}
        )
        ids = re.findall(r'\bid="([^"]+)"', html)
        self.assertEqual(len(set(ids)), len(ids))
        self.assertTrue(set(re.findall(r'el\("([^"]+)"\)', html)) <= set(ids))
