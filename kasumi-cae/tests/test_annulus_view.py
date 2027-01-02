"""Replay, interaction data and outward display rounding for the offline view."""

import json
import math
import unittest
from fractions import Fraction as Q
from html.parser import HTMLParser

from solvers import annulus, annulus_view
from solvers.sweep_box import ONE


class _Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = []
        self.taps = []
        self.external = []

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if "id" in fields:
            self.ids.append(fields["id"])
        if tag == "button" and "data-tap" in fields:
            self.taps.append(fields["data-tap"])
        if "src" in fields or "href" in fields:
            self.external.append(tag)


class AnnulusView(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = annulus.run(steps=32)
        cls.html = annulus_view.render(cls.data)

    def test_offline_elements(self):
        page = _Page()
        page.feed(self.html)
        page.close()
        self.assertEqual(page.external, [])
        self.assertEqual(len(set(page.ids)), len(page.ids))
        self.assertEqual(page.taps, list(annulus.TAPS[:4]))
        self.assertTrue(
            {
                "section",
                "gas",
                "liquid",
                "solid",
                "field",
                "pick",
                "chart",
                "mode",
                "value",
                "error",
                "radius",
                "inverse",
                "direct",
                "taps",
                "power",
            }
            <= set(page.ids)
        )
        self.assertNotIn("__", self.html)
        for k in (
            *annulus.CHANNELS,
            *annulus.COEFFICIENTS,
            *annulus.TAPS,
            "totalResidual",
            "splitResidual",
        ):
            self.assertIn(annulus_view.NAMES[k], self.html)

    def test_optimal_radius(self):
        for q in (1 / 64, self.data["budget"]["q"]["rk"], 2**18):
            H = self.data["budget"]["H"]["rk"]
            design = annulus_view.sensor_design({"q": {"rk": q}, "H": {"rk": H}})
            fraction, radius, risk = design[0]
            self.assertTrue(0 < fraction < 50)
            self.assertTrue(0 < risk < min(row[2] for row in design[1:]))
            if q < 1:
                # Independent expression in true radii, at the optimum
                # and three distinct area fractions.
                u = (q * q + 2 * float(annulus.L)) ** 0.5
                for j in (0, 20, 50, 80):
                    f, m, cap = map(float, design[j])
                    self.assertAlmostEqual(
                        m * m, q * q + 2 * float(annulus.L) * f / 100
                    )
                    a = H * math.log(m / q)
                    c = H * math.log(u / m)
                    b = 2 * H * (1 / q**2 - 1 / m**2)
                    d = 2 * H * (1 / m**2 - 1 / u**2)
                    direct = 2e-6 * H * (a + c) * (b + d) / (b * c - a * d)
                    self.assertAlmostEqual(cap / direct, 1.0, places=11)
                    if not j:
                        self.assertAlmostEqual(
                            float(radius) ** 2, 4 * (a + c) / (b + d)
                        )
        self.assertIn("半径変形の弾性エネルギー密度", self.html)

    def test_displayed_profiles_and_curl(self):
        series = json.loads(self.html.split("const rows=", 1)[1].split(";", 1)[0])
        for name, original in (
            ("gas", self.data["samples"]),
            ("liquid", self.data["receiver"]["liquid"]),
            ("solid", self.data["receiver"]["solid"]),
            ("inlet", [self.data["upstream"]]),
        ):
            display = [series[name]] if name == "inlet" else series[name]
            for row, values in zip(original, display, strict=True):
                for key, (shown, err) in values.items():
                    source = row["gradient"] if key == "curl" else row[key]
                    sign = -1 if key == "curl" else 1
                    for end in ("lo", "hi"):
                        self.assertLessEqual(
                            abs(Q(shown) - sign * Q(source[end], ONE)), Q(err)
                        )
        self.assertGreater(Q(series["gas"][0]["curl"][0]), 0)

    def test_reject_edits_before_rendering(self):
        changed = json.loads(annulus.encode(self.data))
        changed["estimate"]["alpha"]["error"] -= 1
        with self.assertRaises(ValueError):
            annulus_view.render(changed)
        changed["steps"] = "</script>"
        with self.assertRaises(ValueError):
            annulus_view.render(changed)

    def test_uncertain_inversion_is_flagged(self):
        self.assertNotIn("正の下限を確認できない", self.html)
        high = annulus.run(steps=32, mach=1e4)
        self.assertIn("正の下限を確認できない", annulus_view.render(high))
