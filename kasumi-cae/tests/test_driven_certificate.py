"""Checks for the rational bridge between box_two and the saved CAE record."""

import json
import unittest
from fractions import Fraction as Q

from solvers.driven_certificate import POLY, coefficients, field_bounds, report

RECORDS = POLY.parents[1] / "records/free_result"


class Certificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (RECORDS / "driven.json").read_bytes()
        cls.lean = POLY.read_bytes()
        cls.text = cls.lean.decode()
        cls.expected = json.loads((RECORDS / "driven_certificate.json").read_bytes())

    def test_replay_and_bounds(self):
        result = report(self.raw, self.lean)
        self.assertEqual(result, self.expected)
        self.assertEqual(result["overlappingIntervals"], 33 * 6 + 2 + 5)
        self.assertEqual(result["absoluteErrorUnit"], "1e-16")
        self.assertLess(result["wall"]["b"], 8_001_000)
        self.assertLess(result["wall"]["wallP"], 16_110_000)
        self.assertLess(max(result["sampleMax"].values()), 16_110_000)
        self.assertEqual(result["heat"]["shock"], 0)
        self.assertLess(result["heatSum"], 4_303_000)
        self.assertEqual(result["heatWindow"], [0.5, 1])

    def test_exact_front_and_barrier_widths(self):
        polys = [coefficients(self.text, k) for k in ("xl", "xu", "sl", "su")]
        for lo, hi in (polys[:2], polys[2:]):
            coeff = [b - a for a, b in zip(lo, hi, strict=True)]
            self.assertEqual(coeff, [Q(n, 10**10) for n in (2, 6, 6, 2)] + [0] * 16)
        bounds = field_bounds(polys, Q(0))
        front = {
            "x": Q(1, 8),
            "rho": 2,
            "pressure": Q(5, 2),
            "u": Q(5, 4),
            "transverse": Q(3, 8),
            "curl": Q(-5, 2),
        }
        for key, target in front.items():
            self.assertLess(bounds[key][0], target)
            self.assertGreater(bounds[key][1], target)
        self.assertEqual(field_bounds(polys, Q(1))["transverse"], (0, 0))

    def test_definition_format(self):
        for replacement in ("*u^2 +", "*u +", "*u^1 -", "*u^1 + 0 +"):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                coefficients(self.text.replace("*u^1 +", replacement, 1), "xl")
        with self.assertRaises(ValueError):
            coefficients(self.text + self.text, "xl")
        with self.assertRaises(ValueError):
            coefficients(self.text.replace("def xu ", "def other "), "xu")

    def test_inconsistent_data(self):
        for path in (
            ("samples", 17, "curl"),
            ("budget", "b"),
            ("contactInterval", "budget", "damperB"),
        ):
            data = json.loads(self.raw)
            item = data
            for key in path:
                item = item[key]
            item.update(rk=0.0, lo=0, hi=0, error=0)
            with (
                self.subTest(path=path),
                self.assertRaisesRegex(ValueError, "disjoint"),
            ):
                report(json.dumps(data).encode(), self.lean)

        data = json.loads(self.raw)
        data["samples"][4]["x"]["error"] += 1
        with self.assertRaisesRegex(ValueError, "ceiling"):
            report(json.dumps(data).encode(), self.lean)
        data = json.loads(self.raw)
        data["contactInterval"]["start"] = 0.25
        with self.assertRaisesRegex(ValueError, "Mach-two"):
            report(json.dumps(data).encode(), self.lean)

    def test_nonmaximal_changes_still_break_replay(self):
        # Even if a numeric change leaves every published rounded maximum
        # unchanged, the two source digests tie this report to its inputs.
        data = json.loads(self.raw)
        data["samples"][0]["x"]["rk"] += 2**-55
        data["samples"][0]["x"]["error"] += 2**57
        altered = report(
            json.dumps(data, sort_keys=True, separators=(",", ":")).encode() + b"\n",
            self.lean,
        )
        self.assertEqual(altered["sampleMax"], self.expected["sampleMax"])
        self.assertNotEqual(altered["recordSha256"], self.expected["recordSha256"])
        changed = self.lean.replace(b"62499999949999/", b"62499999949998/", 1)
        other = report(self.raw, changed)
        self.assertNotEqual(
            other["polynomialsSha256"], self.expected["polynomialsSha256"]
        )
