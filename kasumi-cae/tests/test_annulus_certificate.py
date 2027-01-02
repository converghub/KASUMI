"""Independent checks on the Mach-two annular field and sensor replay."""

import json
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q

from solvers.annulus_certificate import POLY, field_bounds, log_ratio, report
from solvers.field_certificate import read_polynomial

RECORDS = POLY.parents[1] / "records/free_result"


class AnnulusCertificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (RECORDS / "annulus.json").read_bytes()
        cls.source = POLY.read_bytes()
        cls.polys = [
            read_polynomial(cls.source.decode(), k, 16)
            for k in ("xl", "xu", "sl", "su")
        ]

    def test_replay(self):
        result = report(self.raw, self.source)
        expected = json.loads((RECORDS / "annulus_certificate.json").read_bytes())
        self.assertEqual(result, expected)
        self.assertEqual(result["absoluteErrorUnit"], "1e-16")
        self.assertEqual(result["overlappingIntervals"], 33 * 6 + 4 + 5 + 6)
        self.assertLess(result["wall"]["b"], 161_000)
        self.assertLess(result["wall"]["q"], 251_000)
        self.assertLess(max(result["sampleMax"].values()), 3_547_000)
        self.assertEqual(result["heat"]["shock"], 0)
        self.assertEqual(result["heat"]["slip"], 0)
        self.assertLess(result["heatSum"], 113_000)
        self.assertLess(max(result["probeCenters"].values()), 7_072_000)
        bound = result["inverseKnownGeometry"]
        self.assertEqual(bound["sleeve"], 8_750_010_000)
        self.assertLess(bound["fiveHeatSum"], 12_890_000_000)
        self.assertEqual(bound["fiveHeatSum"], bound["radialHeatSum"] + bound["sleeve"])

    def test_width_and_traces(self):
        for factor, lo, hi in ((2, *self.polys[:2]), (8, *self.polys[2:])):
            width = [y - x for x, y in zip(lo, hi, strict=True)]
            self.assertEqual(
                width, [Q(factor * n, 10**12) for n in (1, 4, 6, 4, 1)] + [0] * 12
            )
        front = field_bounds(self.polys, Q(0))
        # The marker on the shock is a M t^6, with a=1/8 and M=2.
        t = Q(5, 4)
        marker = t**6 / 4
        exact = {
            "r": t**2 / 8,
            "rho": 2 * t**2,
            "pressure": 5 * t**4 / 2,
            "u": 5 * t / 4,
            "axial": (marker + marker**2 / 2) / 8,
            "gradient": -3 * t**4 * (1 + marker) / 16,
        }
        for key, v in exact.items():
            self.assertLess(front[key][0], v)
            self.assertGreater(front[key][1], v)
        self.assertEqual(field_bounds(self.polys, Q(1))["axial"], (0, 0))

    def test_log_remainder(self):
        with localcontext() as ctx:
            ctx.prec = 90
            for z in (Q(1), Q(7, 5), Q(2), Q(3)):
                value = Q((Decimal(z.numerator) / z.denominator).ln())
                self.assertLessEqual(log_ratio(z, False), value)
                self.assertLessEqual(value, log_ratio(z, True))
        for z in (Q(7, 8), Q(31, 10)):
            with self.assertRaises(ValueError):
                log_ratio(z, True)

    def test_reject_inconsistent_inputs(self):
        for path in (
            ("samples", 16, "gradient"),
            ("budget", "wallP"),
            ("budget", "drag"),
            ("probes", "Tm"),
        ):
            record = json.loads(self.raw)
            item = record
            for k in path:
                item = item[k]
            item.update(lo=0, hi=0, rk=0.0, error=0)
            with (
                self.subTest(path=path),
                self.assertRaisesRegex(ValueError, "disjoint"),
            ):
                report(json.dumps(record).encode(), self.source)
        record = json.loads(self.raw)
        record["time"] = 1
        with self.assertRaisesRegex(ValueError, "Mach-two"):
            report(json.dumps(record).encode(), self.source)
        with self.assertRaises(ValueError):
            report(self.raw, self.source.replace(b"*u^16", b"*u^15", 1))

    def test_tap_center_is_an_observation(self):
        record = json.loads(self.raw)
        tap = record["probes"]["gamma"]
        # An internally consistent error ceiling need not put a measurement
        # within the prescribed common tolerance of the exact solution.
        tap["rk"] += 2**-19
        tap["error"] += 2 ** (112 - 19)
        with self.assertRaisesRegex(ValueError, "inverse theorem"):
            report(json.dumps(record).encode(), self.source)
