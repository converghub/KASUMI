"""Checks independent of the UI, including sub-ulp inverse constraints."""

import json
import math
import unittest
from fractions import Fraction as F
from itertools import product

import project as pr
from solvers.impact_core import I, working_bits
from solvers.impact_interval import precision
from solvers.impact_inverse import Cut, compress_cut
from solvers.impact_report import directed, results
from tests.test_impact import case, observed, params


class Readings(unittest.TestCase):
    def test_compression_equality_is_not_a_tolerance(self):
        # For the same calibrated shot, γ=3/2 gives 22/35 and 47/124
        # as contact speeds. Both exact pressure rises are rational.
        data = {
            "receiver": "density",
            "liquid_gamma": 4.0,
            "liquid_offset": 1.0,
            "density": 4.5,
            "sweep": 2.0,
            "observation": "manual",
            "gauge1": 6.6,
            "noise": 0.0,
        }
        r, _, e = observed(**data, gauge2=8.8125)
        self.assertEqual(e["feasibility"], "confirmed")
        self.assertEqual(e["both"]["gamma"], [I(F(3, 2))])
        cut = compress_cut(r.gas.source, r.liquid.source.a.load, F("6.6"))
        self.assertEqual(cut.compare(Cut(F(3, 2))), 0)
        self.assertEqual(cut.enclosure(), I(F(3, 2)))
        for y in (8.8124999999999, 8.8125000000001, math.nextafter(8.8125, 0.0)):
            _, report, _ = results(params(**data, gauge2=y))
            self.assertFalse(pr.summary(report)["passed"])
            rec = report["impact"]["recovery"]
            self.assertEqual(rec["feasibility"], "impossible")
            self.assertEqual(rec["both"]["gamma"], [])
        _, _, e = observed(**(data | {"noise": 1e-13, "gauge2": 8.8125000000001}))
        self.assertEqual(e["feasibility"], "confirmed")

    def test_forbidden_endpoints(self):
        base = {"receiver": "density", "observation": "manual", "noise": 0.0}
        # γ=1, or γ=G=3 when p=0 (which would require p+p∞=0).
        for extra in (
            {
                "liquid_gamma": 4.0,
                "liquid_offset": 1.5,
                "density": 1.6,
                "sweep": 3.0,
                "gauge1": 5.0,
                "gauge2": 8.25,
            },
            {
                "pressure": 0.0,
                "offset": 1.0,
                "liquid_offset": 3.5,
                "density": 4.0,
                "gauge1": 6.0,
                "gauge2": 7.0,
            },
        ):
            rec = observed(**base, **extra)[2]
            self.assertEqual(rec["single"]["gamma"], [])
            self.assertEqual(rec["feasibility"], "impossible")

    def test_exact_radical_order(self):
        a = Cut(F(1), F(2))
        b = Cut(F(2), F(1, 6))
        self.assertGreater(a.compare(b), 0)
        self.assertLess(b.compare(a), 0)
        for i in range(1, 5):
            for j in range(5):
                self.assertEqual(Cut(F(i), F(j * j)).compare(Cut(F(i + j))), 0)
        close = Cut(F(1) + F(1, 2**500), F(2))
        self.assertLess(a.compare(close), 0)
        self.assertEqual(a.compare(a), 0)

    def test_manual_continuous_release(self):
        rec = observed(
            ratio=0.5,
            sweep=2.0,
            offset=1.0,
            noise=0.0,
            observation="manual",
            gauge1=2.2160576666345566,
            gauge2=4.0,
        )[2]
        self.assertEqual(rec["feasibility"], "confirmed")
        self.assertEqual(len(rec["both"]["gamma"]), 1)
        self.assertGreater(rec["both"]["gamma"][0].lo, 2)

    def test_reflection_sides_one_ulp_apart(self):
        for speed, branch in [
            (math.nextafter(4.0, 0.0), -1),
            (4.0, 0),
            (math.nextafter(4.0, math.inf), 1),
        ]:
            r = case(
                receiver="density",
                density=16.0,
                liquid_gamma=2.4,
                plate="fixed",
                solid_speed=speed,
                solid_density=4.0,
            )[0]
            self.assertEqual(
                r.gas.pressure.mid if not branch else float(r.gas.pressure.mid), 8
            )
            self.assertEqual(r.liquid.mode, branch)
            if branch == 0:
                self.assertEqual(r.liquid.pressure, I(8))
                self.assertEqual(r.gas.speed, I(F(1, 2)))

    def test_guard_precision_and_reproducibility(self):
        p = params(
            receiver="blind",
            gamma=2.0,
            alternative=math.nextafter(2.0, math.inf),
            jump=1e-6,
            offset=1e6,
            noise=0.0,
        )
        r, report, exact = results(p)
        self.assertGreater(r.bits, 132)
        self.assertEqual(exact["interval_bits"], working_bits(r.bits))
        self.assertGreater(F(exact["recovery"]["pair"]["gap"][0]), 0)
        self.assertTrue(pr.summary(report)["passed"])
        p = params(1)
        with precision(80):
            low = results(p)
        with precision(1024):
            high = results(p)
        self.assertEqual(low, high)


class Exports(unittest.TestCase):
    def test_directed_numbers(self):
        for x in [
            F(0),
            F(1, 10),
            F(1, 3),
            F(1, 10**330),
            F(1, 3 * 10**323),
            F.from_float(0.9),
            F(7**63, 3),
            F.from_float(0.1),
        ]:
            for v in [x, -x]:
                l, u = directed(v, False), directed(v, True)
                self.assertLessEqual(max(F(l), F(str(l))), v)
                self.assertGreaterEqual(min(F(u), F(str(u))), v)

    def test_reports_cover_saved_values(self):
        for p in [
            params(),
            params(1),
            params(2),
            params(3),
            params(jump=1e-6, bands=10**6),
            params(
                jump=1e-6,
                bands=10**6,
                nu=100.0,
                shear=100.0,
                slip=100.0,
                rate=100.0,
                damping=100.0,
                drift=0.0001,
                steps=10**6,
            ),
        ]:
            _, report, exact = results(p)
            text = json.dumps(report, allow_nan=False)
            for decoded in [json.loads(text), json.loads(text, parse_float=F)]:
                m = {k: F(v) for k, _, _, v in decoded["metrics"]}
                for name, bound in [
                    ("measured", "error_cap"),
                    ("corrected", "minimax_radius"),
                ]:
                    for v in map(F, exact["budget"]["total"]):
                        error = m[name] - v
                        self.assertLessEqual(abs(error), m[bound])
                        if name == "measured":
                            self.assertLessEqual(m["error_lower"], error)
                            self.assertLessEqual(error, m["error_upper"])
                for key in ("prior", "single", "both"):
                    for v in map(F, exact["recovery"][key]["hull"]):
                        self.assertLessEqual(
                            abs(m[key + "_center"] - v), m[key + "_radius"]
                        )
                for key in ["error_cap", "minimax_radius"]:
                    self.assertGreaterEqual(m[key], F(exact["budget"][key][1]))

    def test_outward_payload(self):
        for p in (params(1), params(2, sensor_noise=0.003)):
            _, report, exact = results(p)
            d = json.dumps(report["impact"], allow_nan=False)
            for v, name in product(
                [json.loads(d), json.loads(d, parse_float=F)], ("state", "budget")
            ):
                for key, (lo, hi) in exact[name].items():
                    a, b = v[name][key]
                    self.assertLessEqual(F(a), F(lo))
                    self.assertGreaterEqual(F(b), F(hi))

    def test_overflow_is_diagnostic(self):
        with self.assertRaisesRegex(ValueError, "範囲"):
            results(params(pressure=1e-320))
