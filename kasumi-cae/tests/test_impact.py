"""Independent examples and saved-case regressions for coupled impact."""

import json
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import product
from math import exp
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import project as pr
from solvers.impact_core import I, evaluate
from solvers.impact_fields import frames, mid, samples
from solvers.impact_interval import precision
from solvers.impact_inverse import calibrated_heat, filter_gauge, supplement
from solvers.impact_report import results


def params(preset=0, **overrides):
    return pr.checked("impact", pr.select("impact", preset) | overrides)


def case(preset=0, **overrides):
    return evaluate(params(preset, **overrides))


def observed(preset=0, **overrides):
    return evaluate(params(preset, **overrides), supplement)


class Impact(unittest.TestCase):
    def encloses(self, interval, x):
        self.assertLessEqual(interval.lo, F(x))
        self.assertGreaterEqual(interval.hi, F(x))

    def test_hand_calculation(self):
        r, q, _ = case()
        self.assertEqual(
            (r.gas.source.s, r.gas.speed, r.arrival, r.J),
            (I(2), I(1), I(F(1, 2)), I(F(1, 2))),
        )
        self.assertEqual(r.gas.source.a.cv, I(F(1, 2)))
        self.assertEqual(r.gas.source.a.q, I(F(5, 2)))
        self.assertEqual(r.gas.post.temp, I(F(5, 2)))
        self.assertEqual(q["shock"], I(4))
        self.assertEqual(q["incident"], I(2))
        self.assertEqual(q["transmitted"], I(2))
        self.assertEqual(q["bias_start"], I(F(1, 24)))
        self.assertEqual(q["fan_deficit"], I(0))
        with localcontext() as context:
            context.prec = 110
            tail = D("0.4") / D("2.5").sqrt()
            span = 1 + tail
            self.encloses(r.finish, span - D(".5"))
            self.encloses(q["drag"], D("2.25") * (1 - (-2 * span).exp()))
            self.encloses(q["viscous"], D(".45") * span)
            self.encloses(q["solid"], D(".2") * (D(".5") + 2 * tail) * span)
            self.encloses(q["slip"], D(".3") * span)
            self.encloses(q["work"], 8 + 4 * tail)
            # Direct endpoint integration per stream: the gas gains
            # length 1+finish at density of internal energy 15 and
            # loses a unit at 6. The liquid halves its length (5/2−1).
            finish = D(".5") + tail
            gas = (1 + finish) * 15 - 6
            water = D("2.5") - 1
            steel = tail + D(".05") * (D(".5") + 2 * tail) * span
            self.encloses(q["storage"], 4 * (gas + water + steel))
            # Inflow 60*span, reversible 8+4*tail, two shocks 2+2.
            self.encloses(q["storage"] - q["solid"], 60 * span + 8 + 4 * tail + 4)
            # Independently advance the stopped scalar, no logarithms.
            z, w = D("1.5"), D("1.5")
            h = span / 64
            for _ in range(64):
                w = w / (1 + h)
                z = (z + z * h * (h / (1 + h))) / (1 + h)
            self.encloses(q["time"], D("2.25") * (-2 * span).exp() - w * w)
            self.encloses(q["iteration"], w * w - z * z)
            self.encloses(q["stopped_drag"], D("2.25") - z * z)

    def test_nine_interactions_and_exact_terminal_return(self):
        for (g, k), (l, m) in product([(-1, 0.4), (0, 1.0), (1, 1.6)], repeat=2):
            with self.subTest(k=k, m=m):
                r, q, _ = case(ratio=k, solid_ratio=m, fraction=1.0)
                self.assertEqual((r.gas.mode, r.liquid.mode), (g, l))
                self.assertEqual(r.finish, r.back)
                self.assertGreater(r.J.lo, 0)
                for wave in [r.gas, r.liquid]:
                    jump = wave.pressure - wave.source.d
                    self.encloses(wave.post.curve(jump) + wave.speed - wave.source.v, 0)
                    if wave.mode == -1:
                        self.assertLess(wave.thermal_rate.hi, 0)
                        self.assertGreater(wave.tip.lo, wave.rear.hi)
                    self.assertEqual(wave.irreversible.lo > 0, wave.mode > 0)
                self.assertEqual(q["fan_deficit"].lo > 0, l < 0)
                self.encloses(q["slip"] / q["viscous"], F(2, 3))
                for k in ("closure", "endpoint_defect", "defect_eight"):
                    self.assertLess(q[k].hi, F(1, 10**30))
                self.assertGreaterEqual(q["error"].lo, q["error_lower"].hi)
                self.assertLessEqual(q["error"].hi, q["error_upper"].lo)

    def test_flow_mach_and_vorticity_independent(self):
        a = results(params(drive="mach", mach=0, curl=0))
        b = results(params(drive="mach", mach=800, curl=-17))
        self.assertEqual(a[2]["budget"], b[2]["budget"])
        self.assertEqual(b[2]["state"]["shock_mach"], ["2", "2"])
        self.assertEqual(b[2]["state"]["curl_post"], ["-34", "-34"])
        self.assertEqual(a[2]["state"]["curl_post"], ["0", "0"])

    def test_closed_form_blind_crossing_and_two_candidates(self):
        r, q, e = observed(1)
        pair = e["pair"]
        self.assertTrue(pair["guaranteed"])
        self.assertEqual(
            (pair["cv"], pair["q"], pair["offset"]),
            (I(F(5, 12)), I(F(7, 3)), I(F(1, 4))),
        )
        self.assertLess(r.gas.pressure.hi, F(1, 2))
        self.assertLess(
            r.liquid.source.a.rho.hi, F(1, 4) * 10 / r.liquid.source.a.K(I(2)).hi
        )
        with localcontext() as context:
            context.prec = 110

            # ρ′=5/4 for both. Use elementary nested square roots for
            # the two exponents 1/4 and 3/8, independently of real_power.
            def gap(x):
                a = ((D("3.5") + x) / D("5.5")).sqrt().sqrt()
                b = ((D("1.25") + x) / D("3.25")).sqrt().sqrt().sqrt() ** 3
                return (
                    2 * (D(11) / D("1.25")).sqrt() * (1 - a)
                    - 2 * (D(13) / D("1.25")).sqrt() * (1 - b) / 3
                )

            lo, hi = D(0), D(".5")
            for _ in range(240):
                x = (lo + hi) / 2
                if gap(x) < 0:
                    lo = x
                else:
                    hi = x
            self.encloses(r.gas.pressure, (lo + hi) / 2)
            self.encloses(q["incident"], D(10).sqrt() / 10)
        self.assertEqual(len(e["single"]["gamma"]), 2)
        self.assertEqual(len(e["both"]["gamma"]), 1)
        self.encloses(e["single"]["gamma"][0], 2)
        self.encloses(e["single"]["gamma"][1], 4)
        self.encloses(e["both"]["gamma"][0], 2)
        self.assertLess(e["both"]["gamma"][0].hi, 3)
        self.assertLess(700 * e["both"]["radius"].hi, e["single"]["radius"].lo)
        _, _, d = observed(1, noise=0.00031)
        self.assertFalse(d["pair"]["guaranteed"])

    def test_calibration_and_uninformative_match(self):
        r, q, e = observed(noise=0.0)
        self.assertEqual(e["single"], e["prior"])
        self.assertLess(e["both"]["radius"].hi, F(1, 10**10))
        self.assertEqual(calibrated_heat(r.gas.source, F(2)) * 2, q["incident"])
        _, _, d = observed(2, pressure=0, liquid_offset=0.1)
        self.assertTrue(d["both"]["heats"])
        _, _, empty = observed(observation="manual", gauge1=0.0, noise=0.0)
        self.assertEqual(empty["single"], {"gamma": [], "heats": []})
        self.assertNotIn("radius", empty["both"])

    def test_filter_never_discards_independent_forward_records(self):
        for k in (0.15, 0.48, 1.0, 2.0):
            gas = case(1, receiver="ratio", ratio=k)[0].gas.source
            load = case(1, receiver="ratio", ratio=k)[0].liquid.source.a.load
            with precision(240):
                for v in [F(1001, 1000), F(3, 2), F(23, 8), F(7, 2), gas.G.lo]:
                    s = type(gas)(gas.material(I(v)), gas.d)
                    x = s.star(load, 130)
                    # A reading at the extreme edge of the noise budget.
                    eps = I(F(1, 1000))
                    out = filter_gauge(gas, load, [I(1, gas.G.hi)], x + eps, eps)
                    self.assertTrue(any(a.lo <= v <= a.hi for a in out), (k, v, out))
                    self.assertLessEqual(len(out), 2)

    def test_registration_contract(self):
        _, q, _ = case()
        _, z, _ = case(front_start=0.0, front_end=0.25)
        for k in ("correction", "minimax_radius", "attained_lower", "attained_upper"):
            self.assertEqual(q[k], z[k])
        self.encloses(q["attained_upper"] - q["correction"] - q["minimax_radius"], 0)
        self.encloses(q["attained_lower"] - q["correction"] + q["minimax_radius"], 0)
        for i in range(4):
            r, q, _ = case(i)
            self.assertLessEqual(q["recovered"].lo, q["total"].lo)
            self.assertLessEqual(q["total"].hi, q["recovered"].hi)
            self.assertLess(q["minimax_radius"].hi, q["error_cap"].lo)
            # The extremizer is displaced from the half-width when
            # the front changes density.
            a, b = mid(r.gas.post.rho), mid(r.gas.source.a.rho)
            left = b**0.5 / (a**0.5 + b**0.5)
            worst = case(i, front_start=left, front_end=0.0)[1]
            self.assertAlmostEqual(mid(worst["error"]), mid(q["attained_lower"]))
            self.assertLess(q["bias_start"].hi, q["peak_start"].lo)

    def test_scalar_refinement_and_shift_signs(self):
        for i in [0, 2]:
            q = case(i, steps=4, bands=4)[1]
            fine = case(i, steps=8, bands=8)[1]
            self.encloses(q["space"] - 2 * fine["space"], 0)
            self.encloses(q["error_cap"] - 2 * fine["error_cap"], 0)
            self.assertLess(q["time"].hi, 0)
            self.assertLess(q["iteration"].hi, 0)
        self.assertGreater(case(front_start=1.0)[1]["space"].lo, 0)
        self.assertLess(case(front_end=0.0)[1]["space"].hi, 0)
        self.assertEqual(case(front_start=0.0, front_end=1.0)[1]["space"], I(0))

    def test_weak_jump_long_decay_and_strict_gate(self):
        _, q, _ = case(jump=0.000001, offset=600000.0, gamma=1.012)
        self.assertGreater(q["shock"].lo, 0)
        r, q, _ = case(pressure=0.0001, jump=0.00002, depth=100.0, steps=10**6)
        self.assertGreater(r.span.lo, 2200)
        self.assertGreater(q["time_log_gap"].lo, 0)
        self.assertGreater(q["stop_log_gap"].lo, 0)
        self.assertLessEqual(q["time"].hi, 0)
        self.assertLessEqual(q["iteration"].hi, 0)
        self.assertLess(q["defect_eight"].hi, F(1, 10**22))
        with self.assertRaisesRegex(ValueError, "変形勾配"):
            case(plate="fixed", solid_density=4.0, solid_speed=1.0)
        with self.assertRaises(ValueError):
            params(pressure=0.0)
        with self.assertRaises(ValueError):
            params(receiver="blind")
        with self.assertRaises(ValueError):
            params(1, alternative=2.0)
        with self.assertRaises(ValueError):
            params(steps=1.5)

    def test_sampled_fan_sheet_and_solid(self):
        p = params(2)
        r, _, _ = case(2)
        times = frames(r)
        self.assertEqual(times[8][1], 0)
        self.assertEqual(times[16][1], mid(r.arrival))
        self.assertEqual(times[-1][1], mid(r.finish))
        with np.errstate(all="raise"):
            fields = samples(p, r, mid(r.finish), True)
        for k in fields.keys() - {"x", "y", "z"}:
            np.testing.assert_array_equal(fields[k][0], fields[k][1])
        liquid = fields["material"] == 2
        drift = p["drift"] * exp(-mid(r.span))
        self.assertTrue(liquid.any())
        gap = fields["uz"] - fields["uz_minus"]
        np.testing.assert_allclose(gap[liquid], 2 * drift)
        np.testing.assert_array_equal(gap[~liquid], 0)
        self.assertTrue(np.any(fields["viscous"][liquid] == 0))
        self.assertTrue(np.all(fields["drag"][liquid] > 0))
        solid = fields["material"] == 3
        np.testing.assert_allclose(fields["strain"][solid], p["rate"] * mid(r.span))
        self.assertAlmostEqual(fields["compression"][solid].min(), mid(r.J))


class ImpactRecords(unittest.TestCase):
    def test_all_presets_and_inconsistent_manual_readings(self):
        for preset in range(len(pr.SPECS["impact"]["presets"])):
            with self.subTest(preset=preset):
                r, report, exact = results(params(preset))
                self.assertTrue(pr.summary(report)["passed"])
                self.assertEqual(len(report["frames"]), 25)
                self.assertGreater(r.J.lo, 0)
                for k, v in exact["budget"].items():
                    l, r = map(F, v)
                    a, b = map(F, report["impact"]["budget"][k])
                    self.assertTrue(a <= l <= r <= b, (k, a, l, r, b))
        _, report, _ = results(params(observation="manual", noise=0.0, gauge2=0.0))
        self.assertFalse(pr.summary(report)["passed"])
        self.assertEqual(report["impact"]["recovery"]["both"]["gamma"], [])

    def test_replay_checks_more_than_hashes(self):
        root = Path(self.enterContext(TemporaryDirectory())) / "experiment"
        pr.create(root, "impact", params())
        report = pr.execute(root, lambda *_: None)
        self.assertTrue(pr.verify(root)["impact"])
        self.assertTrue(report["quality"]["passed"])
        self.assertIn("法線", report["fields"][0][1])

        def change(name, mutate):
            with self.subTest(file=name):
                path = root / name
                original = path.read_bytes()
                receipt = pr.load(root / "receipt.json")
                mutate(path)
                changed = pr.load(root / "receipt.json")
                changed["files"][name] = pr.digest(path)
                pr.store(root / "receipt.json", changed)
                with self.assertRaisesRegex(ValueError, "再計算"):
                    pr.verify(root)
                path.write_bytes(original)
                pr.store(root / "receipt.json", receipt)

        def switch(path):
            j = pr.load(path)
            j["impact"]["recovery"]["both"]["radius"] = [0, 0]
            pr.store(path, j)

        def edit_frame(path):
            with np.load(path, allow_pickle=False) as z:
                d = dict(z)
            d["temperature"][0, 0, 0] += 0.1
            np.savez(path, **d)

        change("report.json", switch)
        change("impact-intervals.json", lambda p: p.write_text(json.dumps({})))
        change("metrics.csv", lambda p: p.write_text("changed"))
        change("impact.vtk", lambda p: p.write_bytes(b"x"))
        change("frame-008.npz", edit_frame)
        change("fields.npz", edit_frame)
        self.assertTrue(pr.verify(root)["passed"])
