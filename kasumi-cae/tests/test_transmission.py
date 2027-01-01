"""Independent decimal wave curves and exact checks of archived signs."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from solvers.impact_interval import I
from solvers.transmission import _solid_stretch, solve

ROOT = Path(__file__).resolve().parents[1]


def stretch(mu, p):
    """Use Newton on the original pressure, not the cleared polynomial."""
    x = 1 / p.sqrt()
    if mu:
        for _ in range(12):
            error = 1 / x**2 + 4 * mu / 3 * x * (1 - x**2) - p
            slope = -2 / x**3 + 4 * mu / 3 * (1 - 3 * x**2)
            x -= error / slope
    return x


def wave(rho, mu, a, b):
    # Use the pressure relation for speed and the unfactored stored energy.
    def stored(x):
        return 1 / x + mu * (x**2 - 1) ** 2 / 3

    x, y = stretch(mu, a), stretch(mu, b)
    speed = ((b - a) / (rho * (x - y))).sqrt()
    loss = (a + b) * (x - y) / 2 - (stored(y) - stored(x))
    return (b - a) / (rho * speed), speed, speed * loss


def mismatch(rho, mu, p, q):
    return wave(rho, 0, p, q)[0] + wave(2, mu, D(1), q)[0] - wave(rho, 0, D(1), p)[0]


def root(rho, mu, p):
    lo, hi = p, p * 2
    for _ in range(260):
        mid = (lo + hi) / 2
        if mismatch(rho, mu, p, mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


class TransmissionTests(unittest.TestCase):
    def contains(self, pair, value):
        lo, hi = map(D, pair)
        self.assertLessEqual(lo, value)
        self.assertLessEqual(value, hi)
        self.assertLess(hi - lo, D("1e-9"))

    def test_independent_wave_and_work(self):
        with localcontext() as ctx:
            ctx.prec = 110
            p, mu = D(4), D("0.5")
            report = solve()
            q = root(1, 0, p)
            r = root(2, mu, q)
            self.contains(report["q"], q)
            self.contains(report["r"], r)
            data = {
                "gas_reflected": wave(1, 0, p, q),
                "water_transmitted": wave(2, 0, D(1), q),
                "water_reflected": wave(2, 0, q, r),
                "solid_transmitted": wave(2, mu, D(1), r),
            }
            for name, (_, speed, rate) in data.items():
                self.contains(report["waves"][name]["speed"], speed)
                self.contains(report["waves"][name]["loss_rate"], rate)
            _, _, kg = data["gas_reflected"]
            uw, sw, kw = data["water_transmitted"]
            _, sr, kr = data["water_reflected"]
            us, _, ks = data["solid_transmitted"]
            tau = 1 / sw
            end = tau + 1 / sr
            self.contains(report["water_velocity"], uw)
            self.contains(report["solid_velocity"], us)
            self.contains(report["tau"], tau)
            self.contains(report["T"], end)
            self.contains(report["total_loss"], end * kg + tau * kw + (kr + ks) / sr)

    def test_published_signs_use_both_first_root_endpoints(self):
        with localcontext() as ctx:
            ctx.prec = 110
            for pressure in ("1.0001", "4", "9/4", "100"):
                with self.subTest(pressure=pressure):
                    report = solve(pressure)
                    p = Q(report["p"])
                    self.assertEqual(p, Q(pressure))
                    self.assertLess(p, Q(report["q"][0]))
                    self.assertLess(Q(report["q"][1]), Q(report["r"][0]))
                    for key, rho, mu, incoming in (
                        ("q", 1, 0, [D(p.numerator) / p.denominator]),
                        ("r", 2, D("0.5"), list(map(D, report["q"]))),
                    ):
                        signs = report["residuals"][key]
                        self.assertLess(Q(signs["lower"][1]), 0)
                        self.assertGreater(Q(signs["upper"][0]), 0)
                        for tin in incoming:
                            for side, arg in zip(
                                ("lower", "upper"), report[key], strict=True
                            ):
                                self.contains(
                                    signs[side], mismatch(rho, mu, tin, D(arg))
                                )

    def test_solid_pressure_rational_endpoints(self):
        def pressure(x):
            return 1 / x**2 + Q(2, 3) * x * (1 - x**2)

        for p in (Q(1), Q(17, 4), Q(101, 99), Q(101)):
            box = _solid_stretch(p)
            self.assertGreater(box.lo, 0)
            self.assertLessEqual(box.hi, 1)
            self.assertLessEqual(pressure(box.hi), p)
            self.assertLessEqual(p, pressure(box.lo))
            self.assertLessEqual(box.width, Q(1, 2**256))

    def test_cli_reproducible(self):
        result = subprocess.run(
            [sys.executable, "-B", "-W", "error", "-m", "solvers.transmission"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        with localcontext() as ctx:
            ctx.prec = 4
            self.assertEqual(json.loads(result.stdout), solve("8/2"))

    def test_small_contrasts_and_weak_fronts(self):
        for pressure in ("1e16", "1.0000000000000001"):
            report = solve(pressure)
            self.assertLess(Q(report["q"][1]), Q(report["r"][0]))
            for item in report["waves"].values():
                self.assertGreater(Q(item["loss_rate"][0]), 0)

    def test_fail_closed(self):
        for value in ("1", "0", "1/0", "NaN", 4.0):
            with self.assertRaises(ValueError):
                solve(value)
        # Simulate insufficient precision. No approximate zero may stand
        # in for a strict sign at either end of the bracket.
        with (
            patch("solvers.transmission._jump", return_value=I(0, 1)),
            self.assertRaises(ArithmeticError),
        ):
            solve("4")
