"""Checks against analytic clocks, prescribed histories and paired bounds."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import pairwise

import numpy as np

from solvers import elastic_echo as echo
from solvers.impact_interval import I, precision


class EchoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.run80 = echo.solve(80)
        cls.on = cls.run80["active"]
        cls.off = cls.run80["passive"]

    def contains(self, pair, value):
        lo, hi = map(Q, pair)
        self.assertLessEqual(lo, Q(value))
        self.assertLessEqual(Q(value), hi)

    def test_unforced_clocks_and_heat(self):
        # Independent, high precision solution of both quadratics.
        with localcontext() as ctx:
            ctx.prec = 100

            def root(m, z):
                c = 1 + 2 * m
                return 4 * ((c * c + m * z / 2).sqrt() - c) / m if z > 0 else z / c

            def f(r):
                return 2 * r + max(D(0), min(r, D(1))) ** 2 / 8 + max(D(0), r - 1) / 4

            for j, row in enumerate(self.off["frames"]):
                t = D(j) / 80
                r = root(1, t)
                self.contains(row["front"], t - r)

                # Antiderivative in a, using da/dr=1/4.
                def loss(a):
                    return (
                        a**3 / 3 - 7 * a**2 / 12 + a / 4 - (1 + 2 * a).ln() / 8
                    ) / 64

                self.contains(row["heat"]["shock"], loss(2 + r / 4) - loss(D(2)))
                for name, x in zip(
                    ("left", "driver", "contact", "surface"),
                    map(D, ("-.5", "-.2", "0", ".5")),
                    strict=True,
                ):
                    b = (t + x - root(2, t + x)) / 2
                    self.contains(
                        row[name], x + max(0, (f(t - x) + b) / 16 - max(x, D(0)) / 8)
                    )
                self.contains(row["spent"], 0)
            self.contains(self.off["impact"], D(".5") + D(68).sqrt() - 8)

    def test_prescribed_sheet(self):
        # Known quadratic drive, independent bisection in mass time.
        with precision(256):
            c = echo._Column(100)
            for i in range(100):
                c.advance_signal(i)
                t = I(Q(i, 100), Q(i + 1, 100))
                c.boost.append(t**2 / 10)
            for m in (1, 2):
                for t in (Q(7, 10), Q(1)):
                    lo, hi = Q(0), Q(1)
                    for _ in range(120):
                        x = (lo + hi) / 2
                        f = 2 * x + x**2 / 8 + max(Q(0), x - Q(1, 5)) ** 3 / 30
                        if x + m * f < t:
                            lo = x
                        else:
                            hi = x
                    r = c.foot(m, t)
                    self.assertLessEqual(r.lo, hi)
                    self.assertGreaterEqual(r.hi, lo)
            # A label in the enclosed shock must allow both traces.
            s, _ = c.shock(Q(1))
            y, v, p = c.fields(Q(1), s.mid)
            self.assertLessEqual(y.lo, 2 * s.mid - Q(1, 2))
            self.assertEqual((v.lo, p.lo), (0, 0))
            self.assertGreater(p.hi, 0)
            self.assertGreater(v.hi, p.hi)
            for x in (-Q(1, 2), -Q(1, 5), Q(0), Q(1, 2), Q(1)):
                self.assertGreaterEqual(c.fields(Q(1), x)[1].lo, 0)

    def test_placements_heat_and_work(self):
        for case in self.on, self.off:
            self.contains(case["energyResidual"], 0)
            self.contains(case["normalResidual"], 0)
            self.contains(case["frames"][0]["driver"], "-.1796875")
            self.contains(case["frames"][0]["left"], "-.448046875")
            self.assertGreater(
                Q(case["curl"]["behind"][0]), Q(case["curl"]["ahead"][1])
            )
            self.assertGreater(Q(case["curl"]["ahead"][0]), Q(1, 8))
            for row in case["frames"]:
                labels = ("left", "driver", "contact", "surface")
                for x, y in pairwise(labels):
                    self.assertLess(Q(row[x][1]), Q(row[y][0]))
                gross = sum(echo.rays._interval(v) for v in row["heat"].values())
                net = gross - echo.rays._interval(row["spent"])
                self.assertLessEqual(net.lo, Q(row["thermal"][1]))
                self.assertGreaterEqual(net.hi, Q(row["thermal"][0]))
            for pair in case["frames"][-1]["heat"].values():
                self.assertGreater(Q(pair[0]), 0)
        for field in ("surface", "contact", "front"):
            for j in range(17):
                self.assertEqual(
                    self.on["frames"][j][field], self.off["frames"][j][field]
                )
            self.assertGreater(
                Q(self.on["frames"][-1][field][0]), Q(self.off["frames"][-1][field][1])
            )
        self.assertLess(Q(self.on["impact"][1]), Q(self.off["impact"][0]))

    def test_refinement_and_no_false_sign(self):
        self.contains(echo.solve(30)["change"]["heat"]["shock"], 0)
        fine = echo.solve(160)
        for name, box in fine["change"]["heat"].items():
            a, b = map(Q, self.run80["change"]["heat"][name])
            c, d = map(Q, box)
            self.assertLessEqual(max(a, c), min(b, d))
            if name in ("shock", "drag", "slip"):
                self.assertGreater(min(a, c), 0)
            else:
                self.assertLess(max(b, d), 0)
        self.assertLess(Q(fine["change"]["thermal"][1]), 0)

    def test_grid_history_to_motion_bound(self):
        # Recompute with exact rationals using only the serialized report.
        for case in self.on, self.off:
            bounds = case["reconstruction"]
            rows = case["frames"]
            width = Q(0)
            changes = {name: Q(0) for name in echo.rays.CHANNELS + ("shock",)}
            for left, right in pairwise(rows):
                lo, hi = map(Q, right["thermalSlab"])
                for endpoint in (left, right):
                    center = sum(map(Q, endpoint["thermal"])) / 2
                    width = max(width, center - lo, hi - center)
                    for k, value in changes.items():
                        q = sum(map(Q, endpoint["heat"][k])) / 2
                        changes[k] = max(
                            value,
                            Q(right["heat"][k][1]) - q,
                            q - Q(left["heat"][k][0]),
                        )
            self.assertLessEqual(width, Q(bounds["thermal"]))
            self.assertLessEqual(width * Q(case["gain"]) / 32, Q(bounds["axial"]))
            self.assertLessEqual(width / 3, Q(bounds["front"]))
            self.assertLessEqual(width * Q(7, 100), Q(bounds["shock"]))
            self.assertLessEqual(width / 20, Q(bounds["power"]))
            for k, value in changes.items():
                self.assertLessEqual(value, Q(bounds["interpolatedHeat"][k]))

    def test_disabled_controls(self):
        both = echo.solve(30, gain="0")
        self.assertEqual(both["active"], both["passive"])
        for box in both["change"]["heat"].values():
            self.contains(box, 0)
        fixed = echo.solve(50, beta="0", gain="2/3")
        for name in echo.rays.CHANNELS:
            self.contains(fixed["change"]["heat"][name], 0)
            self.assertEqual(
                fixed["active"]["frames"][-1]["heat"][name],
                fixed["passive"]["frames"][-1]["heat"][name],
            )

    def test_gain_certificate_resolves_coarse_shock(self):
        coarse = echo.solve(30)
        self.contains(coarse["change"]["heat"]["shock"], 0)
        cert = coarse["shockCertificate"]
        self.assertGreater(Q(cert["terminalHeat"][0]), Q("4.02e-9"))
        self.assertEqual((cert["onset"], cert["labelAtOnset"]), ("121/200", "81/200"))
        self.assertEqual(cert["checkedNodes"], 31)
        for name, expected in (("onset", None), ("terminalHeat", ["0", "0"])):
            self.assertEqual(
                echo.solve(10, gain="0")["shockCertificate"][name], expected
            )

    def test_after_impact_and_exact_interface_onset(self):
        for spec, arrival, onset in (
            ("3,3", Q(2, 3), Q(4, 5)),
            ("5/2,5/2", Q(7, 10), Q(7, 10)),
        ):
            data = echo.solve(50, wave=spec)
            self.assertEqual(Q(data["shockCertificate"]["onset"]), onset)
            for case in ("active", "passive"):
                self.contains(data[case]["impact"], arrival)
            self.assertEqual(data["active"]["impact"], data["passive"]["impact"])
            for j in range(int(50 * onset) + 1):
                self.contains(
                    data["active"]["frames"][j]["front"],
                    Q(j, 50) * Q(spec.split(",")[0]) / (1 + Q(spec.split(",")[0])),
                )
            self.assertGreater(Q(data["shockCertificate"]["terminalHeat"][0]), 0)

    def test_onset_table_and_control_integral(self):
        # Theorem 39 and Table 18. Keep the raw observation even
        # when its sign is determined by the independent inequality.
        for spec, expected, lower in (
            ("2,9/4", "121/200", "4.02e-9"),
            ("5/2,5/2", "7/10", "1.38e-9"),
            ("3,2,3,2", "37/50", "1.62e-9"),
            ("3,3", "4/5", "0.25e-9"),
        ):
            with self.subTest(wave=spec):
                run = echo.solve(30, wave=spec)
                raw = run["change"]["heat"]["shock"]
                self.contains(raw, 0)
                table = run["shockCertificate"]
                self.assertEqual(table["onset"], expected)
                self.assertEqual(Q(table["labelAtOnset"]), Q(expected) - Q(1, 5))
                a, b = map(Q, table["terminalHeat"])
                self.assertGreaterEqual(a, Q(lower))
                self.assertGreaterEqual(a, Q(raw[0]))
                self.assertLessEqual(b, Q(raw[1]))
                self.assertLessEqual(a, b)

    def test_signed_source_at_both_ends(self):
        # Nonnegative rate multiplication is not valid for a rate
        # difference. Check both sign choices, including straddling zero.
        scale = echo.rays.S
        tube = np.array(
            [[[-scale // 2], [scale // 4]], [[scale // 2], [scale]]], dtype=np.int64
        )
        for lo, hi in ((-5, 3), (-5, -3), (0, 3)):
            dk = I(Q(lo, 2048), Q(hi, 2048))
            source = echo._source(tube, dk)
            for rate in (dk.lo, dk.hi):
                for x in tube[:, 0, 0]:
                    for y in tube[:, 1, 0]:
                        z = rate * echo.SCALE * int(y - x) * scale
                        for i, value in enumerate((z, -z)):
                            self.assertLessEqual(int(source[0, i, 0]), value)
                            self.assertGreaterEqual(int(source[1, i, 0]), value)

    def test_command_line_wave(self):
        data = json.loads(
            subprocess.check_output(
                [
                    sys.executable,
                    "-B",
                    "-Werror",
                    "-m",
                    "solvers.elastic_echo",
                    "--cells",
                    "30",
                    "--wave",
                    "3,2,3,2",
                    "--gain",
                    "1/2",
                    "--beta",
                    "1/3",
                ]
            )
        )
        self.assertEqual(data["wave"], ["3", "2", "3", "2"])
        self.assertEqual(data["shockCertificate"]["onset"], "37/50")
        self.assertEqual(data["active"]["gain"], "1/2")
        self.assertEqual(data["beta"], "1/3")

    def test_nonmonotone_input(self):
        # The first knot is in the interior of a transport cell.
        wave = "3,2,3,2"
        w = echo._Wave(wave)
        self.assertEqual(w.base(I(Q(3, 10), Q(2, 5))), I(2, Q(11, 5)))
        self.assertEqual(w.base(I(-1, 2)), I(2, 3))
        self.assertEqual(w.primitive(-1), I(-3))
        self.assertEqual(w.primitive(2), I(Q(9, 2)))
        self.assertEqual(w.square(I(1)), I(Q(19, 3)))
        self.assertEqual(w.base(I(2)), I(2))
        for j in range(-1, 14):
            x = Q(j, 12)
            for n in (0, 1, 2):
                s = x + n * w.primitive(x) if n else w.primitive(x)
                r = w.inverse(n, s)
                self.assertLessEqual(r.lo, x)
                self.assertGreaterEqual(r.hi, x)
        run = echo.solve(50, wave=wave)
        self.assertEqual(run["shockCertificate"]["onset"], "37/50")
        for side in ("active", "passive"):
            self.contains(run[side]["normalResidual"], 0)
            self.contains(run[side]["energyResidual"], 0)
        for bad in ("3", "3,1.9", "2,3,4", "3,,2", "3/0,2", "2,inf"):
            with self.assertRaises(ValueError):
                echo.solve(10, wave=bad)

    def test_invalid_inputs_and_future_history(self):
        for kw in (
            {"cells": 39},
            {"cells": True},
            {"cells": 2050},
            {"gain": "1.01"},
            {"beta": "-1/4"},
        ):
            with self.assertRaises(ValueError):
                echo.solve(**kw)
        c = echo._Column(80)
        with self.assertRaises(ArithmeticError):
            c.foot(1, Q(1))
        with self.assertRaises(ArithmeticError):
            c._drive_at(I(Q(1, 8)))
        with self.assertRaises(ValueError):
            c.fields(Q(1), Q(2))
