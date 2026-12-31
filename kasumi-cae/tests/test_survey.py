"""Independent stopped trajectories, moment integrals and inverse boxes."""

import csv
import io
import json
import math
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import project as pr
from solvers import survey_archive as archive
from solvers.arc_report import results
from solvers.impact_interval import I, precision
from solvers.survey_exchange import analyze, parse
from solvers.survey_grid import Grid, factors, increment, paired_power, power, replays
from solvers.survey_inverse import BROAD, LAYOUTS, Sample, decode


def params(i=0, **updates):
    return pr.checked("arc", pr.select("arc", i) | updates)


def study(i=0, **updates):
    return results(params(i, **updates))[0]["arc"]["survey"]


def direct(T, d):
    # Do not form geometric sums or a gain. Follow the two streams
    # with velocities ±2, recomputing each residual and energy flux.
    h = T / d.n
    velocity = D(2)
    reservoir = 2 * T * (4 + D("0.1"))
    E = reservoir + velocity**2
    for step in range(1, d.n + 1):
        v = velocity
        for _ in range(d.j):
            v -= ((1 + h) * v - velocity) / (1 + h) ** 2
        velocity = v
        time = h * step
        # Integrate each shear layer directly and sample each subinterval.
        paid = D(0)
        for index in range(d.m):
            y = (D(index) + D("0.5")) / d.m
            for offset, rate in ((0, D(".4")), (1, D(".4") - D(".002") * time)):
                a = y + offset
                analytic = (
                    (a + 1 / (2 * D(d.m))) ** 3 - (a - 1 / (2 * D(d.m))) ** 3
                ) / 3
                paid += rate * (analytic - a * a / d.m)
        E -= h * (8 * (-2 * time).exp() + paid)
    return E - velocity**2 - reservoir


class Observation(unittest.TestCase):
    def test_repeated_residual_and_midpoint_quadrature(self):
        with localcontext() as ctx, precision(224):
            ctx.prec = 150
            for t in ("1e-14", "0.05", "1", "1.75", "1.7501", "4", "100"):
                for d in (*replays(Q(t)), Grid(3, 7, 2), Grid(5, 1, 1), Grid(2, 3, 9)):
                    with self.subTest(t=t, grid=d):
                        y = Q(direct(D(t), d))
                        signal = increment(
                            Q(t), d, I(4), I(1), I(Q(2, 5)), I(Q(1, 500))
                        )
                        self.assertLessEqual(signal.lo, y)
                        self.assertGreaterEqual(signal.hi, y)
                        self.assertLess(signal.width, Q(1, 10**58))

    def test_divided_power(self):
        for a, b, n in (
            (Q(1), Q(1), 5),
            (Q(29, 30), Q(1, 3), 251),
            (Q(1, 3), Q(1, 3), 60),
        ):
            x, y, c = paired_power(I(a), I(b), n)
            for box, truth in (
                (x, a**n),
                (y, b**n),
                (c, n * a ** (n - 1) if a == b else (a**n - b**n) / (a - b)),
                (power(I(a), n), a**n),
            ):
                self.assertLessEqual(box.lo, truth)
                self.assertGreaterEqual(box.hi, truth)

    def test_underflow_and_schedule_switch(self):
        d = Grid(10**6, 10**6, 32)
        g = factors(Q("1e-14"), d)
        self.assertLess(g["damping"].hi, 0)
        self.assertEqual(float(g["damping"].lo), 0)
        self.assertEqual(replays(Q(7, 4))[-1], Grid(1, 64, 2))
        self.assertEqual(replays(Q(7, 4) + Q(1, 10**20))[-1], Grid(1, 8, 0))
        s = study(
            duration=1e-14,
            layers=d.m,
            steps=d.n,
            sweeps=d.j,
            thermal_noise=0,
            output_noise=0,
        )
        self.assertEqual(s["budget"]["iteration"], [-math.ulp(0.0), 0])
        self.assertEqual(s["recovery"]["mixed"]["inconsistent"], [])

    def test_cancellation_and_hidden_cost(self):
        s = study(5)
        self.assertLess(s["budget"]["increment"][1], 2e-21)
        self.assertGreater(s["budget"]["size"][0], 9e-4)
        for result in s["recovery"].values():
            for k in ("space", "time", "iteration"):
                v = result["estimates"][k]
                self.assertLess(v["radius"][1], abs(v["value"]))
                self.assertEqual(v["value"] > 0, k == "time")
        self.assertTrue(s["retained_half"])
        self.assertFalse(study(6)["retained_half"])

    def test_exact_thermal_inverse(self):
        # Independently integrate the centered cubic ramp y↦3y²−2y³.
        # Each nonuniform mask is a linear combination of steps.
        def step(x, lo, hi, power):
            w = Q(1, 10)
            a = x - w / 2
            if a >= hi:
                return 0
            if a + w <= lo:
                return (hi ** (power + 1) - lo ** (power + 1)) / Q(power + 1)
            self.assertTrue(lo <= a and a + w <= hi)
            tail = (hi ** (power + 1) - (a + w) ** (power + 1)) / (power + 1)
            return tail + sum(
                math.comb(power, k)
                * a ** (power - k)
                * w ** (k + 1)
                * (Q(3, k + 3) - Q(2, k + 4))
                for k in range(power + 1)
            )

        def effective(a):
            return [
                ((a(0, 1, 0) + a(1, 2, 0)) / 2),
                3 * a(0, 1, 2),
                Q(3, 7) * a(1, 2, 2),
                0,
            ]

        def row(weights):
            return [1, *[1 + 3 * x for x in weights]]

        def integral(lo, hi, p):
            return Q(hi ** (p + 1) - lo ** (p + 1), p + 1)

        def left(lo, hi, p):
            return (
                integral(lo, hi, p)
                - step(Q(3, 4), lo, hi, p)
                + step(Q(21, 20), lo, hi, p)
                - step(Q(33, 20), lo, hi, p)
            )

        def right(lo, hi, p):
            return (
                step(Q(3, 4), lo, hi, p)
                - step(Q(19, 20), lo, hi, p)
                + step(Q(33, 20), lo, hi, p)
            )

        def low(lo, hi, p):
            return integral(lo, hi, p) - step(Q(19, 20), lo, hi, p)

        sensors = [
            [1] * 5,
            [1, 4, 4, 4, 4],
            *[row(effective(mask)) for mask in (left, right, low)],
        ]
        for i in range(5):
            for j in range(5):
                self.assertEqual(
                    sum(BROAD[i][k] * sensors[k][j] for k in range(5)), I(int(i == j))
                )

    def test_extreme_attains_both_prices(self):
        # δfront=t+2t/3, δdrag=0, δF=2r, δS=14r, δslip=−2t/3−16r.
        # Their computed increment is -r on any one-layer monitor.
        for T in (Q("0.01"), Q(7, 4), Q(2), Q(100)):
            for t, r in ((Q(1), Q(0)), (Q(0), Q(1)), (Q(16), Q(1))):
                d = Grid(1, 1, 1)
                readings = {
                    key: Sample(v, abs(v))
                    for key, v in zip(
                        LAYOUTS["mixed"], (t, -t, -r, -r, -r), strict=True
                    )
                }
                result = decode(T, d, "mixed", readings)
                out = result["estimates"]
                for key, val in (
                    ("shock", t + 2 * t / 3),
                    ("drag", 0),
                    ("viscous", 2 * r),
                    ("solid", 14 * r),
                    ("slip", -2 * t / 3 - 16 * r),
                ):
                    self.assertEqual(out[key]["value"], float(val))
                self.assertEqual(
                    result["analytic_limit"].lo, max(t + 2 * t / 3, 2 * t / 3 + 16 * r)
                )
                for key in ("shock", "slip"):
                    self.assertLessEqual(out[key]["bounds"].lo, 0)
                    self.assertGreaterEqual(out[key]["bounds"].hi, 0)
                    self.assertLessEqual(
                        abs(out[key]["noise"].mid - abs(Q(out[key]["value"]))),
                        Q(1, 10**13),
                    )
                    exact = t + 2 * t / 3 if key == "shock" else 2 * t / 3 + 16 * r
                    self.assertLessEqual(out[key]["noise"].lo, exact)
                    self.assertGreaterEqual(out[key]["noise"].hi, exact)
                    self.assertLess(out[key]["noise"].width, Q(1, 10**48))

    def test_noisy_vertices(self):
        for T in (Q(1), Q(100)):
            for mode, keys in LAYOUTS.items():
                errs = [Q(j + 1, 20) for j in range(len(keys))]
                data = {k: Sample(Q(0), e) for k, e in zip(keys, errs, strict=True)}
                d = Grid(1, 1, 1)
                result = decode(T, d, mode, data)
                maxima = dict.fromkeys(result["estimates"], Q(0))
                for signs in product((-1, 1), repeat=len(keys)):
                    delta = {
                        k: Sample(e * a, Q(0))
                        for k, e, a in zip(keys, errs, signs, strict=True)
                    }
                    vertex = decode(T, d, mode, delta)
                    for k, v in vertex["estimates"].items():
                        x = v["bounds"]
                        bound = result["estimates"][k]["noise"]
                        self.assertLessEqual(abs(x.mid), bound.hi)
                        maxima[k] = max(maxima[k], abs(x.mid))
                for k, v in result["estimates"].items():
                    self.assertLess(v["noise"].hi - maxima[k], Q(1, 10**43))
                    self.assertLessEqual(v["noise"].lo, result["analytic_limit"].hi)

    def test_sharp_time_step(self):
        for T in (Q("1e-14"), Q(1), Q(3), Q(100)):
            for mode in LAYOUTS:
                data = dict.fromkeys(LAYOUTS[mode], Sample(Q(0), Q(1)))
                d = Grid(1, 1, 1)
                out = decode(T, d, mode, data)
                if mode == "thermal":
                    self.assertEqual(out["saved_limit"], I(Q(5, 3)))
                if mode == "stops" and T == 1:
                    self.assertAlmostEqual(
                        float(out["saved_limit"].hi), 3 + 64 / (7 * math.e), 14
                    )

    def test_rounded_source_and_saved_estimates(self):
        for i in range(len(pr.SPECS["arc"]["presets"])):
            r, x = results(params(i, thermal_noise=0, output_noise=0))
            exact = x["survey"]
            for reading in (Q, lambda v: Q(str(v))):
                a = r["arc"]["survey"]
                for key, val in a["signals"].items():
                    for v in map(Q, exact["signals"][key]["ideal"]):
                        self.assertLessEqual(
                            abs(v - reading(val["value"])), reading(val["abs_error"])
                        )
                for out in a["recovery"].values():
                    for k, rec in out["estimates"].items():
                        for end in map(Q, exact["budget"][k]):
                            self.assertLessEqual(
                                abs(end - reading(rec["value"])),
                                reading(rec["radius"][1]),
                            )
                            self.assertLessEqual(reading(rec["bounds"][0]), end)
                            self.assertLessEqual(end, reading(rec["bounds"][1]))


class Exchange(unittest.TestCase):
    def setUp(self):
        self.s = study(5)
        self.csv = self.s["tables"]["mixed"].encode()
        self.d = Grid(*self.s["grid"])

    def test_independence(self):
        with (
            patch("solvers.arc_core.evaluate", side_effect=AssertionError),
            patch("solvers.arc_survey.increment", side_effect=AssertionError),
        ):
            for mode, raw in self.s["tables"].items():
                public, exact = analyze(raw.encode(), self.d)
                self.assertEqual(public["mode"], mode)
                for k, v in self.s["recovery"][mode].items():
                    self.assertEqual(v, public[k])
                self.assertEqual(json.loads(json.dumps(exact))["status"], "conditional")
            other, _ = analyze(self.csv, Grid(10**6, 10**6, 32))
            self.assertEqual(
                other["estimates"]["shock"],
                self.s["recovery"]["mixed"]["estimates"]["shock"],
            )
            self.assertLess(other["estimates"]["space"]["bounds"][1], 0)
            self.assertLess(other["estimates"]["iteration"]["bounds"][1], 0)
            self.assertGreater(other["estimates"]["time"]["bounds"][0], 0)

    def test_adaptive_faces(self):
        with localcontext() as ctx:
            ctx.prec = 160
            c = 2 / (D(2).exp() - 1)
            rates = (7 / (16 * (1 - D(-2).exp())) - c, -c, -1 / (D(1).exp() - 1))
            for s, result in (
                (D(4), "compatible"),
                (D("3.5") - D("1e-76"), "excluded"),
                (7 + D("1e-76"), "excluded"),
            ):
                # T=m=n=j=1, F=D=1. Perturb a cone face at the 76th digit.
                raw = "channel,duration,layers,steps,sweeps,value,abs_error\n"
                for (key, n, j), rate in zip(
                    (("target", 1, 1), ("frozen", 1, 0), ("half", 2, 0)),
                    rates,
                    strict=True,
                ):
                    x = rate - (2 * s - 7) / 14 - (3 * n - 1) * (7 - s) / (28 * n)
                    raw += f"{key},1,1,{n},{j},{x:.88f},1e-84\n"
                report, _ = analyze(raw.encode())
                self.assertGreater(report["bits"], 224)
                self.assertEqual(report["compatibility"]["kind"], result)

    def test_extreme_replay(self):
        a = study(
            shock_mach=math.nextafter(1.0, 2.0),
            duration=1e-14,
            layers=10**6,
            steps=10**6,
            sweeps=32,
            thermal_noise=0,
            output_noise=0,
        )
        for mode, raw in a["tables"].items():
            report, _ = analyze(raw.encode(), Grid(*a["grid"]))
            for key, item in a["recovery"][mode].items():
                self.assertEqual(item, report[key])

    def test_protocol(self):
        self.assertEqual(parse(self.s["tables"]["stops"].encode())[2], self.d)
        with self.assertRaises(ValueError):
            parse(self.csv)
        rows = list(csv.reader(io.StringIO(self.csv.decode())))
        rng = list(reversed(rows[1:]))
        self.assertEqual(
            parse(self.csv, self.d),
            parse(("\n".join(",".join(r) for r in [rows[0], *rng])).encode(), self.d),
        )
        for lineno, col, val in (
            (0, 0, "id"),
            (1, 1, "0.050000000000000001"),
            (1, 5, "1/0"),
            (1, 5, "1e999999"),
            (2, 2, "1"),
            (3, 4, "1"),
            (4, 6, "-0.001"),
            (5, 0, "run"),
            (5, 3, "63"),
        ):
            alt = [row.copy() for row in rows]
            alt[lineno][col] = val
            with self.subTest(lineno=lineno, col=col), self.assertRaises(ValueError):
                analyze(("\n".join(",".join(r) for r in alt)).encode(), self.d)
        with self.assertRaises(ValueError):
            analyze(self.csv, Grid(1, 10**6 + 1, 2))
        rows[1][5] = "-100"
        bad, _ = analyze(("\n".join(",".join(r) for r in rows)).encode(), self.d)
        self.assertEqual(bad["status"], "inconsistent")
        self.assertIn("衝撃加熱の符号", bad["inconsistent"])

    def test_replay_and_mutation(self):
        path = Path(self.enterContext(TemporaryDirectory()))
        src = path / "measurements.csv"
        src.write_bytes(self.csv)
        out = path / "out"
        data = archive.run(src, out, 4, 8, 2)
        self.assertEqual(archive.verify(out), data)
        with self.assertRaises(FileExistsError):
            archive.run(src, out, 4, 8, 2)
        for file in out.iterdir():
            raw = file.read_bytes()
            file.write_bytes(raw.replace(b"8", b"9", 1))
            with self.subTest(name=file.name), self.assertRaises(ValueError):
                archive.verify(out)
            file.write_bytes(raw)

    def test_hash_substitution(self):
        path = Path(self.enterContext(TemporaryDirectory())) / "case"
        pr.create(path, "arc", params(5, resolution=16))
        pr.execute(path, lambda *_: None)
        receipt = pr.load(path / "receipt.json")
        for name in ("arc-mixed.csv", "arc-thermal-recovery.csv", "arc-stops.csv"):
            file = path / name
            raw = file.read_bytes()
            file.write_bytes(raw + b"\n")
            pr.store(
                path / "receipt.json",
                receipt | {"files": receipt["files"] | {name: pr.digest(file)}},
            )
            with self.assertRaisesRegex(ValueError, "再計算"):
                pr.verify(path)
            file.write_bytes(raw)
