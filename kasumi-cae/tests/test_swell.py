"""Numerical checks of the compressible lake and its energy budget."""

import itertools
import json
import math
import unittest

from solvers import swell


def _integral(f, left, right):
    """Composite Simpson check independent of the solver's quadratures."""
    n = 2048
    h = (right - left) / n
    return (
        h
        / 3
        * (
            f(left)
            + f(right)
            + math.fsum((4 if i % 2 else 2) * f(left + h * i) for i in range(1, n))
        )
    )


def _energy(a, b):
    def solid(z):
        area = math.pi * (1 / 16 - (z + 0.5) ** 2)
        J = 1 + a * z
        I = J**2 + 2 + 4 * z**2 * b**2
        return area * I * (I / 3 - J ** (2 / 3))

    def pressure(z):
        J = 1 + a * z
        return 4 * (J + 1 / J - 2)

    return _integral(solid, -0.75, -0.25) + _integral(pressure, -1, 1)


class SwellMotion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case = swell.run()

    def test_stored_energy_and_stress(self):
        self.assertEqual(swell.potential(0, 0), (0, 0, 0))
        for a, b in ((0.0, 0.5), (0.03, -0.04), (-0.125, 0.1), (0.61, -0.3)):
            with self.subTest(a=a, b=b):
                v, da, db = swell.potential(a, b)
                self.assertAlmostEqual(v, _energy(a, b), delta=1e-11)
                self.assertGreaterEqual(v, 8 * a * a / 3)
                h = 1e-5
                dx = (_energy(a + h, b) - _energy(a - h, b)) / (2 * h)
                dy = (_energy(a, b + h) - _energy(a, b - h)) / (2 * h)
                self.assertAlmostEqual(da, dx, delta=3e-9)
                self.assertAlmostEqual(db, dy, delta=1e-10)

    def test_launch_and_opening(self):
        self.assertEqual(
            swell.rates(swell.START, 1), (0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0.5, 1, 1.5)
        )
        for c in (1, 1.5):
            self.assertEqual(swell.inlet(1, 0, 0, c), (c, 0, 0, 0, 0))
        for mach in (1.001, 3, 10):
            wind = 2 * (mach**2 - 1) / (3 * mach)
            _, p, q, rev, supply = swell.inlet(wind, 0, 0, 0)
            self.assertAlmostEqual(p, mach * wind)
            self.assertGreater(q, 0)
            self.assertAlmostEqual(q + rev, supply)

    def test_budget_and_reversal(self):
        data = self.case
        frames = data["frames"]
        self.assertEqual(len(frames), 65)
        self.assertEqual(json.loads(swell.encode(data)), data)
        self.assertEqual(data["budget"], 0.5)
        self.assertGreater(data["minJ"], 0.96)
        self.assertLessEqual(data["minJ"], min(row["minJ"] for row in frames))
        self.assertLess(data["maxAbsBalance"], 2.5e-10)
        self.assertGreater(max(row["a"] for row in frames), 0.001)
        self.assertLess(frames[-1]["a"], -0.03)
        for key in swell.KEYS[6:11]:
            self.assertGreater(frames[-1][key], 0)
            vals = [row[key] for row in frames]
            self.assertEqual(vals, sorted(vals))
        for i, row in enumerate(frames):
            self.assertEqual(row["time"], i / 32)
            self.assertLessEqual(abs(row["balance"]), data["maxAbsBalance"])
            self.assertLessEqual(row["shifted"], data["budget"])
            heat = sum(row[k] for k in swell.KEYS[6:11])
            self.assertAlmostEqual(
                row["balance"], row["mechanical"] + heat + row["rev"] - row["input"]
            )
            self.assertAlmostEqual(
                row["shifted"], row["mechanical"] - row["c"] + 0.5 + heat + row["shock"]
            )
            self.assertAlmostEqual(row["minJ"], 1 - abs(row["a"]))
            self.assertLessEqual(abs(row["a"]), math.sqrt(3) / 4)
            self.assertAlmostEqual(
                row["mechanical"],
                _energy(row["a"], row["b"])
                + (
                    data["massA"] * row["x"] ** 2
                    + data["massB"] * row["y"] ** 2
                    + row["c"] ** 2
                )
                / 2,
                delta=1e-12,
            )

    def test_ordinary_mass(self):
        for f, actual in (
            (lambda z: z**4 / 4, self.case["massA"]),
            (lambda z: (1 + z**2) ** 2, self.case["massB"]),
        ):
            fluid = 6 * _integral(f, -1, 1)
            extra = math.pi * _integral(
                lambda z, f=f: (1 / 16 - (z + 1 / 2) ** 2) * f(z), -0.75, -0.25
            )
            self.assertAlmostEqual(fluid + extra, actual, delta=2e-12)

    def test_passive_identity(self):
        for row in self.case["frames"]:
            self.assertAlmostEqual(
                16 * row["solid"] + 3 * row["slip"],
                12 * row["drag"] + 4 * row["fluid"],
                delta=2e-15,
            )

    def test_refinement(self):
        runs = [
            swell.run(steps=1024),
            swell.run(steps=2048),
            self.case,
            swell.run(steps=8192),
        ]
        gaps = []
        for coarse, fine in itertools.pairwise(runs):
            self.assertGreater(coarse["maxAbsBalance"], 15 * fine["maxAbsBalance"])
            gaps.append(
                max(
                    abs(coarse["frames"][-1][k] - fine["frames"][-1][k])
                    for k in swell.KEYS
                )
            )
        self.assertGreater(gaps[0], 15 * gaps[1])
        self.assertGreater(gaps[1], 15 * gaps[2])
        self.assertLess(gaps[2], 1.31e-10)

    def test_bad_inputs(self):
        for bad in (0, -64, 63, True, 128.0):
            with self.assertRaises(ValueError):
                swell.run(steps=bad)
        for bad in (0, -1, True, "2", math.inf, math.nan):
            with self.assertRaises(ValueError):
                swell.run(mach=bad)
            with self.assertRaises(ValueError):
                swell.run(duration=bad)
        with self.assertRaises(ValueError):
            swell.run(mach=1)
        with self.assertRaises(ArithmeticError):
            swell.run(steps=64, duration=64)
        for a in (-1, 1):
            with self.assertRaises(ArithmeticError):
                swell.potential(a, 0)
