"""Compare the finite gas and annulus against a second ODE implementation."""

import math
import unittest
from itertools import pairwise
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

from solvers import feedback
from solvers.annulus_load import Tube
from solvers.driven import encode


def reference(amplitude, n=8):
    """DOP853 using the unsimplified loadBand and loadSpring from Lean."""
    L, A = 1 / 8, 1 / 4
    kappa, beta, s = 0.015, 0.75, 0.5
    alpha, mu, eta, G = 1 / 4, 1 / 32, 1 / 16, 2.0

    def rhs(t, state):
        Q, H, K = state[: 3 * n].reshape(3, n)
        V = np.diff(Q, prepend=0) / 2
        D = np.diff(H, prepend=0)
        p = K / V**2
        P = p - kappa * D / V
        q, h = Q[-1], H[-1]
        a, b = q + 2 * L, q + 2 * (L + A)

        def band(rho, drag, visc, v):
            return drag * h / 2 * math.log(v) + (rho * h**2 - 4 * visc * h) / (2 * v)

        def spring(y):
            diff = math.log(1 + 2 * y) - math.log(q + 2 * y)
            return G / 2 * (diff - (q - 1) / (q + 2 * y))

        mass = (math.log(a) - math.log(q) + 3 * (math.log(b) - math.log(a))) / 2
        resistance = (
            band(1, alpha, mu, a)
            - band(1, alpha, mu, q)
            + band(3, 0, eta, b)
            - band(3, 0, eta, a)
            + spring(L + A)
            - spring(L)
        )
        external = 1 + amplitude * math.sin(math.pi * t) ** 2 if t <= 1 else 1
        accel = H[:-1] ** 2 / Q[:-1] - 2 * n * Q[:-1] * np.diff(P)
        return (
            *(2 * H),
            *accel,
            (P[-1] - external - resistance) / mass,
            *(kappa * D**2),
            -external * h,
            beta * s * (s + beta * s * t / (3 * A)),
            -p @ D,
            kappa * np.sum(D**2 / V),
            alpha * h**2 / 2 * math.log(a / q),
            2 * mu * h**2 * (1 / q - 1 / a),
            2 * eta * h**2 * (1 / a - 1 / b),
            beta * s**2,
        )

    y = np.zeros(3 * n + 8)
    y[:n] = np.arange(1, n + 1) / n
    y[2 * n : 3 * n] = np.diff(y[:n], prepend=0) ** 2 / 4
    rows = [y]
    # Restart at the end of the pulse to avoid stepping over its curvature jump.
    for start in (0, 1):
        sol = solve_ivp(
            rhs,
            (start, start + 1),
            y,
            method="DOP853",
            t_eval=np.linspace(start, start + 1, 17),
            rtol=1e-12,
            atol=1e-14,
        )
        if not sol.success:
            raise AssertionError(sol.message)
        rows.extend(sol.y.T[1:])
        y = rows[-1]
    return np.array(rows)


def values(rows):
    return np.array(
        [
            [
                *r["Q"],
                *r["H"],
                *r["K"],
                r["outerWork"],
                r["sleeveWork"],
                r["compression"],
                *(r["heat"][k] for k in ("bulk", "drag", "liquid", "solid", "slip")),
            ]
            for r in rows
        ]
    )


class Feedback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = feedback.record()

    def test_record(self):
        path = Path(__file__).resolve().parents[2] / "research/records/free_result"
        self.assertEqual(
            (path / "feedback.json").read_bytes(), encode(self.data).encode()
        )
        self.assertEqual(self.data["masses"], [1 / 16] * 7 + [0.0])
        self.assertEqual(self.data["steps"], 1024)
        self.assertEqual([c["amplitude"] for c in self.data["cases"]], [0.6, -0.3])

    def test_time_convergence(self):
        for case in self.data["cases"]:
            a = case["amplitude"]
            ref = reference(a)
            coarse = abs(values(feedback.Model().run(a, steps=512)) - ref)
            fine = abs(values(case["rows"]) - ref)
            self.assertLess(fine.max(), 3e-9)
            self.assertLess(fine[:, 24:].max(), 4e-11)
            self.assertTrue(14 < coarse.max() / fine.max() < 18)

    def test_cell_counts(self):
        # One cell has no internal faces. Three cells have non-binary volumes.
        for n, a in ((1, 0.6), (3, -0.3)):
            rows = feedback.Model(cells=n).run(a)
            np.testing.assert_allclose(
                values(rows), reference(a, n), atol=2e-10, rtol=0
            )

    def test_feedback(self):
        for case in self.data["cases"]:
            a, rows = case["amplitude"], case["rows"]
            self.assertEqual([r["time"] for r in rows], [i / 16 for i in range(33)])
            self.assertEqual(rows[8]["external"], 1 + a)
            self.assertTrue(all(r["external"] == 1 for r in rows[16:]))
            self.assertLess(a * rows[8]["H"][-1], 0)
            self.assertGreater(a * rows[-1]["H"][-1], 0)
            # The pulse has ended, but a pressure response reaches the axis.
            self.assertGreater(a * (rows[16]["p"][0] - 1), 0)
            for row in rows:
                Q, H, K = map(np.array, (row["Q"], row["H"], row["K"]))
                V = np.diff(Q, prepend=0) / 2
                D = np.diff(H, prepend=0)
                self.assertGreater(min(V), 0)
                p = K / V**2
                np.testing.assert_allclose(row["p"], p, rtol=1e-14)
                np.testing.assert_allclose(row["P"], p - 0.015 * D / V, rtol=1e-14)
                self.assertAlmostEqual(row["internal"], sum(K / V), places=14)
                kinetic = sum((H**2 / (32 * Q))[:-1])
                self.assertAlmostEqual(
                    row["mechanical"],
                    kinetic + row["shell"] + 0.375 * row["u"] ** 2,
                    places=14,
                )
                self.assertAlmostEqual(
                    row["energy"], row["mechanical"] + row["internal"]
                )

    def test_balances(self):
        for case in self.data["cases"]:
            rows = case["rows"]
            for left, right in pairwise(rows):
                self.assertTrue(
                    all(x <= y for x, y in zip(left["K"], right["K"], strict=True))
                )
                for name, value in left["heat"].items():
                    self.assertLessEqual(value, right["heat"][name])
            self.assertGreater(min(rows[-1]["heat"].values()), 0)
            for row in rows:
                t = row["time"]
                self.assertEqual(row["s"], 0.5)
                self.assertEqual(row["u"], t / 2)
                self.assertAlmostEqual(row["sleeveWork"], 0.1875 * t + 0.09375 * t**2)
                self.assertAlmostEqual(row["heat"]["slip"], 0.1875 * t)
                self.assertEqual(row["work"], row["outerWork"] + row["sleeveWork"])
                bulk = row["heat"]["bulk"]
                heat = sum(row["heat"].values())
                self.assertLess(
                    abs(row["internal"] - 0.5 - row["compression"] - bulk), 1e-11
                )
                self.assertLess(
                    abs(row["energy"] - 0.5 + heat - bulk - row["work"]), 1e-11
                )
                self.assertLess(
                    abs(row["mechanical"] + row["compression"] + heat - row["work"]),
                    1e-11,
                )
                self.assertLess(max(map(abs, row["residual"].values())), 1e-11)

    def test_rest(self):
        for n in (1, 11):
            rows = feedback.Model(cells=n, s0=0).run(0, steps=64)
            for row in rows:
                self.assertEqual(row["H"], [0.0] * n)
                self.assertEqual(row["P"], [1.0] * n)
                self.assertEqual(row["work"], 0)
                self.assertEqual(row["energy"], 0.5)
                self.assertEqual(sum(row["heat"].values()), 0)

    def test_reversible(self):
        tube = Tube(1.0, drag=0, liquid_viscosity=0, solid_viscosity=0)
        rows = feedback.Model(cells=3, tube=tube, kappa=0, beta=0).run(0.6)
        for row in rows:
            self.assertEqual(row["p"], row["P"])
            self.assertEqual(row["K"], rows[0]["K"])
            self.assertEqual(sum(row["heat"].values()), 0)
            self.assertLess(abs(row["energy"] - row["work"] - 0.5), 1e-11)

    def test_positive_but_unstable(self):
        model = feedback.Model(cells=90)
        with self.assertRaisesRegex(ArithmeticError, "収支"):
            model.run(0.6, steps=1024)
        steps, rows = model.refined(0.6, doublings=2)
        self.assertEqual(steps, 4096)
        self.assertAlmostEqual(rows[8]["Q"][-1], 0.946494588565, places=10)
        self.assertAlmostEqual(rows[-1]["heat"]["bulk"], 0.002763590337, places=10)

    def test_refinement_limits(self):
        model = feedback.Model()
        with self.assertRaises(ValueError):
            model.refined(0.6, tolerance=0)
        with self.assertRaises(ValueError):
            model.refined(0.6, doublings=0)
        with self.assertRaises(ArithmeticError):
            model.refined(0.6, tolerance=1e-15, doublings=1)

    def test_driven_profile(self):
        model = feedback.Model(
            cells=3, interior_masses=(0.2, 0.08), kappa=(0, 0.02, 0.015)
        )
        initial = ((0.5, 0.8, 1.1), (0.03, -0.07, 0.12), (0.05, 0.02, 0.025))

        def drive(t):
            return 0.1 - 0.4 * math.cos(1.3 * t)

        steps, rows = model.refined(
            pressure=drive, initial=initial, duration=0.5, steps=128
        )
        self.assertGreaterEqual(steps, 256)
        self.assertNotEqual(rows[0]["mechanical"], 0)
        self.assertLess(rows[0]["external"], 0)
        self.assertEqual(rows[-1]["time"], 0.5)
        self.assertGreater(rows[-1]["K"][1], rows[0]["K"][1])
        for row in rows:
            self.assertEqual(row["external"], drive(row["time"]))
            self.assertEqual(row["K"][0], 0.05)
            self.assertEqual(row["P"][0], row["p"][0])
            self.assertLess(max(map(abs, row["residual"].values())), 1e-9)

    def test_user_pressure_equivalent(self):
        def pulse(t):
            return 1 + 0.6 * math.sin(math.pi * t) ** 2 if 0 < t < 1 else 1

        self.assertEqual(
            feedback.Model().run(pressure=pulse), self.data["cases"][0]["rows"]
        )

    def test_invalid_profile(self):
        for kwargs in (
            {"kappa": (-1, 1)},
            {"kappa": (0,)},
            {"interior_masses": (0,)},
            {"interior_masses": (1, 1)},
        ):
            with self.assertRaises(ValueError):
                feedback.Model(cells=2, **kwargs)
        model = feedback.Model(cells=1)
        for kwargs in (
            {"initial": ((0,), (1,), (1,))},
            {"initial": ((1,), (1,), (0,))},
            {"initial": ((1,), (), (1,))},
            {"duration": 0},
            {"pressure": lambda _: 1},
        ):
            with self.assertRaises(ValueError):
                model.run(0.6, **kwargs)
        with self.assertRaises(ValueError):
            model.run(pressure=lambda _: math.nan)

    def test_invalid(self):
        with self.assertRaises(TypeError):
            feedback.Model(tube=None)
        for params in (
            {"cells": 0},
            {"cells": True},
            {"cells": 2.0},
            {"kappa": -1},
            {"s0": math.nan},
            {"beta": -0.1},
            {"beta": math.inf},
        ):
            with self.assertRaises(ValueError):
                feedback.Model(**params)
        model = feedback.Model()
        for steps in (0, -32, 35, 64.0):
            with self.assertRaises(ValueError):
                model.run(0, steps)
        for amplitude in (True, None, math.inf, math.nan):
            with self.assertRaises(ValueError):
                model.run(amplitude)
        # A trial RK stage that collapses a cell must not be silently clipped.
        with self.assertRaises(ArithmeticError):
            model.run(1e6, 32)
