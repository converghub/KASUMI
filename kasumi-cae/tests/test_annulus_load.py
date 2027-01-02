"""Load-driven tests independent of the similarity time stepper."""

import json
import math
import unittest
from pathlib import Path

from scipy.integrate import quad

from solvers.annulus_load import Tube


class DrivenTube(unittest.TestCase):
    def test_shock_loading(self):
        record = (
            Path(__file__).resolve().parents[2]
            / "research/records/free_result/annulus.json"
        )
        data = json.loads(record.read_text())["budget"]
        b = data["b"]["rk"]
        tube = Tube(b)
        times = [0.8, 0.9, 1, 1.125, 1.25]

        def load(t, Q, H):
            mass, opposition, *_ = tube.terms(Q, H)
            return mass * 6 * b**2 * t**2 + opposition

        end = load(1.25, data["q"]["rk"] ** 2, data["H"]["rk"])
        self.assertAlmostEqual(
            end, data["wallP"]["rk"] + data["outerStress"]["rk"], places=12
        )
        rows = tube.evolve(load, times, q0=b * times[0] ** 2, speed=2 * b * times[0])
        for row in rows:
            self.assertAlmostEqual(row["q"], b * row["time"] ** 2, places=11)
            self.assertAlmostEqual(row["speed"], 2 * b * row["time"], places=11)
            self.assertLess(abs(row["residual"]), 1e-11)
        for k in ("drag", "liquid", "solid"):
            self.assertGreater(rows[-1][k], 0)

    def test_feedback_and_work(self):
        tube = Tube(0.31, 0.24, 0.09, 1.5, 2.4, 0.8, 0.05, 1.2, 0.01)

        def pressure(t, Q, H):
            return 0.13 * math.cos(7 * t) + 0.1 * (0.3**2 / Q) ** 2 - 0.15 * H

        rows = tube.evolve(pressure, [i / 16 for i in range(17)], q0=0.30, speed=-0.08)
        self.assertGreater(max(row["speed"] for row in rows), 0)
        for row in rows:
            self.assertLess(abs(row["residual"]), 1e-10)
            # Independently integrate the physical energy density in y.
            Q = row["q"] ** 2
            H = row["speed"] * row["q"]

            def density(y, Q=Q, H=H):
                r2 = Q + 2 * y
                if y < tube.liquid_area:
                    return 0.5 * tube.liquid_density * H**2 / r2
                stretch = r2 / (tube.reference**2 + 2 * y)
                return (
                    0.5 * tube.solid_density * H**2 / r2
                    + tube.modulus * (stretch + 1 / stretch - 2) / 2
                )

            value = quad(
                density,
                0,
                tube.liquid_area + tube.solid_area,
                points=[tube.liquid_area],
            )[0]
            self.assertAlmostEqual(value, row["energy"], places=12)

    def test_thin_solid_mass(self):
        tube = Tube(1, 1, 1e-17, solid_density=1e17)
        self.assertEqual(tube.liquid_area + tube.solid_area, tube.liquid_area)
        mass, _, _, _, _, solid = tube.terms(1, 1)
        self.assertAlmostEqual(
            mass, math.log1p(2) / 2 + 1e17 * math.log1p(2e-17 / 3) / 2, places=14
        )
        self.assertGreater(solid, 0)
        self.assertAlmostEqual(
            solid / (4 * tube.solid_viscosity * 1e-17 / 9), 1, places=14
        )

    def test_stationary_and_invalid_data(self):
        tube = Tube(1)
        rows = tube.evolve(lambda *_: 0, [0, 1], q0=1, speed=0)
        self.assertEqual(rows[-1]["q"], 1)
        self.assertEqual(rows[-1]["residual"], 0)
        with self.assertRaises(ValueError):
            Tube(1, solid_area=0)
        with self.assertRaises(ValueError):
            tube.evolve(lambda *_: 0, [1, 1], q0=1, speed=0)
        with self.assertRaises(ValueError):
            tube.evolve(lambda *_: math.nan, [0, 1], q0=1, speed=0)
        with self.assertRaises(ArithmeticError):
            tube.terms(0.0, 1.0)
