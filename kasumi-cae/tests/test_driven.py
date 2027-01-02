"""Independent checks of the moving shock, bar and two energy ledgers."""

import json
import math
import unittest
from fractions import Fraction as Q

from scipy.integrate import solve_ivp

from solvers import driven, driven_view
from solvers.sweep_box import ONE


def _direct_solution():
    """Integrate R and V in xi at M=2 and locate the first V=2xi.

    Cramer's rule on the two untransformed Euler equations. No inverse
    coordinate, known wall position or Taylor machinery is used here.
    """

    def euler(xi, state):
        R, V = state[:2]
        S = 1.25 * R
        W = V - 2 * xi
        den = W**2 - S
        dr = R * (V - 2 * W) / den
        dv = (2 * S - V * W) / den
        P = R * S / 2
        return dr, dv, R * V**2 / 2, P, -P * dv

    def wall(xi, state):
        return state[1] - 2 * xi

    wall.terminal = True
    return solve_ivp(
        euler,
        (1 / 8, 5 / 8),
        (2, 1.25, 0, 0, 0),
        method="DOP853",
        events=wall,
        rtol=1e-12,
        atol=1e-14,
        dense_output=True,
    )


class Driven(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case = driven.run()

    def enclosed(self, row, x):
        self.assertLessEqual(row["lo"], Q(x) * ONE)
        self.assertGreaterEqual(row["hi"], Q(x) * ONE)

    def test_front_and_wall(self):
        data = self.case
        left = data["upstream"]
        right, *_, wall = data["samples"]
        for field, x, y in (
            ("x", 1 / 8, 1 / 8),
            ("rho", 1, 2),
            ("pressure", 1 / 2, 5 / 2),
            ("u", 9 / 4, 5 / 4),
            ("transverse", 3 / 8, 3 / 8),
            ("curl", -5 / 4, -5 / 2),
        ):
            self.enclosed(left[field], x)
            self.enclosed(right[field], y)
        self.enclosed(wall["transverse"], 0)
        self.assertAlmostEqual(wall["u"]["rk"], data["budget"]["speed"]["rk"])
        self.assertTrue(
            all(
                a["x"]["hi"] < b["x"]["lo"]
                for a, b in zip(data["samples"][:-1], data["samples"][1:], strict=True)
            )
        )

    def test_independent_first_hit_and_quadrature(self):
        ref = _direct_solution()
        self.assertEqual(ref.status, 1)
        b = ref.t[-1]
        R, V, kinetic, gas, compression = ref.y[:, -1]
        self.assertAlmostEqual(float(V), 2 * b, delta=1e-12)
        items = self.case["budget"]
        for key, target in (
            ("b", b),
            ("wallP", 1.25 * R**2 / 2),
            ("kinetic", kinetic),
            ("internal", gas),
            ("compression", compression / 6),
        ):
            self.enclosed(items[key], float(target))
            self.assertAlmostEqual(items[key]["rk"], target, delta=2e-11)
        for sample in self.case["samples"]:
            x = sample["x"]["rk"]
            rho, u = ref.sol(x)[:2]
            self.assertAlmostEqual(sample["rho"]["rk"], rho, delta=2e-11)
            self.assertAlmostEqual(sample["u"]["rk"], u, delta=2e-11)

    def test_absolute_errors_and_rounding(self):
        d = self.case
        for row in [
            d["budget"],
            d["contactInterval"]["budget"],
            d["upstream"],
            *d["samples"],
        ]:
            for v in row.values():
                gap = max(abs(Q(v["rk"]) * ONE - v[end]) for end in ("lo", "hi"))
                self.assertEqual(math.ceil(gap), v["error"])
                s, upper = driven_view._reading(v)
                for end in ("lo", "hi"):
                    self.assertGreaterEqual(Q(upper), abs(Q(s) - Q(v[end], ONE)))
        self.assertLess(d["budget"]["b"]["error"] / ONE, 2.05e-9)
        self.assertLess(d["budget"]["wallP"]["error"] / ONE, 1.027e-8)

    def test_heating_and_reaction(self):
        d = self.case
        self.assertTrue(d["validContact"])
        self.assertEqual(d["contactInterval"]["start"], 1 / 2)
        r = d["budget"]
        self.enclosed(r["shock"], Q(1, 12))
        self.enclosed(r["rev"], Q(1, 6))
        self.enclosed(d["contactInterval"]["budget"]["shock"], Q(21, 256))
        for key in (
            "totalResidual",
            "splitResidual",
            "internalResidual",
            "contactResidual",
            "forceResidual",
        ):
            self.enclosed(r[key], 0)
            self.assertLess(abs(r[key]["rk"]), 5e-14)
        for interval in (r, d["contactInterval"]["budget"]):
            self.enclosed(interval["splitResidual"], 0)
            for k in driven.CHANNELS:
                self.assertGreater(interval[k]["lo"], 0)
            terms = (*driven.CHANNELS, "rev", "compression", "mechanical", "kinetic")
            self.assertAlmostEqual(
                sum(interval[k]["rk"] for k in terms),
                interval["incoming"]["rk"],
                delta=5e-14,
            )
        for j, k in enumerate(driven.DAMPERS, 1):
            self.assertAlmostEqual(r[k]["rk"], j * r["damperA"]["rk"])
        # Integrate axial momentum of the entire liquid and solid, not
        # just the coordinate-weighted force balance used by the solver.
        b = r["b"]["rk"]
        self.assertAlmostEqual(
            r["wallP"]["rk"] + r["supportTraction"]["rk"], (1 / 8 + 3 / 2) * 2 * b
        )
        self.assertAlmostEqual(
            r["centerStress"]["rk"] + r["pistonP"]["rk"], 2 * b * 3 * (1 / 2 - 1 / 8)
        )
        self.assertAlmostEqual(2 * r["barShift"]["rk"] + r["barJ"]["rk"], 1)

    def test_physical_window(self):
        for time, key in [(0.25, "pistonP"), (2, "barJ")]:
            d = driven.run(steps=64, time=time)
            self.assertFalse(d["validContact"])
            self.assertIsNone(d["contactInterval"])
            self.assertLess(d["budget"][key]["hi"], 0)
            self.assertIn("気体のみ有効", driven_view.render(d))
        d = driven.run(steps=64, time=0.6)
        self.assertTrue(d["validContact"])
        self.assertTrue(0.43734 < d["contactInterval"]["start"] < 0.6)

    def test_incompatible_contact_limits(self):
        data = driven.run(steps=32, mach=1e6)
        self.assertFalse(data["validContact"])
        self.assertIsNone(data["contactInterval"])
        page = driven_view.render(data)
        self.assertIn("両立する時刻はありません", page)
        self.assertNotIn("&lt; t &lt;", page)
        self.assertIn("確認した時刻範囲", driven_view.render(self.case))

    def test_step_refinement_and_mach_limits(self):
        old = None
        for steps in (32, 64, 128, 256):
            budget = driven.run(steps=steps)["budget"]
            if old:
                for k in ("b", "wallP", "kinetic", "compression"):
                    self.assertLess(7 * budget[k]["error"], old[k]["error"])
                self.assertLess(
                    14 * abs(budget["splitResidual"]["rk"]),
                    abs(old["splitResidual"]["rk"]),
                )
            old = budget
        for M in (math.nextafter(1.0, 2.0), 1.001, 1.25, 3.0, 100.0):
            d = driven.run(steps=128, mach=M)
            w = (M**2 + 2) / (3 * M)
            self.assertTrue(w / 8 < d["budget"]["b"]["rk"] < 5 * w / 8)
            self.enclosed(d["budget"]["splitResidual"], 0)
            self.assertGreater(d["budget"]["shock"]["rk"], 0)
            # Flow traces must carry the same relative normal mass flux.
            for row in [d["upstream"], d["samples"][0]]:
                self.assertAlmostEqual(row["rho"]["rk"] * (row["u"]["rk"] - w / 4), M)

    def test_replay_and_invalid_input(self):
        small = driven.run(steps=32)
        self.assertEqual(json.loads(driven.encode(small)), small)
        self.assertIn("渦度", driven_view.render(small))
        small["samples"][0]["x"]["lo"] += 1
        with self.assertRaises(ValueError):
            driven_view.render(small)
        small["steps"] = "</script>"
        with self.assertRaises(ValueError):
            driven_view.render(small)
        for bad in (0, -32, 31, True, 64.0):
            with self.assertRaises(ValueError):
                driven.run(steps=bad)
        for bad in (0, -1, True, math.nan, math.inf, "2"):
            with self.assertRaises(ValueError):
                driven.run(mach=bad)
            with self.assertRaises(ValueError):
                driven.run(time=bad)
        with self.assertRaises(ValueError):
            driven.run(mach=1)
