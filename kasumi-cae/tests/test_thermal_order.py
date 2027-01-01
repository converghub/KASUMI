"""Order and observation checks for the terminal free surface."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

from solvers import release, thermal_order, thermal_piston

ROOT = Path(__file__).resolve().parents[1]


class ThermalOrderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = thermal_order.solve(64)

    def test_order_and_directed_rounding(self):
        result = self.data
        self.assertTrue(result["reversal_certified"])
        self.assertNotIn("measurement", result)
        self.assertEqual(result["T"], "1")
        self.assertEqual(result["gain"], ["0", "1"])
        self.assertEqual(result["intermediate"], ["0.6", "0.601"])
        before, after = result["without_work"], result["with_work"]
        base = release.solve()
        for key, branch in (("direct", "direct"), ("split", "split_family")):
            self.assertEqual(
                before[key], base[branch]["thin_layer"]["surface_position"]
            )
        for run, lower, higher, delta in (
            (before, "split", "direct", "direct_minus_split"),
            (after, "direct", "split", "split_minus_direct"),
        ):
            lo, hi = map(Q, run[delta])
            self.assertGreater(lo, 0)
            self.assertLessEqual(lo, Q(run[higher][0]) - Q(run[lower][1]))
            self.assertGreaterEqual(hi, Q(run[higher][1]) - Q(run[lower][0]))
        radius = Q(after["half_gap_lower"])
        self.assertGreater(radius, Q("0.00002"))
        self.assertLessEqual(2 * radius, Q(after["split"][0]) - Q(after["direct"][1]))

    def test_terminal_brackets_cover_individual_runs(self):
        for y, beta in ((None, "0"), ("0.600", "1"), ("0.6005", "2/3"), ("0.601", "0")):
            with self.subTest(intermediate=y, gain=beta):
                sample = thermal_piston.solve(64, gain=beta, intermediate=y)
                lo, hi = map(Q, sample["history"][-1]["surface"])
                a, b = map(Q, self.data["with_work"][sample["branch"]])
                self.assertLessEqual(a, lo)
                self.assertLessEqual(hi, b)

    def test_closed_observation_brackets_and_gap(self):
        after = self.data["with_work"]
        a = Q(after["direct"][1])
        b = Q(after["split"][0])
        middle, radius = (a + b) / 2, (b - a) / 2
        for value, error, possible in (
            (a, 0, ["direct"]),
            (b, 0, ["split"]),
            (middle, radius, ["direct", "split"]),
            (middle, radius - Q(1, 10**40), []),
        ):
            with self.subTest(value=value, error=error):
                obs = thermal_order.solve(64, (str(value), str(error)))["measurement"]
                self.assertEqual(obs["not_excluded"], possible)
                if len(possible) == 1:
                    self.assertEqual(obs["pattern_if_model_holds"], possible[0])
                else:
                    self.assertNotIn("pattern_if_model_holds", obs)

    def test_coarse_overlap_cli_negative_fraction(self):
        cmd = [
            sys.executable,
            "-B",
            "-W",
            "error",
            "-m",
            "solvers.thermal_order",
            "--cells",
            "2",
            "--surface-reading",
            "-53/100",
            "0",
        ]
        report = json.loads(subprocess.check_output(cmd, cwd=ROOT))
        self.assertFalse(report["reversal_certified"])
        self.assertEqual(Q(report["with_work"]["half_gap_lower"]), 0)
        self.assertLess(Q(report["with_work"]["split_minus_direct"][0]), 0)
        obs = report["measurement"]
        self.assertEqual(obs["not_excluded"], ["direct", "split"])
        self.assertNotIn("pattern_if_model_holds", obs)

    def test_reject_inputs(self):
        for reading in ((), "12", ("0", "-1/7"), ("NaN", "1"), (0, "0")):
            with self.subTest(reading=reading), self.assertRaises(ValueError):
                thermal_order.solve(2, reading)
        for cells in (True, 1, 2.0, 2049):
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                thermal_order.solve(cells)


if __name__ == "__main__":
    unittest.main()
