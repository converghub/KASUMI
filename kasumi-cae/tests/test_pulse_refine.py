"""Independent checks of the pulse mesh experiment and its failure modes."""

import unittest
from fractions import Fraction
from itertools import pairwise
from math import fsum

import numpy as np

from solvers import pulse_refine as pulse
from solvers.feedback import HEATS, Model


class PulseRefinement(unittest.TestCase):
    def test_mesh_sequence(self):
        report = pulse.record()
        self.assertEqual(report["window"], [1, 2])
        self.assertEqual(report["heatTime"], 2)
        for case, amplitude, direction in zip(
            report["cases"], ("3/5", "-3/10"), (-1, 1), strict=True
        ):
            self.assertEqual(case["amplitude"], amplitude)
            rows = case["rows"]
            self.assertEqual([r["cells"] for r in rows], [8, 16, 32, 64, 128, 256])
            lo, hi = rows[0]["reference"]["zeroTicks"]
            zero = Fraction(rows[0]["zero"]) * report["referenceTicks"]
            self.assertTrue(lo <= zero <= hi)
            for r in rows:
                self.assertEqual("reference" in r, r["cells"] == 8)
                self.assertEqual(r["direction"], direction)
                self.assertLess(r["bias1"] * direction, 0)
                self.assertGreater(r["bias2"] * direction, 0)
                self.assertGreater(r["rate"] * direction, 0)
                self.assertEqual(set(r["heat"]), set(HEATS))
                self.assertGreater(min(r["heat"].values()), 0)
                self.assertEqual(r["heat"]["slip"], 3 / 8)
                check = r["stepHalving"]
                self.assertLess(check["absZeroShift"], 1e-12)
                self.assertLess(check["absRateShift"], 1e-11)
                self.assertLess(check["maxAbsCommonSampleDifference"], 1e-12)
                self.assertLess(max(check["absHeatDifference"].values()), 1e-14)
                for volume in (r["minVolume"], check["coarseMinVolume"]):
                    self.assertGreater(volume, 0)
                for residual in (r["maxAbsResidual"], check["coarseMaxAbsResidual"]):
                    self.assertLess(max(residual.values()), 1e-12)
            # Observed trends on these six meshes only.
            shifts = []
            for a, b in pairwise(rows):
                shifts.append(b["zero"] - a["zero"])
                for name in HEATS[:-1]:
                    self.assertLess(b["heat"][name], a["heat"][name])
            self.assertTrue(all(x > y > 0 for x, y in pairwise(shifts)))

    def test_match_feedback_model(self):
        """Reconstruct both bias observables from the original Q,H,K rows."""
        for n, amplitude in ((16, "3/5"), (32, "-3/10")):
            steps = 1024
            samples, _ = pulse._run(n, amplitude, steps)
            rows = Model(cells=n).run(float(Fraction(amplitude)), steps=steps)
            for j, row in enumerate(rows):
                volumes = [(b - a) / 2 for a, b in pairwise((0, *row["Q"]))]
                rates = [b - a for a, b in pairwise((0, *row["H"]))]
                changes = [
                    (k - (0.5 / n) ** 2) / v
                    for k, v in zip(row["K"], volumes, strict=True)
                ]
                expected = {
                    **row,
                    **row["heat"],
                    "bias": fsum(changes) - row["heat"]["bulk"],
                    "biasRate": -fsum(
                        x * d / v
                        for x, d, v in zip(changes, rates, volumes, strict=True)
                    ),
                }
                for key in pulse.FIELDS:
                    self.assertAlmostEqual(
                        samples[key][j * steps // 32], expected[key], delta=1e-13
                    )

    def test_reject_unresolved_time_steps(self):
        with self.assertRaisesRegex(ArithmeticError, "収支"):
            pulse._run(8, "3/5", 128)
        with self.assertRaisesRegex(ArithmeticError, "正体積"):
            pulse._run(128, "3/5", 1024)

    def test_multiple_roots_in_one_interval(self):
        # Only one sign change at the nodes; two other roots lie in (1,1.5).
        t = np.linspace(0, 2, 5)
        cubic = np.polynomial.Polynomial.fromroots([1.1, 1.2, 1.8])
        with self.assertRaisesRegex(ArithmeticError, "零点"):
            pulse._crossing(t, cubic(t), cubic.deriv()(t))


if __name__ == "__main__":
    unittest.main()
