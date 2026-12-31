"""The WP 44 rational evaluator and the two support decisions in the query theorem."""
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import kinetic
else:
    import kinetic


class BoxQueries(unittest.TestCase):
    def test_polynomial_coefficients(self):
        # The expanded forms mirror the Lean definitions. Twelve distinct
        # times fix all coefficients of the degree-eleven pair.
        for i in range(12):
            t = Q(i, 11)
            a = t**2/2 - t**4/24 + t**6/720 - t**8/40320 + t**10/3628800
            q = t - t**3/6 + t**5/120 - t**7/5040 + t**9/362880 - t**11/39916800
            self.assertEqual(kinetic.polynomials(t), (a, q))
        self.assertEqual(kinetic.RADIUS, Q(1, 23000000))

    def test_label_and_velocity(self):
        result = kinetic.query(1, 0, 0, Q(1, 2))
        self.assertEqual(result["support"], "inside")
        self.assertEqual(result["inverseLabelEstimate"], (Q(-1668151, 3628800), Q(-1, 4), Q(1, 2)))
        self.assertEqual(result["velocityEstimate"], (Q(33588829, 39916800), Q(1, 4), 0))
        self.assertEqual(result["accelerationEstimate"], Q(1960649, 3628800))
        # Clipping beyond the box still matters in the inverse label.
        self.assertEqual(kinetic.query(1, 0, 0, -4)["inverseLabelEstimate"][1], Q(1, 2))

    def test_edges_are_conservative(self):
        r = kinetic.RADIUS
        for x, phase in [(-r, "inside"), (0, "undetermined"), (r, "undetermined"),
                         (r + r*r, "outside"), (-2, "undetermined"), (-2 - 2*r, "outside")]:
            out = kinetic.query(0, x, 0, 0)
            self.assertEqual(out["support"], phase)
            self.assertEqual(out["velocityEstimate"] is None, phase != "inside")
        # At t=1, a near-front point must be decided in moving coordinates.
        self.assertEqual(kinetic.query(1, Q(1668151, 3628800), 0, 0)["support"], "undetermined")
        self.assertEqual(kinetic.query(1, 0, 1, Q(-1, 2))["support"], "outside")

    def test_command(self):
        cmd = [sys.executable, "-B", str(Path(kinetic.__file__)), "--"]
        run = subprocess.run(cmd + ["1", "-1/2", "0", "0.5"], check=True,
                             text=True, capture_output=True)
        out = json.loads(run.stdout)
        self.assertEqual(out["support"], "inside")
        self.assertEqual(out["velocityEstimate"], ["33588829/39916800", "1/4", "0"])
        for invalid in ("-1/2", "1.001", "0/0", "nan"):
            run = subprocess.run(cmd + [invalid, "0", "0", "0"], text=True, capture_output=True)
            self.assertEqual(run.returncode, 2)
            self.assertFalse(run.stdout)
        with self.assertRaises(TypeError):
            kinetic.query(0.5, 0, 0, 0)


if __name__ == "__main__":
    unittest.main()
