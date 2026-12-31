"""Checks for the exact rational WP 46 counterexample."""
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import exchange
else:
    import exchange


class ExchangeQueries(unittest.TestCase):
    def test_small_residual_large_gap(self):
        r = exchange.query(Q(1, 4000000))
        self.assertEqual(r["active"], (Q(4000001, 2000000), Q(13999999, 4000000),
                                       Q(13999999, 4000000)))
        self.assertEqual(r["residual"], (Q(-1, 1000000), Q(1, 2000000), Q(1, 2000000)))
        self.assertEqual(r["maxResidual"], Q(1, 1000000))
        self.assertEqual(r["minimumK"], 8000000)
        self.assertEqual(r["gap"], Q(2000001, 2000000))
        self.assertEqual(r["terminalGap"], r["gap"])
        self.assertEqual(r["pairRadius"], Q(2000001, 4000000))

    def test_nonunique_limit_and_upper_endpoint(self):
        zero = exchange.query(0)
        self.assertIsNone(zero["minimumK"])
        self.assertEqual(zero["active"], (2, Q(7, 2), Q(7, 2)))
        self.assertEqual(zero["residual"], (0, 0, 0))
        self.assertEqual(zero["pairRadius"], Q(1, 2))
        self.assertIn("nonunique", exchange.report(zero))
        self.assertIn("no finite K", exchange.report(zero))
        self.assertEqual(exchange.query(Q(1, 2))["active"], (3, 3, 3))

    def test_initial_and_wall_traces(self):
        points = [(0, Q(1, 2), 0, Q(-3, 4))]
        for j in range(3):
            for sign in (-1, 1):
                xyz = [0, 0, 0]
                xyz[j] = sign
                points.append((1, *xyz))
        for point in points:
            r = exchange.query(Q(1, 4), *point)
            self.assertEqual(r["active"], r["stopped"])
            self.assertEqual(r["stopped"], (1, 4, 4))
            self.assertEqual(r["residual"], (0, 0, 0))

    def test_interior(self):
        # At this point beta = (3/4)(8/9)(15/16) = 5/8.
        for d in (0, Q(1, 1000000), Q(1, 2)):
            r = exchange.query(d, Q(1, 2), Q(-1, 2), Q(1, 3), Q(1, 4))
            self.assertEqual(r["gap"] + d*d, (d + Q(5, 32))**2)
            self.assertEqual(r["residual"], (Q(-5, 4)*d, Q(5, 8)*d, Q(5, 8)*d))
            self.assertEqual(sum(r["residual"]), 0)
            self.assertEqual(sum(r["active"]), 9)

    def test_sharp_intervals(self):
        r = exchange.query(Q(1, 4))
        self.assertEqual(r["energyRange"], ((1, Q(5, 2)), (Q(13, 4), 4), (Q(13, 4), 4)))
        self.assertEqual(r["powerRange"], ((0, 5), (Q(-5, 2), 0), (Q(-5, 2), 0)))
        mid = (Q(7, 4), Q(29, 8), Q(29, 8))
        self.assertEqual(exchange.worst_errors(r["energyRange"], mid),
                         (r["pairRadius"], Q(3, 8), Q(3, 8)))
        self.assertEqual(exchange.worst_errors(r["powerRange"], (6, -1, 1)),
                         (6, Q(3, 2), Q(7, 2)))
        with self.assertRaises(ValueError):
            exchange.worst_errors(r["powerRange"], (1, 2))
        with self.assertRaises(TypeError):
            exchange.worst_errors(r["energyRange"], (1.1, 4, 4))
        wall = exchange.query(0, 1, 0, 0, -1)
        self.assertEqual(wall["powerRange"], ((0, 0),) * 3)
        self.assertEqual(wall["energyRange"], ((1, 1), (4, 4), (4, 4)))

    def test_command(self):
        cmd = [sys.executable, "-B", str(Path(exchange.__file__))]
        run = subprocess.run(cmd + ["1/4", "--point", ".5", "-1/2", "0", "0"],
                             check=True, text=True, capture_output=True)
        self.assertIn("(1/2, -1/2, 0, 0)", run.stdout)
        self.assertIn("(-3/8, 3/16, 3/16)", run.stdout)
        self.assertIn("33/256", run.stdout)
        self.assertIn("two paths only", run.stdout)
        self.assertIn("under the active law", run.stdout)
        self.assertIn("Minimax radius (Section 10 class)", run.stdout)
        for args in (["-1"], ["0.501"], ["1/0"], ["nan"], ["0", "--point", "0", "0"],
                     ["0", "--point", "1.01", "0", "0", "0"],
                     ["0", "--point", "1", "0", "-4/3", "0"]):
            run = subprocess.run(cmd + args, text=True, capture_output=True)
            self.assertEqual(run.returncode, 2, args)
            self.assertFalse(run.stdout)
        with self.assertRaises(TypeError):
            exchange.query(0.1)


if __name__ == "__main__":
    unittest.main()
