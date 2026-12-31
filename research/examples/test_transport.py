"""Independent rational checks of WP 50, including executable Lean outputs."""
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import transport as tr
else:
    import transport as tr


def reference_profile(n, D, d, a, r, forward):
    """Literal Fraction version of widen, slopes and step, no scaled state."""

    def positive(x):
        return max(0, x) if forward else x

    def speed(j, k):
        return a*j/(1+k*k)**2

    def root(value, up):
        active = min(1, max(0, value))
        return Q(isqrt((D*D*(d*d+active)) // 1) + up, D)

    def cut(value):
        return min(1, max(0, 2-4*value))

    low = high = Q(0)
    for t in range(n):
        j, k = Q(t, n), Q(t+1, n)
        left = low + (k-j)*min(0, positive(r))
        right = high + (k-j)*max(0, positive(speed(k, j)*Q(9, 16)+r))
        lower = positive(speed(j, k)*root(left, 0)*cut(right)+r)
        upper = positive(speed(k, j)*root(right, 1)*cut(left)+r)
        low = Q((D*(low + (k-j)*lower)) // 1, D)
        high = Q((D*(high + (k-j)*upper)) // 1 + 1, D)
    return low, high


class TransportTests(unittest.TestCase):
    def test_closed_forms(self):
        # All branch comparisons include equality at rational breakpoints.
        for forward, d, r, value in (
                (True, Q(1, 100), Q(1, 300), Q(29, 1600)),
                (False, Q(1, 100), Q(1, 300), Q(91, 4800)),
                (True, Q(1, 4), Q(1, 4), Q(1, 4)),
                (False, Q(1, 4), Q(1), Q(65, 64)),
                (False, Q(1, 32), Q(1, 128), Q(3, 128)),
                (False, Q(1, 10), Q(1), Q(65, 64)),
                (True, Q(1, 100), Q(7, 2000), Q(29, 1600)),
                (True, Q(1, 8), Q(0), Q(0)),
                (False, Q(1, 10**128), Q(0), Q(0))):
            with self.subTest(d=d, r=r, forward=forward), \
                    patch.object(tr, "_grid", side_effect=AssertionError):
                out = tr.solve(d, r, Q(1, 10**80), forward=forward, max_cells=0)
                self.assertEqual(out["status"], "exact")
                self.assertEqual(out["cells"], 0)
                self.assertEqual(out["bounds"], (value, value))
                self.assertEqual(out["middle"], value)
                self.assertEqual(out["width"], 0)

    def test_closed_just_outside(self):
        tiny = Q(1, 10**30)
        for mode, d, r in (
                (False, Q(1, 32), Q(1, 128)-tiny),
                (False, Q(1, 32), Q(1, 128)+tiny),
                (True, Q(1, 4), Q(1, 4)-tiny),
                (True, Q(1, 100), Q(7, 2000)+tiny),
                (True, Q(1, 100), Q(1, 320)),
                (False, Q(1, 10)-tiny, Q(1)),
                (False, Q(1, 4), Q(1, 2))):
            out = tr.solve(d, r, 1, forward=mode, max_cells=0)
            self.assertEqual(out["status"], "budget")
            self.assertIsNone(out["bounds"])

    def test_scaled_trajectory(self):
        rng = random.Random(50)
        cases = [(1, 1, Q(1, 4), 0, Q(0)), (4, 17, Q(1, 8), 3, Q(-1, 4)),
                 (5, 100, Q(1, 8), 5, Q(1, 2)), (3, 32, Q(1, 8), 2, Q(5, 2))]
        for _ in range(100):
            n = rng.randint(1, 9)
            cases.append((n, rng.randint(1, 10**6), Q(rng.randint(1, 1000), 4000),
                          rng.randint(0, n), Q(rng.randint(-900, 900), 1139)))
        for n, denom, d, i, r in cases:
            for forward in (True, False):
                expected = reference_profile(n, denom, d, Q(i, n), r, forward)
                got = tr._evolve(tr._speeds(n), denom, d, i, r, forward)
                self.assertEqual(expected, got, (n, denom, d, i, r, forward))

    def test_forward_extra(self):
        args = Q(1, 100), Q(1, 500), Q(1, 100)
        out = tr.solve(*args, extra=Q(1, 750))
        self.assertEqual(out["effective_tolerance"], Q(1, 300))
        self.assertEqual(out["bounds"], (Q(29, 1600),)*2)
        for rad in (Q(1, 8), Q(1, 4), Q(1, 128)):
            self.assertEqual(tr.solve(Q(1, 16), rad/3, Q(1, 50), extra=2*rad/3)["bounds"],
                             tr.solve(Q(1, 16), rad, Q(1, 50))["bounds"])

    def test_strict_width_and_budget(self):
        d, r = Q(1, 16), Q(1, 128)
        out = tr.solve(d, r, 1)
        width = out["width"]
        self.assertEqual(out["cells"], 8)
        for budget in (8, 9, 15):
            o = tr.solve(d, r, width, max_cells=budget)
            self.assertEqual(o["status"], "budget")
            self.assertEqual(o["bounds"], out["bounds"])
            self.assertEqual(o["next_cells"], 16)
            self.assertNotIn("Midpoint error", tr.report(o))
        o = tr.solve(d, r, width)
        self.assertGreater(o["cells"], 8)
        self.assertLess(o["width"], width)
        o = tr.solve(d, r, Q(1, 10**100), max_cells=31)
        self.assertEqual(o["cells"], 16)
        self.assertEqual(o["bounds"], tr.mixed((d, d), (r, r), 16))
        self.assertEqual(o["status"], "budget")
        self.assertEqual(o["next_cells"], 32)
        o = tr.solve(d, r, width, max_cells=7)
        self.assertEqual(o["status"], "budget")
        self.assertIsNone(o["width"])
        self.assertIsNone(o["middle"])
        self.assertIn("No enclosure", tr.report(o))

    def test_interval_inputs(self):
        d0, d1, r0, r1 = map(Q, ("1/16", "1/15", "1/128", "1/120"))
        # TransportGrid.mixed false 100000000 32 32 ...
        self.assertEqual(tr.mixed((d0, d1), (r0, r1), 32, forward=False, denominator=10**8),
                         (Q(699679013, 76800000000), Q(10947871, 400000000)))
        for mode in (False, True):
            lo, hi = tr.mixed((d0, d1), (r0, r1), 16, forward=mode)
            for d in (d0, (d0+d1)/2, d1):
                for r in (r0, (r0+r1)/2, r1):
                    l, h = tr.mixed((d, d), (r, r), 16, forward=mode)
                    self.assertTrue(lo <= l <= h <= hi)

    def test_lean_evaluations(self):
        # #eval Kasumi.TransportGrid.compute <forward> <d> <r> <width>
        cases = [
            (True, 16, "1/128", 100, 64, "3084545/268435456", "5292905/268435456"),
            (False, 16, "1/128", 100, 64, "3084545/268435456", "5292905/268435456"),
            (False, 4, "1/2", 50, 32, "2145447/4194304", "35066595/67108864"),
            (True, 8, "1/5", 50, 16, "919/4096", "497683/2097152"),
            (False, 8, "1/5", 50, 64, "33154993/134217728", "69400901/268435456"),
            (True, 80, "1/7", 10, 8, "3775709/20971520", "2550923/10485760"),
            (False, 80, "1/7", 10, 8, "3775709/20971520", "675483/2621440"),
            (True, 25, "5/21", 100, 16, "101407/409600", "26047/102400"),
            (False, 25, "5/21", 100, 128, "8215894869/26843545600", "2046189/6553600"),
            (True, 32768, "1/163840", 50, 64, "2673/134217728", "931979/67108864"),
            (True, 100000, "1/500000", 100, 128, "7461919/838860800000",
             "30083870767/3355443200000"),
            (True, 5, "1/8", 100, 64, "101640873/671088640", "216684891/1342177280"),
            (False, 5, "1/8", 100, 64, "101640873/671088640", "216684891/1342177280"),
            (True, 8, "1/128", 32, 16, "1/128", "285983/8388608"),
        ]
        for forward, inv_d, r, inv_width, n, l, h in cases:
            with self.subTest(d=inv_d, r=r, forward=forward):
                width = Q(1, inv_width)
                out = tr.solve(Q(1, inv_d), Q(r), width, forward=forward)
                self.assertEqual(out["status"], "enclosed")
                self.assertEqual(out["cells"], n)
                self.assertEqual(out["bounds"], (Q(l), Q(h)))
                self.assertLess(out["width"], width)
                self.assertEqual(out["middle"], (Q(l)+Q(h))/2)
        self.assertEqual(tr.mixed((Q(1, 7), Q(1, 5)), (Q(1, 100), Q(1, 8)), 7,
                                  denominator=997),
                         (Q(7, 997), Q(343999, 1563296)))
        self.assertEqual(tr.mixed((Q(1, 4096), Q(1, 16)), (0, Q(2, 3)), 3,
                                  forward=False, denominator=1000),
                         (0, Q(1883267, 2048000)))
        self.assertEqual(tr.mixed((Q(1, 9),)*2, (Q(1, 4),)*2, 8),
                         (Q(1, 4), Q(67, 256)))
        self.assertEqual(tr.mixed((Q(1, 9),)*2, (Q(1, 4),)*2, 8, forward=False),
                         (Q(1691983, 6291456), Q(13955117, 37748736)))

    def test_outward_display(self):
        coarse = tr.solve(Q(1, 16), Q(1, 128), 1)
        for out in (tr.solve(Q(1, 16), Q(1, 128), coarse["width"]+Q(1, 10**46)),
                    tr.solve(Q(1, 100), Q(1, 300), Q(1, 10**50), forward=False)):
            line = next(line for line in tr.report(out).splitlines()
                        if line.startswith("Least uniform radius"))
            l, h = map(Q, line.split("[", 1)[1].split("]", 1)[0].split(", "))
            self.assertTrue(l <= out["bounds"][0] <= out["bounds"][1] <= h)
            self.assertLess(h-l, out["requested_width"])

    def test_invalid_inputs(self):
        for case in ((0, 1, 1), (-1, 0, 1), (Q(1, 3), 0, 1), (Q(1, 8), -1, 1),
                     (Q(1, 8), 0, 0), (Q(1, 8), 0, -1)):
            with self.assertRaises(ValueError):
                tr.solve(*case)
        for opts in ({"max_cells": -1}, {"extra": -1}, {"forward": False, "extra": 0}):
            with self.assertRaises(ValueError):
                tr.solve(Q(1, 8), 0, 1, **opts)
        for v in (0.25, "1/4", True, None):
            with self.assertRaises(TypeError):
                tr.solve(v, 0, 1)
            with self.assertRaises(TypeError):
                tr.solve(Q(1, 8), 0, 1, max_cells=v)
            with self.assertRaises(TypeError):
                tr.mixed((Q(1, 8),)*2, (0, 1), v)
        with self.assertRaises(TypeError):
            tr.solve(Q(1, 8), 0, 1, forward=1)
        for params in [((Q(1, 8), Q(1, 9)), (1, 2), 5), ((Q(1, 4),)*2, (2, 1), 5),
                       ((Q(1, 8),)*2, (0, 0), 0)]:
            with self.assertRaises(ValueError):
                tr.mixed(*params)

    def test_singular_boundaries(self):
        # Joint decisions checked by #eval Kasumi.ThermalShadow.certify.
        for m, r, b, energy, power in [
            ("1/256", "5/256", "1/48", True, True),
            ("1/256", "5/256", "1/50", True, False),
            ("1/256", "39/2000", "1", False, True),
            ("1/16", "1/8", "1", True, True),
            ("1/16", "0", "1", False, True),
            ("1/16", "1/8", "-1", True, False),
            ("3/256", "1/20", "9/256", True, True),
            ("3/256", "1/20", "9/257", True, False),
            ("0", "1", "0", True, False),
            ("0", "0", "1", False, True),
            ("0", "1/1000000000", "1/1000000000", True, True),
            ("0", "0", "0", False, False),
        ]:
            with self.subTest(m=m, energy=r, power=b):
                answer = tr.certify(Q(m), Q(r), Q(b))
                self.assertIs(answer["energy_ok"], energy)
                self.assertIs(answer["power_ok"], power)
                self.assertIs(answer["uniform"], energy and power)
        for m in (Q(1, 15), -1):
            with self.assertRaises(ValueError):
                tr.certify(m, 1, 1)
        for v in (1.0, True, "1/32"):
            with self.assertRaises(TypeError):
                tr.certify(0, v, 1)

    def test_singular_cli(self):
        cmd = [sys.executable, "-B", str(Path(tr.__file__)), "singular"]
        for b, code in (("1/48", 0), ("1/50", 1), ("-1/48", 1)):
            run = subprocess.run(cmd+["1/256", "5/256", b, "--json"],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, code, run.stderr)
            self.assertEqual(json.loads(run.stdout)["uniform"], code == 0)
        for m in ("-1/2", "1/0", "1/15"):
            run = subprocess.run(cmd+[m, "1", "1"], capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(tr.__file__))]
        def run(*args):
            return subprocess.run(cmd+list(args), capture_output=True, text=True)
        a = run("0.01", "1/500", "1e-2", "--extra", "1/750", "--json")
        self.assertEqual(a.returncode, 0, a.stderr)
        d = json.loads(a.stdout)
        self.assertEqual(d["bounds"], ["29/1600"]*2)
        self.assertEqual(d["effective_tolerance"], "1/300")
        b = run("1/100", "1/300", "1/100", "--signed")
        self.assertEqual(b.returncode, 0, b.stderr)
        self.assertIn("91/4800", b.stdout)
        c = run("1/16", "1/128", "1e-9", "--max-cells", "8", "--json")
        self.assertEqual(c.returncode, 3)
        self.assertEqual(json.loads(c.stdout)["status"], "budget")
        e = run("1/16", "1/128", "1e-9", "--max-cells", "0")
        self.assertEqual(e.returncode, 3)
        self.assertIn("No enclosure", e.stdout)
        for args in (("1/16", "1/128", "1", "--signed", "--extra", "0"),
                     ("0", "0", "1"), ("1/8", "-1/3", "1"), ("1/8", "1", "1/0")):
            x = run(*args)
            self.assertEqual(x.returncode, 2)
            self.assertNotIn("Traceback", x.stderr)


if __name__ == "__main__":
    unittest.main()
