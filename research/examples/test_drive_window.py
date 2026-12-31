"""Independent checks for the spatial certificate of WP 49."""
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import drive, drive_window as dw
else:
    import drive
    import drive_window as dw


BOX = (Q(11, 32), 1, 0, 1, 0, 1)
EXAMPLE = (Q(5, 2), Q(35, 6), 0, 0, 3, 1, BOX, 2, 32, Q(1, 10**6))


def direct(box, n, s, p, q, h):
    """Integrate independently by partitioning the box at both fronts."""
    l, r, y0, y1, z0, z1 = box
    points = sorted({l, r} | {x for x in (s, q) if l < x < r})
    total = Q(0)
    for x, y in zip(points, points[1:]):
        mid = (x+y)/2
        f = p if mid > s else Q(1, 2)
        g = h if mid > q else Q(1, 2)
        total += abs(f-g)**n * (y-x)
    return total*(y1-y0)*(z1-z0)


class WindowTests(unittest.TestCase):
    def test_exact_lean_example(self):
        c = dw.solve(*EXAMPLE)
        self.assertTrue(dw.verify(*EXAMPLE, c))
        self.assertEqual(c["free"], (Q(14, 3),)*2)
        self.assertEqual(c["constrained"], (Q(49, 8),)*2)
        self.assertEqual(c["estimate"], Q(5, 2))
        self.assertEqual(c["reading"], 4)
        self.assertEqual(c["constrained"][0]/c["free"][0], Q(21, 16))
        self.assertIn("2.47487", dw.report(c, 2))

    def test_moving_front_clipping(self):
        rng = random.Random(370)
        for _ in range(150):
            x, y, z = (sorted(Q(rng.randint(-20, 20), 9) for _ in range(2))
                       for _ in range(3))
            box = (*x, *y, *z)
            pair = [Q(rng.randint(-16, 16), 8) for _ in range(4)]
            for order in (1, 2, 3, 7):
                self.assertEqual(dw.cost(box, order, *pair), direct(box, order, *pair))
                self.assertEqual(dw.cost(box, order, *pair), dw.cost(box, order, *pair[2:], *pair[:2]))

    def test_nth_roots(self):
        for n in (1, 2, 3, 5, 45):
            for x in (Q(0), Q(2, 3), Q(1, 2)**n, Q(10**200, 67), Q(1, 10**99)):
                for bits in (0, 16, 143):
                    l, u = dw.root_interval(x, n, bits)
                    self.assertLessEqual(l**n, x)
                    self.assertLessEqual(x, u**n)
                    self.assertLessEqual(u-l, Q(1, 1 << bits))

    def test_validation_for_rational_roots(self):
        for x in (Q(2), Q(3, 2), Q(10001, 10000), 1+Q(1, 10**18), Q(10**6)):
            for k in (0, Q(2, 5), 100):
                d = drive.response(k, x)
                for eps in (4, Q(1, 10**15)):
                    w = dw.validate(k, d, eps)
                    self.assertTrue(dw.verify_window(k, d, eps, w))
                    self.assertLessEqual(w["radius"], eps)
                    self.assertLessEqual(abs(x-w["center"]), w["radius"])
                    self.assertTrue(0 <= w["contraction"] < 1)
                    self.assertGreater(w["center"]-w["radius"], 1)
                    self.assertLessEqual(w["residual"], 4*(w["center"]-w["radius"])*w["radius"]/3)
                    for key in w:
                        self.assertFalse(dw.verify_window(k, d, eps, {**w, key: w[key]+1}))

    def test_inconsistent_and_sonic(self):
        for d in (-1, 0, Q(1, 2)):
            inputs = (-2, d, 0, 1, 2, 0, BOX, 3, 0, 1)
            cert = dw.solve(*inputs)
            self.assertEqual(cert["status"], "empty")
            self.assertTrue(dw.verify(*inputs, cert))
            with self.assertRaises(ValueError):
                dw.validate(0, d, 1)
        for width in (Q(1, 1000), Q(1, 10**35)):
            inputs = (-1, Q(1, 2)+width, 1, 2, 2, 1, (-2, 2, 1, 2, 0, 4), 2, 0, 1)
            c = dw.solve(*inputs)
            self.assertEqual(c["lower"], (1, 1))
            self.assertGreater(c["estimate"], 1)
            self.assertTrue(dw.verify(*inputs, c))

    def test_singleton_trial(self):
        inputs = (4, 4, 3, 3, 3, 1, BOX, 2, 0, EXAMPLE[-1])
        c = dw.solve(*inputs)
        self.assertTrue(dw.verify(*inputs, c))
        self.assertEqual(c["constrained"], (0, 0))
        z = c["window"]["center"]
        trial = direct(BOX, 2, 1, Q(5, 2), 3-z, drive.pressure(z))
        self.assertTrue(0 < trial <= c["trial_upper"])
        self.assertFalse(dw.verify(*inputs, dict(c, trial_upper=trial-1)))
        self.assertFalse(dw.verify(*inputs, dict(c, window=None)))

    def test_independent_verification(self):
        c = dw.solve(*EXAMPLE)
        with patch.object(drive, "bisect", side_effect=AssertionError), \
             patch.object(dw, "_estimate", side_effect=AssertionError):
            self.assertTrue(dw.verify(*EXAMPLE, c))
            for k in c:
                self.assertFalse(dw.verify(*EXAMPLE, {n: v for n, v in c.items() if n != k}))
                self.assertFalse(dw.verify(*EXAMPLE, {**c, k: 0.0}))
            for k in ("free", "constrained", "lower", "upper"):
                altered = c[k][0] + 1, c[k][1]
                self.assertFalse(dw.verify(*EXAMPLE, {**c, k: altered}))
            self.assertFalse(dw.verify(*EXAMPLE, {**c, "estimate": Q(3)}))
            self.assertFalse(dw.verify(*EXAMPLE, {**c, "reading": Q(3)}))

    def test_box_and_q_coverage(self):
        rng = random.Random(49)
        for _ in range(40):
            m, t, a, da = [Q(rng.randrange(13), 5) for _ in range(4)]
            L, H = sorted({Q(1)+Q(rng.randrange(1, 17), 9), Q(3)+Q(rng.randrange(9), 7)})
            n = rng.randrange(1, 7)
            box = (-1, 2, 0, 4, 4, 7)
            inputs = (drive.response(a, L), drive.response(a+da, H), a, a+da, m, t, box, n, 6, 1)
            c = dw.solve(*inputs)
            self.assertTrue(dw.verify(*inputs, c))
            self.assertLessEqual(c["free"][0], c["free"][1])
            self.assertLessEqual(c["constrained"][0], c["constrained"][1])
            for y in (L, (L+H)/2, H):
                z = c["estimate"]
                v = direct(box, n, (m-y)*t, drive.pressure(y), (m-z)*t, drive.pressure(z))
                self.assertLessEqual(v, c["constrained"][1])

    def test_reject_invalid(self):
        for value in (1.0, True, "1"):
            with self.assertRaises(TypeError):
                dw.validate(value, 4, 1)
            with self.assertRaises(TypeError):
                dw.root_interval(1, value)
        for args in ((-1, 4, 1), (1, 4, 0)):
            with self.assertRaises(ValueError):
                dw.validate(*args)
        for box in ((0, 1), (0, 1, 2, 1, 0, 1)):
            with self.assertRaises(ValueError):
                dw.cost(box, 2, 0, 1, 1, 0)
        for k in (0, -1):
            with self.assertRaises(ValueError):
                dw.cost(BOX, k, 0, 1, 1, 0)

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(dw.__file__)), "5/2", "35/6", "--mach", "3",
               "--box", "11/32", "1", "0", "1", "0", "1"]
        def run(*args):
            return subprocess.run(cmd+list(args), capture_output=True, text=True)
        data = json.loads(run("--json").stdout)
        self.assertEqual(data["constrained"], ["49/8", "49/8"])
        self.assertIn("5/2", run().stdout)
        self.assertEqual(run("--order", "0").returncode, 2)
        self.assertEqual(run("--time", "-1/4").returncode, 2)


if __name__ == "__main__":
    unittest.main()
