"""Rational endpoint and display checks for WP 49."""
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import drive
else:
    import drive


class DriveTests(unittest.TestCase):
    def assert_contains(self, interval, value):
        self.assertLessEqual(interval[0], value)
        self.assertLessEqual(value, interval[1])

    def assert_band(self, band, low, high):
        p, q = band["lower"], band["upper"]
        self.assert_contains(p, low)
        self.assert_contains(q, high)
        self.assert_contains(band["radius"], (high-low)/2)
        self.assertEqual(band["radius"][0], max(0, (q[0]-p[1])/2))
        self.assertEqual(band["cover_radius"], (q[1]-p[0])/2)
        self.assertEqual(band["cover_center"], (p[0]+q[1])/2)
        for value in (low, high):
            self.assertLessEqual(abs(value-band["cover_center"]), band["cover_radius"])
        self.assertLessEqual(band["cover_radius"] - band["radius"][0],
                             ((p[1]-p[0]) + (q[1]-q[0]))/2)

    def test_sonic_limit_and_bisection_tie(self):
        self.assertEqual(drive.pressure(1), Q(1, 2))
        self.assertEqual(drive.heat(1), 0)
        self.assertEqual(drive.pressure(2), Q(5, 2))
        self.assertEqual(drive.heat(2), Q(1, 2))
        self.assertEqual(drive.response(3, 2), 4)
        # At n=2 the trial is exactly Q=2. The left endpoint advances.
        self.assertEqual([drive.bisect(3, 4, n) for n in range(4)],
                         [(1, 5), (1, 3), (2, 3), (2, Q(5, 2))])
        for d in (-1, 0, Q(1, 2)):
            self.assertEqual(drive.bisect(3, d, 0), (1, 1))
            self.assertEqual(drive.bisect(3, d, 15), (1, 1))

    def test_bisection_invariants(self):
        for k in (0, Q(1, 3), 10**30):
            for d in (Q(1, 2) + Q(1, 10**60), Q(5, 2), 10**45):
                for n in (0, 1, 16, 250):
                    left, right = drive.bisect(k, d, n)
                    self.assertGreaterEqual(left, 1)
                    self.assertLessEqual(drive.response(k, left), d)
                    self.assertGreater(drive.response(k, right), d)
                    self.assertEqual(right - left, Q(d, 2**n))

    def test_corners_and_monotone_refinement(self):
        # d=4,k=3 gives Q=2. d=35/6,k=0 gives Q=3.
        bounds = {"relative_mach": (2, 3), "heat": (Q(1, 2), Q(1024, 297)),
                  "speed": (Q(-1, 2), Q(1, 2)), "position": (Q(-3, 2), Q(3, 2))}
        last = None
        for n in (0, 1, 2, 3, 12, 24, 64):
            r = drive.solve(4, Q(35, 6), 0, 3, Q(5, 2), 3, n)
            self.assertTrue(r["feasible"])
            self.assertFalse(r["singleton"])
            self.assertEqual(set(r["bands"]), set(bounds))
            for name, band in r["bands"].items():
                self.assertTrue(band["lower_attained"] and band["upper_attained"])
                self.assert_band(band, *bounds[name])
                self.assertEqual(band["radius"][1], band["cover_radius"])
                if last:
                    for key in ("lower", "upper", "radius"):
                        for value in band[key]:
                            self.assert_contains(last[name][key], value)
            last = r["bands"]

    def test_exact_signs_despite_coarse_brackets(self):
        for mach, signs in [(0, ("negative",)), (1, ("negative",)),
                            (2, ("negative", "zero")), (Q(5, 2), ("negative", "zero", "positive")),
                            (3, ("zero", "positive")), (10**30, ("positive",))]:
            r = drive.solve(4, Q(35, 6), 0, 3, mach, 0, 0)
            self.assertEqual(r["speed_signs"], signs)
        self.assertEqual(drive.solve(4, 4, 3, 3, 2, 1, 0)["speed_signs"], ("zero",))

    def test_empty_and_open_sonic_endpoint(self):
        for hi in (-1, 0, Q(1, 2)):
            r = drive.solve(-2, hi, 0, 2, 1, 0, 30)
            self.assertFalse(r["feasible"])
            self.assertFalse(r["singleton"])
            self.assertEqual(r["bands"], {})
            self.assertEqual(r["speed_signs"], ())
        for lo in (Q(-1, 2), Q(1, 2)):
            r = drive.solve(lo, Q(5, 2), 0, 2, 1, 3, 48)
            self.assertEqual(r["speed_signs"], ("negative",))
            for name, endpoints in [("relative_mach", (1, 2)), ("heat", (0, Q(1, 2))),
                                    ("speed", (-1, 0)), ("position", (-3, 0))]:
                band = r["bands"][name]
                self.assert_band(band, *endpoints)
                self.assertEqual(band["lower_attained"], name in {"speed", "position"})
                self.assertEqual(band["upper_attained"], name in {"relative_mach", "heat"})
        zero = drive.solve(0, 2, 0, 0, 1, 0, 0)["bands"]["position"]
        self.assert_band(zero, 0, 0)
        self.assertTrue(zero["lower_attained"] and zero["upper_attained"])

    def test_singleton_and_uncertain_coefficient(self):
        # Pressure alone at d=2 gives the irrational root sqrt(13)/2.
        r = drive.solve(2, 2, 0, 0, 0, 1, 16)
        self.assertTrue(r["singleton"])
        for band in r["bands"].values():
            self.assertEqual(band["lower"], band["upper"])
            self.assertEqual(band["radius"], (0, 0))
            self.assertGreater(band["cover_radius"], 0)
        p = r["bands"]["relative_mach"]["lower"]
        self.assertLess(4*p[0]**2, 13)
        self.assertGreater(4*p[1]**2, 13)
        r = drive.solve(2, 2, 0, Q(1, 1000), 0, 1, 30)
        self.assertFalse(r["singleton"])
        self.assertGreater(r["bands"]["relative_mach"]["radius"][0], 0)

    def test_nearly_sonic_positive_width(self):
        lo, hi = 1+Q(1, 10**50), 1+Q(1, 10**49)
        args = (drive.pressure(lo), drive.pressure(hi), 0, 0, 1, Q(1, 10**60))
        rough = drive.solve(*args, 8)["bands"]["relative_mach"]
        self.assertTrue(rough["lower_attained"])
        self.assertEqual(rough["lower"][0], 1)
        self.assertEqual(rough["radius"][0], 0)
        bands = drive.solve(*args, 220)["bands"]
        self.assert_band(bands["relative_mach"], lo, hi)
        self.assert_band(bands["heat"], drive.heat(lo), drive.heat(hi))
        self.assert_band(bands["position"], (1-hi)/10**60, (1-lo)/10**60)
        self.assertTrue(all(band["radius"][0] > 0 for band in bands.values()))

    def test_reject_invalid_arguments_before_empty_result(self):
        args = [0, 0, 0, 0, 0, 0, 0]
        for i in range(len(args)):
            for invalid in (True, 1.0, float("inf"), float("nan"), "0", None):
                with self.assertRaises(TypeError):
                    drive.solve(*args[:i], invalid, *args[i+1:])
        for i, value in enumerate((1, -1, -1, -1, -1, -1, -1)):
            with self.assertRaises(ValueError):
                drive.solve(*args[:i], value, *args[i+1:])
        for invalid in ((-1, 1, 0), (0, 0, -1)):
            with self.assertRaises(ValueError):
                drive.bisect(*invalid)
        with self.assertRaises(TypeError):
            drive.bisect(1, 1, Q(1))
        with self.assertRaises(ValueError):
            drive.heat(0)

    def test_outward_display(self):
        for value in (Q(0), Q(1, 3), Q(10**15 - 1, 10**15), Q(10**16 - 1),
                      Q(10**90, 3), Q(1, 10**90), Q(120), Q(1, 10000)):
            for x in (value, -value):
                low, high = (Q(drive._outward(x, up)) for up in (False, True))
                self.assert_contains((low, high), x)
                self.assertLessEqual(high-low, abs(x)/10**11)
        result = drive.solve(2, 3, Q(1, 2), 2, Q(1, 10), 3, 96)
        for name, band in result["bands"].items():
            line, = (s for s in drive.report(result).splitlines() if s.startswith(drive.LABELS[name]))
            center, radius = map(Q, line.split("    ")[-1].split(" +/- "))
            self.assertLessEqual(center-radius, band["lower"][0])
            self.assertGreaterEqual(center+radius, band["upper"][1])

    def test_command(self):
        cmd = [sys.executable, "-B", str(Path(drive.__file__))]
        args = ["2", "3", "--k", "1/2", "2", "--mach", ".1", "--time", "3", "--steps", "24"]
        run = subprocess.run(cmd + args + ["--json"], check=True, text=True, capture_output=True)
        data = json.loads(run.stdout)
        self.assertEqual(data["mach"], "1/10")
        self.assertEqual(data["coefficient"], ["1/2", "2"])
        self.assertEqual(data["steps"], 24)
        self.assertEqual(data["speed_signs"], ["negative"])
        p = data["bands"]["relative_mach"]["lower"]
        self.assertTrue(all(isinstance(x, str) for x in p))
        self.assertEqual(tuple(map(Q, p)), drive.bisect(2, 2, 24))
        run = subprocess.run(cmd + ["-1/2", "1e0"], check=True, text=True, capture_output=True)
        self.assertIn("open", run.stdout)
        run = subprocess.run(cmd + ["-1e-3", "1/2"], check=True, text=True, capture_output=True)
        self.assertIn("No compressive shock", run.stdout)
        for bad in (["nan", "2"], ["1", "inf"], ["1/0", "2"], ["2", "1"], ["1", "2", "--k", "-1/2", "0"],
                    ["1", "2", "--steps", "2.0"], ["1", "2", "--mach", "-1/2"], ["1", "2", "--time", "-1"]):
            run = subprocess.run(cmd + bad, text=True, capture_output=True)
            self.assertEqual(run.returncode, 2, bad)
            self.assertFalse(run.stdout)
            self.assertNotIn("Traceback", run.stderr)


class JointTests(unittest.TestCase):
    sample = (2, 3, Q(1, 2), 2, Q(1, 1000))
    command = [sys.executable, "-B", str(Path(drive.__file__))]

    def test_lean_sample_and_legacy_compatibility(self):
        c = drive.solve_joint(*self.sample)
        # Rat values from solveJoint (1/2) 2 2 3 (1/1000).
        self.assertEqual(c["steps"], 19)
        self.assertEqual(c["estimate"], Q(519641363227, 274877906944))
        self.assertEqual(c["coefficient"], Q(1, 2))
        self.assertEqual(c["inner_rate"], (Q(144605, 262144), Q(1156841, 2097152)))
        for steps in (0, 5, 32, 96):
            args = (*self.sample[:4], 1, 3, steps)
            result = drive.solve(*args, joint=self.sample[-1])
            self.assertEqual(result.pop("joint"), c)
            self.assertEqual(result, drive.solve(*args))

    def test_joint_on_known_true_endpoints(self):
        # Include an open sonic end, a point reading with uncertain k,
        # dyadic ties, and a range invisible to binary floating point.
        for L, H, a, b in ((1, 2, 0, 3), (2, 3, 0, 3), (2, 3, 0, Q(20, 3)),
                           (Q(3, 2), 5, 1, 1), (2, 2+Q(1, 10**30), 3, 3)):
            l, u = drive.response(b, L), drive.response(a, H)
            self.assertLessEqual(l, u)
            for eps in (Q(10), Q(1, 10**8)):
                with self.subTest(L=L, H=H, eps=eps):
                    c = drive.solve_joint(l, u, a, b, eps)
                    t, s = c["rate"]
                    y, k, d = c["estimate"], c["coefficient"], c["reading"]
                    self.assertTrue(L < y < H and a <= k <= b and l <= d <= u)
                    self.assertEqual(drive.response(k, y), d)
                    self.assertEqual(drive.heat(y), c["heat"])
                    for key in ("rate", "optimal", "optimal_heat"):
                        self.assertLess(c[key][1]-c[key][0], eps)
                    for f in (lambda x: x, drive.heat):
                        worst = max(f(y)-f(L), f(H)-f(y))
                        self.assertLessEqual(worst, s*(f(H)-f(L)))
                    # The true rate is the root of a strictly increasing
                    # crossing on [L,H]. Check all three intervals there.
                    def crossing(r):
                        return drive.heat(L+r*(H-L)) - (1-r)*drive.heat(H) - r*drive.heat(L)

                    self.assertLessEqual(crossing(t), 0)
                    self.assertGreaterEqual(crossing(s), 0)
                    for x, h in zip(c["optimal"], c["optimal_heat"]):
                        self.assertEqual(h, drive.heat(x))
                    self.assertLessEqual(c["optimal"][0], L+t*(H-L))
                    self.assertLessEqual(L+s*(H-L), c["optimal"][1])

    def test_empty_singleton_and_open_lower_end(self):
        eps = Q(1, 100000)
        for args in ((0, Q(1, 2), 0, 2), (2, 2, 0, 0), (4, 4, 3, 3)):
            result = drive.solve(*args, 2, 1, 8, joint=eps)
            self.assertIsNone(result["joint"])
            self.assertTrue(drive.verify_joint(*args, eps, None))
            self.assertFalse(drive.verify_joint(*args, eps, {}))
            expected = "No joint rate" if result["feasible"] else "No compressive shock"
            self.assertIn(expected, drive.report(result))
        for l in (-8, Q(1, 2)):
            result = drive.solve(l, Q(1, 2)+Q(1, 10**50), 0, 0, 1, 0, 0, joint=eps)
            self.assertFalse(result["bands"]["relative_mach"]["lower_attained"])
            c = result["joint"]
            self.assertEqual(c["lower"], (1, 1))
            self.assertGreater(c["estimate"], 1)
            self.assertGreater(c["rate"][0], Q(682, 1000))
            self.assertLess(c["rate"][1], Q(683, 1000))

    def test_validation_and_tamper_detection(self):
        for invalid in (True, 0.125, float("nan"), "0.1", None):
            with self.assertRaises(TypeError):
                drive.solve_joint(0, 0, 0, 0, invalid)
        for args in ((0, 0, 0, 0, 0), (0, 1, 0, 0, -1), (2, 1, 0, 0, 1),
                     (1, 2, 2, 1, 1), (1, 2, -1, 0, 1)):
            with self.assertRaises(ValueError):
                drive.solve_joint(*args)
        c = drive.solve_joint(*self.sample)
        with patch.object(drive, "bisect", side_effect=AssertionError), \
                patch.object(drive, "_rate_bisect", side_effect=AssertionError):
            self.assertTrue(drive.verify_joint(*self.sample, c))
        self.assertFalse(drive.verify_joint(*self.sample, None))
        self.assertFalse(drive.verify_joint(2, 4, *self.sample[2:], c))
        self.assertFalse(drive.verify_joint(*self.sample, dict(c, coefficient=0.5)))
        for key, field in c.items():
            missing = c.copy()
            del missing[key]
            self.assertFalse(drive.verify_joint(*self.sample, missing), key)
            if isinstance(field, tuple):
                variants = ((field[0],), (field[0]+1, field[1]), (field[0], field[1]+1))
            else:
                variants = (field+1,)
            for changed in variants:
                self.assertFalse(drive.verify_joint(*self.sample, {**c, key: changed}), key)

    def test_outward_joint_display(self):
        for eps in (Q(1, 1000), Q(1, 10**25), Q(1, 10**50)):
            c = drive.solve_joint(*self.sample[:4], eps)
            for key in ("rate", "optimal", "optimal_heat", "estimate", "heat", "coefficient", "reading"):
                pair = c[key] if isinstance(c[key], tuple) else (c[key], c[key])
                text = drive._interval(pair, eps)
                numbers = list(map(Q, text.strip("[]").split(", ")))
                self.assertLessEqual(numbers[0], pair[0])
                self.assertLessEqual(pair[1], numbers[-1])
                self.assertLess(numbers[-1]-numbers[0], eps)
        self.assertEqual(drive._integer_text(-10**4900-111), "-1" + "0"*4897 + "111")

    def test_command(self):
        args = ["2", "3", "--k", "1/2", "2", "--joint", "1e-3", "--steps", "0"]
        run = subprocess.run(self.command + args, check=True, capture_output=True, text=True)
        self.assertIn("joint steps = 19", run.stdout)
        self.assertIn("minimum rate    [0.551609931355, 0.55163645261]", run.stdout)
        run = subprocess.run(self.command + args + ["--json"], check=True, capture_output=True, text=True)
        data = json.loads(run.stdout)
        self.assertEqual(data["steps"], 0)
        c = {k: tuple(map(Q, v)) if isinstance(v, list) else v if k == "steps" else Q(v)
             for k, v in data["joint"].items()}
        self.assertTrue(drive.verify_joint(*self.sample, c))
        # A near-sonic example exceeds Python's default integer display limit.
        extreme = ["1/2", "0.5"+"0"*48+"1", "--joint", "1e-5", "--json"]
        run = subprocess.run(self.command + extreme, check=True, capture_output=True, text=True)
        self.assertGreater(len(json.loads(run.stdout)["joint"]["optimal_heat"][1].split("/")[1]), 4300)
        for invalid in ("0", "-1/8", "inf", "1/0"):
            run = subprocess.run(self.command + ["0", "0", "--joint", invalid],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
            self.assertFalse(run.stdout)
            self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
