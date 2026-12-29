"""Independent checks for irregular-time heat intervals."""
import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from heat_interval import number, outer, power, predict


class Bounds(unittest.TestCase):
    def test_integer_witnesses(self):
        rng = Random(237)
        bases = [Q(0), Q(1), Q(1, 2**400), 1 - Q(1, 2**400)]
        bases += [Q(rng.randrange(997), 997) for _ in range(40)]
        ratios = [Q(1, 3), Q(5, 2), Q(7), Q(1, 23), Q(13, 9), Q(101, 7)]
        for x in bases:
            for r in ratios:
                lo, hi = power(x, r)
                self.assertTrue(0 <= lo <= hi <= 1)
                # Clear the exponent denominator. This uses only integers.
                y = x ** r.numerator
                self.assertLessEqual(lo ** r.denominator, y)
                self.assertLessEqual(y, hi ** r.denominator)
                self.assertLess(hi - lo, Q(1, 2**90))
                if x > 0 and r > 1:
                    limit = outer(x, Q(1), r)
                    self.assertLessEqual(limit ** r.denominator * y, x ** r.denominator)

    def test_extreme_ratios(self):
        k = 10**100
        lo, hi = power(1 - Q(1, k), Q(k))
        self.assertTrue(Q(36, 100) < lo <= hi < Q(37, 100))
        lo, hi = power(Q(1, 2), Q(1, k))
        self.assertTrue(1 - Q(1, 2**90) < lo <= hi <= 1)
        self.assertLessEqual(predict([("1e-70", "0.5", 0)], "1e70")["upper"], 1)

    def test_exact_cases(self):
        def check(samples, t, lo, hi, e=1):
            ans = predict(samples, t, e)
            self.assertEqual((ans["lower"], ans["upper"]), (lo, hi))
            self.assertEqual((ans["midpoint"], ans["radius"]), ((lo + hi)/2, (hi - lo)/2))

        check([], 0, Q(0), Q(0))
        check([], 7, Q(0), Q(1))
        check([(0, "1/4", ".25")], 7, Q(0), Q(1))
        check([(1, "1/2", 0)], 2, Q(1, 2), Q(3, 4))
        check([(2, "3/4", 0)], 1, Q(1, 2), Q(3, 4))
        check([(1, 5, 0)], 2, Q(5), Q(15, 2), 10)
        check([(4, "3/5", 0), (3, "1/2", 0)], 6,
              Q(12760020144408374281761681, 17256142723000000000000000), Q(93, 125))
        # R(2) <= (1/2)^(2/3) uses times 0 and 3. The reversed pair
        # 4,3 gives R(2) >= 5/8. Check both endpoints independently.
        back = predict([(4, "3/5", 0), (3, "1/2", 0)], 2)
        self.assertEqual(back["upper"], Q(3, 8))
        self.assertEqual(back["upper_times"], [3, 4])
        self.assertEqual(back["lower_times"], [0, 3])
        self.assertTrue(Q(1, 4) <= (1 - back["lower"])**3 < Q(1, 4) + Q(1, 2**90))
        check([(4, "3/5", ".1"), (4, ".7", ".05")], 4, Q(13, 20), Q(7, 10))

    def test_three_four_six(self):
        # Independent rational solutions of the mass, third and fourth
        # moment equations for the same nodes as in heat_interval.lean.
        x0, x3 = Q(1, 1024), 1 - Q(1, 2**32)
        heats = []
        for x in (Q(12132817, 40000000), Q(49, 50)):
            # Eliminate the first unknown using the fourth-minus-third
            # equation after subtracting x0 times the third equation.
            f = Q(1, 2) - x0**3
            g = Q(49, 100) - x0/2
            a, b = x**3 - x0**3, x3**3 - x0**3
            c, d = x**3*(x - x0), x3**3*(x3 - x0)
            p = (f*d - b*g) / (a*d - b*c)
            q = (g - c*p) / d
            self.assertTrue(p > 0 and q > 0 and p + q < 1)
            y = [1-(1-p-q)*x0**i-p*x**i-q*x3**i for i in (3, 4, 6)]
            self.assertEqual(y[:2], [Q(1, 2), Q(51, 100)])
            heats.append(y[2])
        self.assertGreater(heats[1] - heats[0], Q(15450761, 10**9))
        for dt, e in [(Q(1), Q(1)), (Q(1, 63), Q(10, 7)), (Q(101, 97), Q(10**12))]:
            out = predict([(3*dt, e/2, 0), (4*dt, 51*e/100, 0)], 6*dt, e)
            self.assertEqual(out["support"], Q(30332, 100000))
            self.assertGreater(out["lower"], e * Q("0.513953237"))
            self.assertEqual(out["upper"], e * Q("0.529404"))
            self.assertLess(out["radius"], e * Q("0.0077253815"))
            self.assertTrue(out["lower"] <= e*heats[0] < e*heats[1] <= out["upper"])
        # A tighter upper bound on Q(3) and lower bound on Q(4) can
        # also be recovered from two independent one-sided extremes.
        noisy = predict([(3, ".49", ".01"), (4, ".52", ".01")], 6)
        self.assertEqual(noisy["lower"], predict([(3, ".5", 0), (4, ".51", 0)], 6)["lower"])

    def test_generated_data(self):
        # Exact solutions sampled on different small rational time scales.
        # The predictor only receives the noisy readings and the cap.
        rng = Random(1942)
        for _ in range(120):
            n = rng.randint(1, 7)
            weights = [rng.randint(1, 30) for _ in range(n)]
            xs = [Q(rng.randint(1, 20), 20) for _ in weights]
            e = sum(weights) + rng.randint(0, 10)
            dt = Q(rng.randint(1, 20), rng.randint(1, 100))

            def heat(j, weights=weights, xs=xs):
                return sum(w*(1-x**j) for w, x in zip(weights, xs))

            j = rng.randint(0, 30)
            data = []
            for k in rng.sample(range(25), rng.randint(1, 6)):
                err = Q(rng.randint(0, 4), 100)
                data.append((dt*k, heat(k) + rng.choice([-1, 0, 1])*err, err))
            out = predict(data, dt*j, e)
            self.assertTrue(0 <= out["lower"] <= heat(j) <= out["upper"] <= e)
            self.assertLessEqual(abs(heat(j) - out["midpoint"]), out["radius"])
            self.assertEqual(out, predict(reversed(data), dt*j, e))

    def test_rejections(self):
        for value in [0.1, True, "1/0", "NaN", "inf", "1e100000", "1" * 129]:
            with self.assertRaises(ValueError):
                number(value)
        for data in [[(1, "0.5", -1)], [(-1, 0, 0)], [(0, 1, 0)], [(1, 1, 0)],
                     [(1, 2, 0)], [(1, "-.5", 0)], [(1, ".6", 0), (1, ".5", 0)],
                     [(1, ".5", 0), (2, ".4", 0)], [(1, ".5", 0), (2, ".8", 0)]]:
            with self.assertRaises(ValueError):
                predict(data, 2)
        for target, energy in [(-1, 1), (0, 0), (1, -1)]:
            with self.assertRaises(ValueError):
                predict([], target, energy)

    def test_cli(self):
        path = Path(__file__).with_name("heat_interval.py")
        cmd = [sys.executable, "-B", "-W", "error", str(path), "--target", "1.125",
               "--sample", ".75", ".5", ".01", "--sample", "2.5", ".7", ".01"]
        out = json.loads(subprocess.check_output(cmd, text=True))
        self.assertEqual(out["lower_times"], ["3/4", "5/2"])
        self.assertEqual(out["upper_times"], ["0", "3/4"])
        self.assertTrue(Q(".54160") < Q(out["lower"]) < Q(".54161"))
        self.assertTrue(Q(".657") <= Q(out["upper"]) < Q(".65701"))
        self.assertLess(Q(out["radius"]), Q(".05770"))
        self.assertTrue(all(Q(x) >= 0 for x in out["approximate"].values()))
        for value in ("-1e-2", "-1/100", "-.01"):
            near_zero = cmd[:5] + ["--target", "2", "--sample", "1", value, ".02"]
            bounds = json.loads(subprocess.check_output(near_zero, text=True))
            self.assertEqual((bounds["lower"], bounds["upper"]), ("0", "199/10000"))


if __name__ == "__main__":
    unittest.main()
