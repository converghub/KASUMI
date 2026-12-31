"""Checks for the WP 48 particle reconstruction."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random
import subprocess
import sys
import unittest

if __package__:
    from . import onset
else:
    import onset


class OnsetTests(unittest.TestCase):
    def contains(self, pair, value):
        self.assertLessEqual(pair[0], value)
        self.assertLessEqual(value, pair[1])

    def check_band(self, band, bits):
        p, q = band["lower"], band["upper"]
        self.assertLessEqual(p[0], q[1])
        for pair in (p, q, band["width"], band["midpoint"]):
            self.assertTrue(all(type(x) is Q for x in pair))
            self.assertLessEqual(0, pair[1] - pair[0])
            self.assertLessEqual(pair[1] - pair[0], Q(1, 1 << bits))
        self.assertEqual(band["cover_center"] - band["cover_radius"], p[0])
        self.assertEqual(band["cover_center"] + band["cover_radius"], q[1])
        self.assertLessEqual(band["width"][1], 2*band["cover_radius"])
        self.assertLessEqual(2*band["cover_radius"] - band["width"][0], Q(1, 1 << bits))

    def test_complete_range_and_back_transport(self):
        r = onset.solve(-1, 1, at=(0, Q(1, 2), 1), bits=0)
        self.assertEqual(r["status"], "feasible")
        self.assertEqual(r["beta"], Q(1, 4))
        self.assertEqual(r["transfer_limit"], Q(1, 64))
        self.assertEqual(r["terminal"], r["samples"][-1]["bands"]["transfer"])
        for sample, w, j in zip(r["samples"], (0, Q(1, 400), Q(1, 64)),
                                (0, Q(2, 125), Q(1, 32)), strict=True):
            t = sample["time"]
            for name, (l, u) in {"transfer": (0, w), "power": (0, j),
                                 "cold": (1+t, 1+t+w), "hot": (2+t-w, 2+t)}.items():
                band = sample["bands"][name]
                self.check_band(band, 0)
                self.assertEqual(band["lower"], (l, l))
                self.assertEqual(band["upper"], (u, u))
                self.assertEqual(band["width"], (u-l, u-l))
                self.assertEqual(band["cover_center"], Q(l+u, 2))
                self.assertEqual(band["cover_radius"], Q(u-l, 2))

    def test_single_trajectory_is_distinct_from_marginal_midpoints(self):
        r = onset.solve(0, 1, at=(0, Q(1, 2), 1), bits=60)
        first, half, last = r["samples"]
        self.assertEqual(first["trajectory"]["transfer"], (0, 0))
        self.assertEqual(last["trajectory"]["transfer"], (Q(1, 128),)*2)
        self.assertEqual(half["bands"]["transfer"]["midpoint"], (Q(1, 800),)*2)
        with localcontext() as ctx:
            ctx.prec = 110
            s = (Decimal(1)/128).sqrt() - Decimal(".075")
            w = s*s
            self.assertLess(half["trajectory"]["transfer"][1], Q(1, 800))
            for name, true in (("transfer", w), ("power", Decimal(".32")*s),
                               ("cold", Decimal("1.5")+w), ("hot", Decimal("2.5")-w)):
                pair = half["trajectory"][name]
                self.contains(pair, Q(true))
                self.assertLessEqual(pair[1] - pair[0], Q(1, 1 << 60))

    def test_label_and_front_crossing(self):
        # y = (0, 1/2, 0) gives x_1 = -2 + (M+1)*t and x_1-front = 3t-2.
        for mach in (0, Q(1, 10**20), 2, 10**20):
            r = onset.solve(0, 1, shear=2, mach=mach, label=(0, Q(1, 2), 0),
                            at=(0, Q(2, 3), 1))
            self.assertEqual(r["beta"], Q(9, 100))
            self.assertEqual([s["side"] for s in r["samples"]],
                             ["upstream", "front", "downstream"])
            for s in r["samples"]:
                t = s["time"]
                self.assertEqual(s["position"], (-2+(mach+1)*t, Q(1, 2), 0))
                self.assertEqual(s["front"], (mach-2)*t)

    def test_empty_wall_and_zero(self):
        for l, u in ((-1, -1), (-2, -1), (1, 1), (Q(63, 24576), 1), (10**2500, 10**3000)):
            r = onset.solve(l, u)
            self.assertEqual((r["status"], r["terminal"], r["samples"]), ("empty", None, []))
        for label in [(1, 0, 0), (0, -1, 0), (0, 0, 1)]:
            r = onset.solve(-1, 1, label=label)
            self.assertEqual(r["beta"], 0)
            self.assertEqual(r["status"], "feasible")
            self.assertEqual(r["terminal"]["width"], (0, 0))
            self.assertEqual(onset.solve(Q(1, 10**80), 1, label=label)["status"], "empty")
        for l in (-1, 0):
            r = onset.solve(l, 0, at=(0, Q(1, 2), 1))
            for sample in r["samples"]:
                for name in ("transfer", "power"):
                    self.assertEqual(sample["bands"][name]["upper"], (0, 0))

    def test_unresolved_boundary_becomes_decidable(self):
        # Two decimal inputs 10^(-21) apart straddle log(1+63/24576).
        for n, answer in enumerate(("feasible", "empty")):
            h = Q(2560196460903273898+n, 10**21)
            with localcontext() as ctx:
                ctx.prec = 60
                cap = (1+Decimal(63)/24576).ln()
                self.assertEqual(Q(cap) >= h, answer == "feasible")
            r = onset.solve(h, h, bits=0)
            self.assertEqual(r["status"], "undetermined")
            self.assertIn("assume a solution exists", onset.report(r))
            self.assertEqual(onset.solve(h, h, bits=40)["status"], answer)

    def test_point_reading_has_exact_zero_width(self):
        h = Q(1, 1000)
        r = onset.solve(h, h, at=(0, Q(1, 2), 1))
        self.assertEqual(r["status"], "feasible")
        self.assertGreater(r["terminal"]["cover_radius"], 0)
        self.assertTrue(all(x == 0 for x in r["uniform"].values()))
        for s in r["samples"]:
            for band in s["bands"].values():
                self.check_band(band, 40)
                self.assertEqual(band["width"], (0, 0))

    def test_uniform_bounds_include_unsampled_times(self):
        for T in (Q(1, 5), Q(1), Q(3)):
            # The two terminal extrema correspond to stopped and active
            # trajectories. Only T is requested, but the bound holds earlier.
            r = onset.solve(-1, 1, time=T)
            u = r["uniform"]
            self.assertEqual(u["transfer_and_temperatures"], r["transfer_limit"])
            for i in range(51):
                t = T*i/50
                A = t*t/(4*(1+t*t))
                J = t*A/(1+t*t)**2
                self.assertLessEqual(A*A, u["transfer_and_temperatures"])
                self.assertLessEqual(J, u["power"])

    def test_endpoints_against_independent_high_precision_evaluation(self):
        with localcontext() as ctx:
            ctx.prec = 130
            for bits in (0, 18, 80):
                r = onset.solve(Q(1, 1000), Q(2, 1000), at=(Q(1, 2), 1), bits=bits)
                for t, amp, speed, sample in zip((Decimal("0.5"), Decimal(1)),
                                                 (Decimal(".05"), Decimal(".125")),
                                                 (Decimal(".16"), Decimal(".125")),
                                                 r["samples"], strict=True):
                    transfers = []
                    for h, left, right in (("0.001", "lower", "upper"), ("0.002", "upper", "lower")):
                        # Evaluate exp and both roots using a separate decimal algorithm.
                        m = (1-(1-24*(Decimal(h).exp()-1)).sqrt())/2
                        transfers.append(m)
                        p = max(m.sqrt()-Decimal(".125")+amp, 0)
                        for name, value in (("transfer", p*p), ("power", 2*speed*p),
                                            ("cold", 1+t+p*p), ("hot", 2+t-p*p)):
                            band = sample["bands"][name]
                            self.check_band(band, bits)
                            self.contains(band[right if name == "hot" else left], Q(value))
                    mean = sum(transfers)/2
                    p = max(mean.sqrt()-Decimal(".125")+amp, 0)
                    for name, value in (("transfer", p*p), ("power", 2*speed*p),
                                        ("cold", 1+t+p*p), ("hot", 2+t-p*p)):
                        interval = sample["trajectory"][name]
                        self.contains(interval, Q(value))
                        self.assertLessEqual(interval[1] - interval[0], Q(1, 1 << bits))

    def test_random_rational_histories(self):
        rng = Random(48)
        for _ in range(100):
            T = Q(rng.randrange(1, 21), 4)
            y = tuple(Q(rng.randrange(-15, 16), 12) for _ in range(3))
            b = Q(rng.randrange(10), 3)
            beta = Q(1, 4)
            for s in y:
                beta *= (1 - 2*s*s/(1+s*s))**2
            A = beta*T*T/(1+T*T)
            wait = A*Q(rng.randrange(11), 10)
            m = (A-wait)**2
            B = 1+b*b*T
            d = m*(1-m)/(B*(B+1))
            # Alternating log series bounds give rational observations
            # containing the exact history without evaluating exp or log.
            bits = rng.choice((0, 8, 40, 80))
            r = onset.solve(d-d*d/2, d-d*d/2+d**3/3, time=T, at=(0, T/3, T),
                            shear=b, label=y, bits=bits)
            self.assertNotEqual(r["status"], "empty")
            for s in r["samples"]:
                t = s["time"]
                p = max(0, beta*t*t/(1+t*t)-wait)
                for name, value in (("transfer", p*p), ("power", 4*beta*t*p/(1+t*t)**2),
                                    ("cold", 1+b*b*t+p*p), ("hot", 2+b*b*t-p*p)):
                    band = s["bands"][name]
                    self.check_band(band, bits)
                    self.assertLessEqual(abs(band["cover_center"]-value), band["cover_radius"])

    def test_extreme_inputs_and_outward_display(self):
        large = 10**2500
        r = onset.solve(0, Q(1, 1000*large**4), shear=large)
        self.assertEqual(r["status"], "feasible")
        self.check_band(r["terminal"], 40)
        self.assertGreater(r["terminal"]["upper"][0], Q(1, 1000))
        self.assertIn("cold", onset.report(r))
        self.assertIn("1/" + "1" + "0"*10003, json.dumps(r, default=onset._exact))
        for value in (Q(-1, 3), Q(1, 7), Q(11, 10**1000), Q(10**1400+1, 3)):
            self.contains(tuple(Q(onset._outward(value, up, 14)) for up in (False, True)), value)
        T = Q(1, 10**100)
        r = onset.solve(0, 1, time=T, at=(T/2, T))
        self.assertEqual(r["terminal"]["upper"], (r["transfer_limit"],)*2)
        self.assertGreater(r["transfer_limit"], 0)

    def test_large_background_display_preserves_temperature_separation(self):
        r = onset.solve(0, Q(1, 10**42), shear=10**10, bits=40)
        data = r["samples"][0]["bands"]
        lines = onset.report(r).splitlines()
        intervals = {}
        for name in ("cold", "hot"):
            line = next(row.strip() for row in lines if row.strip().startswith(name))
            pair = tuple(Q(item) for item in line.split("[", 1)[1].split("]", 1)[0].split(", "))
            intervals[name] = pair
            for endpoint in ("lower", "upper"):
                for x in data[name][endpoint]:
                    self.contains(pair, x)
                    side = 0 if endpoint == "lower" else 1
                    self.assertLessEqual(abs(pair[side] - x), Q(1, 1 << r["bits"]))
        self.assertLess(intervals["cold"][1], intervals["hot"][0])

    def test_reject_bad_inputs(self):
        for kwargs in ({"time": 0}, {"at": ()}, {"at": (-1,)}, {"at": (2,)}, {"bits": -1},
                       {"shear": -1}, {"mach": -1}, {"relative": 1}, {"label": (0, 0)},
                       {"bits": True}, {"bits": Q(1, 2)}):
            with self.assertRaises(ValueError):
                onset.solve(0, 0, **kwargs)
        with self.assertRaises(ValueError):
            onset.solve(1, 0)
        for bad in (False, 0.0, "0", Decimal("0")):
            with self.assertRaises(TypeError):
                onset.solve(bad, 0)

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(onset.__file__))]
        run = subprocess.run([*cmd, "-1/3", "1e-3", "--label", "0", "-1/2", "-1e-2",
                              "--at", "0", "1/2", "1", "--mach", "5",
                              "--relative", "9/8", "--json"], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        result = json.loads(run.stdout)
        self.assertEqual(result["label"], ["0", "-1/2", "-1/100"])
        self.assertEqual(result["reading"], ["-1/3", "1/1000"])
        self.assertEqual(result["samples"][-1]["front"], "31/8")
        self.assertEqual(result["samples"][-1]["side"], "upstream")
        self.assertEqual(result["samples"][0]["bands"]["hot"]["lower"], ["2", "2"])
        for args in (("0", "1/0"), ("0", "1", "--relative", "1"), ("0", "1", "--at", "2")):
            run = subprocess.run([*cmd, *args], capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
