"""Exact checks of WP 52, including values from Lean #eval."""
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

if __package__:
    from . import power as p
else:
    import power as p


def beats(B, T, m, c, t):
    """Independent rational comparison using the unscaled observation law."""
    if not 0 < t <= T:
        return False

    def thermal(x):
        return (B+x*x)*(B+1-x*x)

    r = Q(t*t, 4*(1+t*t))
    v = Q(t, 2*(1+t*t)**2)
    d = Q(T*T, 4*(1+T*T))-r
    return c < r*v and thermal(0)*thermal(d+c/v) < thermal(m)*thermal(d)


class PolynomialTests(unittest.TestCase):
    def test_sign_sum(self):
        # Include common factors, multiple roots and roots at both endpoints.
        rng = random.Random(52)
        for _ in range(48):
            roots = [rng.randrange(-4, 5) for _ in range(8)]
            factors = [rng.randrange(-4, 5) for _ in range(3)]
            f, g = (-1,), (1,)
            for x in roots:
                f = p._mul(f, (-x, 1))
            for x in factors:
                g = p._mul(g, (x, -1))
            expected = 0
            for x in set(roots):
                if -3 < x < 3:
                    value = (factors[0]-x)*(factors[1]-x)*(factors[2]-x)
                    expected += (value > 0)-(value < 0)
            self.assertEqual(p._query(f, g, Q(-3), Q(3))[0], 2*expected)

    def test_contact(self):
        for f, answer in [
            ((), (True, True)), ((1,), (True, False)),
            ((1, -2, 1), (True, True)), ((1, -4, 6, -4, 1), (True, True)),
            ((0, -2, 1), (False, False)), ((2, -1), (True, False)),
            ((0, 2, -1), (True, True)), ((1, -3, 1), (False, False)),
        ]:
            self.assertEqual(p._test(f, Q(0), Q(2)), answer)
        self.assertEqual(p._test((-1, 0, 3), p._CREST, Q(1)), (True, True))
        self.assertEqual(p._test((-1, 2), p._CREST, Q(1)), (True, False))
        self.assertEqual(p._test((0, -1, 2), p._CREST, Q(1)), (True, False))
        self.assertEqual(p._test((-3, 5), p._CREST, Q(1)), (False, False))

    def test_joint_search(self):
        self.assertIsNone(p._witness((1, -2, 1), (-1, 2, -1), Q(0), Q(2)))
        self.assertIsNone(p._witness((), (1,), Q(0), Q(1)))
        self.assertEqual(p._witness((1, -2, 1), (0, 2, -1), Q(0), Q(2)), Q(1, 2))
        # Disjoint positive intervals and a tiny overlap both reach the
        # full joint sign test when splitting is disabled.
        for k in (-1, 0, 1):
            f, g = (-2, 0, 1), (2000+k, 0, -1000)
            for splits in (0, 16):
                self.assertEqual(p._reachable(f, g, Q(1), Q(2), splits), k > 0)
        d = 10**32
        t = p._witness((-2, 0, 1), (2*d+1, 0, -d), Q(1), Q(2))
        self.assertEqual(t, Q(229469269912724029107126018979669, 162259276829213363391578010288128))
        self.assertTrue(2 < t*t < 2+Q(1, d))

    def test_price_constraints(self):
        for B, T, m in [(Q(1), Q(8), Q(1, 500)), (Q(7, 3), Q(6, 5), Q(9, 61))]:
            for c in [Q(0), m*T/(2*(1+T*T)**2), Q(1, 64), Q(1, 2)]:
                f, g = p._constraints(B, T, m, c)
                for t in [Q(0), Q(1, 100), Q(1, 2), Q(1), T/2, T]:
                    self.assertEqual(p._hit(f, g, t), beats(B, T, m, c, t))


class PowerTests(unittest.TestCase):
    def test_terminal(self):
        for B, T, m, boundary, counter in [
            (1, 1, Q(1, 8), False, None),
            (1, 8, 0, False, None),
            (1, Q(6, 5), Q(450, 5063), True, None),
            (1, Q(6, 5), Q(450, 4026), False, Q(41, 40)),
            (1, Q(6, 5), Q(9, 61), False, Q(17, 20)),
            (1, 2, Q(2, 55), True, None),
            (1, 8, Q(1, 1024), False, None),
            (1, 8, Q(1, 500), False, Q(23, 16)),
            (1, 8, Q(32, 12415), False, Q(1, 2)),
            (1, 1000, Q(1, 1030000000), False, Q(4047, 4096)),
            (1, 1000, Q(1, 1050000000), False, None),
        ]:
            with self.subTest(B=B, T=T, m=m):
                out = p.terminal(B, T, m)
                self.assertEqual(out["terminal"], counter is None)
                self.assertEqual(out["boundary"], boundary)
                self.assertEqual(out["counter_time"], counter)
                self.assertEqual(out["endpoint"], Q(T*m, 2*(1+T*T)**2))
                if counter:
                    self.assertTrue(0 < counter < T)
                    self.assertTrue(beats(B, T, m, out["endpoint"], counter))

    def test_cutoff(self):
        e = Q("1e-12")
        d = p.cutoff(1, 8, e)
        self.assertEqual(d["levels"], 39)
        self.assertEqual(d["amplitude"], (Q(376782361981, 213288075919360),
                                          Q(14491629307, 8203387535360)))
        self.assertEqual(d["noise"], (Q(107225, 137438953472), Q(6862403, 8796093022208)))
        for width in [e, Q(2)]:
            out = p.cutoff(1, 8, width)
            lo, hi = out["amplitude"]
            self.assertTrue(0 < hi-lo < width)
            self.assertTrue(p.terminal(1, 8, lo)["terminal"])
            self.assertFalse(p.terminal(1, 8, hi)["terminal"])
            lo, hi = out["noise"]
            self.assertTrue(0 <= lo < hi < lo+width)

    def test_sharp_noise(self):
        d = p.cutoff(1, 2, Q("1e-12"))
        m = Q(2, 55)
        self.assertEqual(d["amplitude"], (m, m))
        # Independent enclosure via atanh(g/(2A+g)) and a geometric tail.
        g = m*m*(1-m*m)
        x = g/(4+g)
        low = sum(x**i/i for i in (1, 3, 5, 7))
        high = low + x**9/(9*(1-x*x))
        self.assertTrue(d["noise"][0] <= low < high < d["noise"][1])

    def test_exact_peak(self):
        for T, m, time, cost in [
            (8, 0, 8, 0),
            (1, Q(1, 8), 1, Q(1, 64)),
            (8, Q(1, 1024), 8, Q(1, 1081600)),
            (8, Q(11, 50), 1, Q(1, 64)),
            (8, Q(16, 65), 1, Q(1, 64)),
        ]:
            out = p.peak(1, T, m, Q("1e-24"))
            self.assertEqual(out["time"], time)
            self.assertEqual(out["cost"], (cost, cost))
            self.assertEqual(out["loss_bound"], 0)
            self.assertEqual(out["terminal"], time == T)

    def test_peak_width(self):
        m = Q(1, 500)
        for e in [Q(1), Q("1e-6"), Q("1e-12")]:
            out = p.peak(1, 8, m, e)
            lo, hi = out["cost"]
            self.assertTrue(Q(1, 528125) <= lo < hi < lo+e)
            self.assertEqual(hi-lo, out["loss_bound"])
            self.assertTrue(beats(1, 8, m, lo, out["time"]))
            for t in [Q(i, 32) for i in range(257)] + [out["time"]]:
                self.assertFalse(beats(1, 8, m, hi, t))
        self.assertEqual(out["time"], Q(7771, 8192))
        self.assertEqual(out["cost"], (Q(2431250219, 1134139801600000),
                                       Q(1945001017, 907311841280000)))

    def test_invalid_api(self):
        for fn, args in [(p.terminal, (0, 1, 0)), (p.terminal, (1, 0, 0)),
                         (p.terminal, (1, 1, -1)), (p.terminal, (1, 1, Q(1, 5))),
                         (p.cutoff, (1, 1, 1)), (p.cutoff, (1, 8, 0)),
                         (p.peak, (1, 8, 0, -1)), (p.peak, (1, 8, 0, 0))]:
            with self.assertRaises(ValueError):
                fn(*args)
        for x in [0.0, False, "0"]:
            with self.assertRaises(TypeError):
                p.terminal(1, 8, x)


class CliTests(unittest.TestCase):
    def cli(self, *args):
        return subprocess.run([sys.executable, "-B", Path(p.__file__), *args],
                              text=True, capture_output=True)

    def test_output(self):
        r = self.cli("terminal", "1", "8", ".002", "--json")
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertEqual(json.loads(r.stdout), dict(
            B="1", T="8", m="1/500", terminal=False, boundary=False,
            endpoint="1/528125", counter_time="23/16"))
        r = self.cli("terminal", "1", "2", "2/55")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("Sharp noise boundary yes", r.stdout)
        r = self.cli("cutoff", "1", "2", "1e-10", "--json")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout)["amplitude"], ["2/55"]*2)
        r = self.cli("peak", "1", "8", "1/500", "1/1000000", "--json")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout)["cost"], ["1/528125", "12401/4326400000"])

    def test_invalid_cli(self):
        for args in [("terminal", "1", "2", s) for s in
                     ("-1/20", "1/0", "NaN", "1e999999999", "0"*129, "1e-39")] + [
                         ("cutoff", "1", "1", "1/10"), ("peak", "1", "8", "0", "0"),
                         ("peak", "1", "0", "0", "1/10"),
                         ("terminal", "1", "1", "0", "--js"), ("cutoff",)]:
            with self.subTest(args=args):
                r = self.cli(*args)
                self.assertEqual(r.returncode, 2)
                self.assertFalse(r.stdout)
                self.assertIn("error:", r.stderr)
                self.assertNotIn("Traceback", r.stderr)


if __name__ == "__main__":
    unittest.main()
