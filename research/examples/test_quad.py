"""WP 54. Exact fixtures and conservative checks independent of Lean's formulas."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import drive, quad, quad_eval as core, wave
else:
    import drive
    import quad
    import quad_eval as core
    import wave


FLOW = (3, Q(1, 4), Q(-1, 2), Q(1, 3), 0)
READ = (Q(3, 2), Q(-1, 4), Q(13, 4))
BASE = (0, Q(5, 2), Q("1e-4"))
VORTEX = (2, Q(7, 3), Q("1e-6"))


def moment(R, k, bits=96):
    """Even power series with positive terms, integrated monomial by monomial.

    Successive ratios decrease. Return an enclosing interval of rationals
    without evaluating either of the two exponentials used in production.
    """
    R, k = Q(R), Q(k)
    s, term = Q(0), 16*R/15
    for i in range(512):
        s += term
        ratio = (R*k)**2/((2*i+2)*(2*i+7))
        term *= ratio
        if ratio < Q(1, 2) and 2*term < Q(1, 1 << bits):
            return s, s+2*term
    raise ArithmeticError("series did not converge within the test limits")


def area(R, speed):
    edge = R/max(1, abs(speed))
    return sum(2*c*d*edge**(2*(i+j)+1) / (R**(2*(i+j))*(2*(i+j)+1))
               for i, c in enumerate((1, -2, 1))
               for j, d in enumerate((1, -2*speed**2, speed**4)))


def oracle(R, flow, x, readouts):
    """Independent interval of true values for a known rational strength x."""
    M, Y, Z, b, a = map(Q, flow)
    x, R = Q(x), Q(R)
    s, t, p = map(Q, readouts)
    W = 16*R/15
    h = area(R, M-x)
    P = Q(1, 2)+Q(2, 3)*(x-1)*(x+1)
    H = Q(2, 9)*(x-1)**3*(x+1)**3 / (x**3+2*x)
    m = (x*x+2)/(3*x)
    shear = b*b+a*a
    q = x*(x-1)*(x+1)/(x*x+2)
    boxes = [moment(R, k) for k in (-Z/x, Y/x, -2*Z/x, 2*Y/x, -4)]
    for l, r, l2, r2, exp_t in product(*boxes):
        u, v = l*r, l2*r2
        drift = 4*W**3*exp_t
        drag = (drift + 44*shear*W**4*R**2/7 +
                W**2*(5*(m*m+x*x)*v - 8*x*(m+x)*u + 24*x*x*W**2))
        growth = ((2+4*shear)*W**4 + drift + (x-M)*(P-Q(1, 2))*h*W**2)
        vals = (H*h*u, drag, 2*(1+b*b)*W**4, 2*(b*b+2*a*a)*W**4,
                2*h*W**2, s-growth, t-s, p-t)
        work = q*h*u
        yield vals, sum(vals), work, sum(vals)-p+work


class Kernels(unittest.TestCase):
    def test_near_zero_and_nontrivial_scales(self):
        for R in (Q(3, 2), Q(1, 5)):
            for k in (0, Q(1, 10**60), -4, Q(1, 7), -9):
                for j in (0, 16, 64):
                    actual = core.integral(R, k, j)
                    lo, hi = moment(R, k, j+20)
                    self.assertLessEqual(max(abs(actual-lo), abs(actual-hi)), Q(1, 2**j))

    def test_fixed_exponential(self):
        with localcontext() as ctx:
            ctx.prec = 120
            for k in (Q(0), Q(-103), Q(-5, 7), Q(3, 5), Q(20)):
                exact = Q((Decimal(k.numerator)/k.denominator).exp())
                for j in (0, 5, 17, 96):
                    self.assertLessEqual(abs(exact-core.exponential(k, j)), Q(1, 2**j))

    def test_negative_floor_in_angle(self):
        for k in (Q(1, 4), Q(1, 4)+Q(1, 10**16), Q(6, 7), Q(19, 8), Q(10**15)):
            for j in (0, 8, 31, 72):
                y = core.angle(k, j)
                self.assertEqual(y, -core.angle(-k, j))
                self.assertLessEqual(abs(y-core.angle(k, j+16)), Q(1, 2**j)+Q(1, 2**(j+16)))
        self.assertEqual(core.angle(0, 56), 0)
        self.assertEqual(core.angle(1, 48), Q(442139859501777, 2**49))

    def test_allocations_exhaustive(self):
        self.assertEqual(core.allocate((8, 1, 0), Q(1, 8)), (8, 4, 0))
        self.assertEqual(core.allocate((1, 1, 1), Q(11, 4)), (1, 0, 0))
        for w in product(range(3), repeat=3):
            for tau in (Q(1), Q(3, 2), Q(3)):
                j = core.allocate(w, tau)
                def score(v):
                    return sum(Q(a, 2**b) for a, b in zip(w, v, strict=True))
                self.assertLess(score(j), tau)
                for v in product(range(sum(j)+1), repeat=3):
                    if sum(v) == sum(j):
                        self.assertGreaterEqual(score(v), score(j))
                    if sum(v) < sum(j):
                        self.assertGreaterEqual(score(v), tau)

    def test_minimal_range(self):
        for n in range(1, 5):
            for k in (-85, -3, -1, 0, 1, 3, 40):
                for a in (Q(2)**k, Q(5, 3)*Q(2)**k):
                    r = core.roof(a, n)
                    self.assertLessEqual(a, r**n)
                    self.assertLessEqual(r**n, (2**n)*a)

    def test_rounded_path(self):
        rng = random.Random(54)
        for _ in range(75):
            x = 1 + Q(rng.randrange(1, 40), 10**rng.randrange(0, 25))
            k = Q(rng.randrange(4))*10**rng.randrange(0, 50)
            d = drive.response(k, x)
            target = Q(1, 2**rng.randrange(1, 180))
            v = core.cap(k, d)
            self.assertTrue(v/4 < x-1 <= v)
            for i, c in core.refinements(k, d, target):
                self.assertTrue(0 <= c-x <= (x-1)/2**(1+2**i))
            self.assertLess(c-x, target)
            self.assertLess(v/2**(1+2**i), target)
            if i:
                self.assertGreaterEqual(v/2**(1+2**(i-1)), target)


class Packet(unittest.TestCase):
    def test_exact_axis_fixture(self):
        row = quad.solve(*BASE)
        self.assertEqual(row["mode"], "square")
        self.assertEqual((row["center"], row["radius"]), (2, 0))
        self.assertEqual(row["bits"], (0, 0, 17))
        self.assertEqual(row["values"], (Q(20032, 70875), Q(1412310283, 12960000),
                                         Q(131072, 50625), 0, Q(80128, 70875),
                                         Q(-584341103, 30240000), 0, 0))
        self.assertEqual(row["bars"], (0, Q(1, 27000), 0, 0, 0, Q(1, 27000), 0, 0))
        self.assertEqual(row["budget"], Q(1, 13500))
        self.assertEqual(row["outward"], Q(33388736, 354375))
        self.assertEqual(row["net_bar"], 0)
        self.assertEqual(row["outward_bar"], 0)

    def test_signs_at_coarse_precision(self):
        for R, flow in product(map(Q, ("1e-3", "1e-7", "1e-2", "1/3")),
                               ((0,)*5, FLOW, (0, 7, 9, 1, 1))):
            h = core.ledger(R, flow, 2, Q(10**12))
            self.assertEqual(h["bits"], (0, 0, 0))
            u, v, t = h["moments"]
            W = 16*R/15
            self.assertGreaterEqual(u, W*W)
            self.assertGreaterEqual(t, W)
            self.assertLessEqual(u*u, W*W*v)
            a, b, c, d, e = h["values"][:5]
            self.assertGreater(min(a, b, c, e), 0)
            self.assertGreaterEqual(d, 0)
        row = quad.solve(0, Q(5, 2), Q("1e-6"), R=Q("1e-3"))
        self.assertGreater(row["values"][1], 0)
        self.assertLess(row["values"][1], row["bars"][1])
        self.assertIn("a.e. on each slice", quad.report(row))

    def test_vortex_path(self):
        p = quad.solve(*VORTEX, flow=FLOW)
        a = quad.solve(*VORTEX, flow=FLOW, adaptive=True)
        self.assertEqual((p["mode"], p["bisections"], p["newton"]), ("planned", 4, 7))
        self.assertEqual((a["mode"], a["bisections"], a["newton"]), ("residual", 4, 6))
        self.assertEqual(a["bits"], (27, 26, 25))
        self.assertLess(abs(p["center"]-a["center"]), p["radius"]+a["radius"])
        self.assertEqual(p["bits"], (28, 27, 26))
        self.assertLess(a["budget"], a["target"])

    def test_optional_probe_work_limit(self):
        planned = quad.solve(*VORTEX, order=7, planned=True)
        self.assertEqual(planned["mode"], "planned")
        self.assertEqual(quad.solve(*VORTEX, order=7, adaptive=True), planned)
        with patch.object(quad, "_probe", side_effect=wave.WorkLimit("exhausted")):
            self.assertEqual(quad.solve(*BASE), quad.solve(*BASE, planned=True))
            with self.assertRaises(wave.WorkLimit):
                quad.solve(*BASE, trial=2)
            with self.assertRaises(wave.WorkLimit):
                quad.solve(*BASE, noise=Q("1e-25"))

    def test_reference_free_full_packet(self):
        for x in (Q(1001, 1000), Q(2), Q(101, 7)):
            for flow in (FLOW, wave.ZERO_FLOW, (x, 0, -2, 1, 0)):
                d = drive.response(3, x)
                for R in (Q(1, 3), Q(3, 2)):
                    p = quad.solve(3, d, Q("1e-6"), R=R, flow=flow,
                                   readouts=READ, n=1, order=3)
                    state = p["state"]
                    self.assertLessEqual(max(state["spacetime_moment"], state["each_slice_moment"]),
                                         p["target"]**3)
                    self.assertLessEqual(state["off_band"], p["target"])
                    self.assertLessEqual(abs(p["center"]-x), p["radius"])
                    for vals, net, work, outward in oracle(R, flow, x, READ):
                        for i, v in enumerate(vals):
                            self.assertLessEqual(abs(p["values"][i]-v), p["bars"][i])
                        for name, val in zip(("net", "work", "outward"), (net, work, outward)):
                            self.assertLessEqual(abs(p[name]-val), p[name+"_bar"])

    def test_linear_query(self):
        w = (1,)*8
        p = core.ledger(1, FLOW, 2, Q("1e-5"), READ)
        with patch.object(core, "integral", wraps=core.integral) as integrate:
            v = core.query(1, FLOW, 2, Q("1e-6"), w, readouts=READ, add_work=True)
        self.assertFalse(any(call.args[1] == -4 for call in integrate.call_args_list))
        self.assertEqual(v["bits"][2], 0)
        self.assertLessEqual(abs(v["value"]-READ[2]-p["outward"]), v["error"]+p["outward_loss"])
        with patch.object(core, "integral", side_effect=AssertionError):
            q = core.query(1, FLOW, 2, Q("1e-6"), (0, 0, 2, 0, 0, 0, 0, -1), readouts=READ)
            self.assertEqual(q["value"], 2*p["values"][2]-p["values"][7])
            self.assertEqual(q["error"], 0)

    def test_changes_of_readouts(self):
        a = quad.solve(*BASE)
        b = quad.solve(*BASE, readouts=READ)
        self.assertEqual(a["bars"], b["bars"])
        self.assertEqual(a["outward"], b["outward"])
        self.assertEqual(a["work"], b["work"])
        self.assertEqual(b["net"]-a["net"], READ[2])

    def test_noisy_case(self):
        p = quad.solve(*BASE, noise=Q("1e-26"))
        self.assertEqual(p["radius"], Q(3, 4)*Q("1e-26"))
        self.assertLess(p["budget"], BASE[2])
        r = quad.solve(*BASE, noise=Q("1e-26"), trial=2)
        self.assertEqual(p["bars"], r["bars"])
        weak = quad.solve(0, Q(1, 2), Q("1e-2"), noise=Q("1e-32"))
        self.assertGreater(weak["center"], 1)
        self.assertLess(weak["center"]-weak["radius"], 1)
        with self.assertRaises(quad.Insufficient):
            quad.solve(*BASE, trial=3)
        with self.assertRaises(quad.Insufficient):
            quad.solve(*BASE, noise=Q("1e-2"))

    def test_invalid_inputs(self):
        for options in ({"noise": -1}, {"R": 0}, {"order": 0}, {"flow": (-1,)*5},
                        {"trial": 1}, {"planned": True, "adaptive": True}, {"readouts": (1,)}):
            with self.assertRaises(ValueError):
                quad.solve(*BASE, **options)
        with self.assertRaises(ValueError):
            quad.solve(1, Q(1, 4), 1, noise=Q(1, 4))
        for options in ({"order": False}, {"readouts": (0, 0.0, 0)}, {"k": 0.0}):
            with self.assertRaises(TypeError):
                quad.solve(*BASE, **options)
        with self.assertRaises(wave.WorkLimit):
            core.exponential(core.MAX_BITS, 1)
        with self.assertRaises(wave.WorkLimit):
            core.allocate((1,), Q(1, 2**(core.MAX_BITS+1)))

    def test_cli(self):
        cmd = [sys.executable, "-B", str(Path(__file__).with_name("quad.py"))]
        def invoke(*args):
            return subprocess.run([*cmd, *args], capture_output=True, text=True, check=False)
        q = invoke("5/2", "1e-4", "--readouts", "3/2", "-1/4", "13/4", "--json")
        self.assertEqual(q.returncode, 0, q.stderr)
        packet = json.loads(q.stdout)
        self.assertEqual(packet["readouts"], ["3/2", "-1/4", "13/4"])
        self.assertEqual(Q(packet["budget"]), Q(1, 13500))
        self.assertIn("Forward field", invoke("5/2", "1e-4").stdout)
        for args, code in [(("1/2", "1"), 2), (("5/2", "1e3000"), 3),
                           (("5/2", "1e-8", "--trial", "4"), 4)]:
            q = invoke(*args)
            self.assertEqual(q.returncode, code, q.stderr)
            self.assertEqual(q.stdout, "")


if __name__ == "__main__":
    unittest.main()
