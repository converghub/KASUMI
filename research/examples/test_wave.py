"""Lean fixtures and independent exact checks for WP 53."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import drive, wave
else:
    import drive
    import wave


BOX = (1, 1, 1, 0)
BASE = (0, Q(5, 2), Q(1, 10000), BOX)
WEAK = (2, Q(5001, 10000), Q(1, 100), (2, 3, 1, 1))
VORTEX = (2, Q(1, 4), Q(-1, 4), 0, 0)


def direct_gain(box, x, n):
    """Factor out the space-time box volume before applying the slopes."""
    B, D, R, A = map(Q, box)
    x = Q(x)
    N = (int(A)+1)*(1+n)
    E = (N/(N-A))**N
    H = (x-1)**3*(x+1)**3*Q(2, 9)/(x**3+2*x)
    shock = 8*R**3*E*(B*(2*x*x/3+H*A)+D*R*H)
    drag = 64*R**4*x*E*B*(12+E*(5+5*x*A+10*(x-1)/3))
    growth = 8*R**4*D*(8*x/3+2*R+2*(x*x-1)/3)
    return shock, drag, 0, 0, 16*R**4*D, growth, 0, 0


def expanded(R, A, E, D):
    """Direct scalar maxima, independent of the product-budget code."""
    R, A, E, D = map(Q, (R, A, E, D))
    P = (4*R**2-1)/6
    d = R+2*R**2
    U, du = R*E, E*(1+R*A)
    V = max(U, R*R)
    F, df = max(U, 3*R)+11*V, 12*du+14
    H, dh = 10*U**2+16*R**2+88*R**4, 20*U*du+16*U+32*R
    C, dc = max(3+R, 2+R**3), max(R/2, Q(3, 4))
    mag = max(3*E**2, 2*R+U, d+Q(3, 2), R+R**2,
              P*E**2, C, P, 1, Q(1, 2)+d*H, R**2, 3+R**4, R+d*F,
              max(P, 1+R+6*R**4)+d*F, 2*d+Q(19, 16)+(V+R)*F+H,
              P*E**4, 2+2*V)
    slope = max((Q(4, 3)+6*A)*E**2, 1+du, R,
                ((4*R+2)/9+2*P*A)*E**2, dc, 4*R/3, R*H+d*dh, R*F+d*df+4*R/3,
                2*R+(du+1)*F+(V+R)*df+dh+Q(5, 4),
                (4*R/27+4*P*A)*E**4, 2*dc, 2+2*du)
    stream = E*min(4*D, 2*R)/3
    side = max(4, min(4*D/3, 2)*E**2, 2*stream, (R+1)*D*E**2/3,
               2*(R+1)*D/3+10*stream*d, 1+20*d*stream*U,
               2+stream*(F+10*(V+R)+20*U),
               min(16*D**3, 2*(R+1)*D)*E**4/27)
    return slope, 2*mag, side, min(side, 2*mag)


def coefficients(control):
    return tuple(control[k] for k in ("gain", "jump", "side", "refined_jump"))


class Coefficients(unittest.TestCase):
    def test_lean_heat_fixtures(self):
        self.assertEqual(wave.rational_gain(*BOX, 2),
                         (Q(76, 3), Q(7808, 3), 0, 0, 16, Q(224, 3), 0, 0))
        self.assertEqual(wave.exp_cap(0), 1)
        self.assertEqual(wave.exp_cap(1), 4)
        self.assertEqual(wave.exp_cap(1, 1), Q(256, 81))
        self.assertEqual(wave.rounded_exp(8), Q(745239497, 250000))
        self.assertEqual(wave.rounded_exp(18), Q(4103748071113, 62500))

    def test_majorants(self):
        with localcontext() as context:
            context.prec = 60
            for phase in (0, Q(1, 10), Q(999, 1000), 1, Q(9, 7), Q(10, 3), 19):
                A = Q(phase)
                actual = Q((Decimal(A.numerator)/A.denominator).exp())
                self.assertGreaterEqual(wave.rounded_exp(A), actual)
                coarse = wave.exp_cap(A)
                for n in (1, 2, 7):
                    cap = wave.exp_cap(A, n)
                    self.assertGreaterEqual(cap, actual)
                    self.assertLessEqual(cap, coarse)
                    coarse = cap

    def test_lean_side_fixtures(self):
        for A, E, L, J, jumps in ((0, 1, 4384, 30241, (Q(1603, 3), Q(19, 3), 4)),
                                  (1, 3, 16064, 36641, (4801, 49, Q(29, 5)))):
            for D, j in zip((1, Q(1, 100), Q(1, 1000)), jumps):
                controls = wave.state_controls(2, A, D, exposure=E)
                self.assertEqual(coefficients(controls), (L, J, j, j))

    def test_expanded_formulas(self):
        rng = random.Random(113)
        for _ in range(70):
            R, A = 1+Q(rng.randrange(30), 8), Q(rng.randrange(45), 7)
            D = Q(rng.randrange(180), 3)
            controls = wave.state_controls(R, A, D)
            self.assertEqual(coefficients(controls), expanded(R, A, controls["exposure"], D))
            box = (Q(rng.randrange(20), 3), Q(rng.randrange(20), 3), R-1, A)
            n = rng.randrange(4)
            self.assertEqual(wave.rational_gain(*box, 1+D, n), direct_gain(box, 1+D, n))


class Estimates(unittest.TestCase):
    def test_lean_solve(self):
        r = wave.solve(*BASE)
        self.assertEqual(r["amplification"], Q(2377409, 399))
        self.assertEqual(r["tolerance"], Q(399, 23774090000))
        self.assertEqual(r["steps"], 30)
        self.assertEqual(r["center"], Q(8589934591, 4294967296))
        self.assertEqual(r["radius"], r["tolerance"])
        self.assertLess(r["heat"]["mach_and_same_readout"], BASE[2])
        self.assertEqual(r["strength_upper"], r["state"]["size"])
        weak = wave.solve(*WEAK, n=1, flow=VORTEX)
        self.assertEqual(weak["center"], Q(335569480031, 335544320000))
        self.assertEqual(weak["steps"], 24)
        self.assertEqual(weak["state"]["size"], 2)
        self.assertEqual(weak["state"]["refined_jump"], 4)

    def test_independent_brackets(self):
        rng = random.Random(753)
        for _ in range(38):
            k = Q(rng.randrange(9), 5)
            x = 1 + Q(rng.randrange(1, 50), rng.choice((3, 100, 10**10)))
            d = drive.response(k, x)
            tau = Q(1, 10**rng.randrange(8))
            n = rng.randrange(3)
            result = wave.solve(k, d, tau, (1, 2, 3, 2), n=n)
            c, r = result["center"], result["radius"]
            self.assertGreater(c-r, 1)
            self.assertLess(abs(c-x), r)
            self.assertLess(abs(c-x) + sum(result["heat"]["parameter"]), tau)
            self.assertEqual(result["heat"]["gain"], direct_gain(result["box"], c+r, n))
            step = d / 2**result["steps"]
            left, right = c-step/2, c+step/2
            self.assertEqual((left-1) % step, 0)
            self.assertLessEqual(drive.response(k, left), d)
            self.assertGreater(drive.response(k, right), d)

    def test_zero_test_and_sonic_guard(self):
        box = (0, 0, 0, 0)
        tiny = Q(1, 10**9)
        r = wave.solve(0, 1, tiny, box)
        self.assertEqual(r["heat"]["mach_and_same_readout"], tiny)
        self.assertEqual(r["state"]["spacetime_moment"], 0)
        s = wave.solve(0, Q(1, 2)+tiny, 1, box)
        self.assertLess(s["radius"], s["tolerance"])
        self.assertGreater(s["center"]-s["radius"], 1)
        self.assertNotEqual(s["state"], None)

    def test_lean_residual(self):
        r = wave.residual(0, Q(5, 2), Q(1, 10**6), 2, BOX)
        self.assertEqual(r["radius"], Q(3, 4000000))
        self.assertEqual(r["heat"]["parameter"], (
            Q(25941381120038144016768004176000540000027,
              1365334528000384000048000000000000000000000000),
            Q(195200097200009, 10**17), 0, 0, Q(3, 250000),
            Q(224000096000009, 4*10**18), 0, 0))
        exact = wave.residual(7, drive.response(7, 3), 0, 3, BOX)
        self.assertEqual(exact["radius"], 0)
        self.assertEqual(exact["heat"]["upper"], (0,)*8)
        self.assertEqual(exact["state"]["each_slice_moment"], 0)

    def test_readings_and_quadrature(self):
        quad = tuple(Q(i, 30) for i in range(8))
        r = wave.solve(*BASE, delta=(2, -5, -1), quadrature=quad)
        heat = r["heat"]
        self.assertEqual(heat["readout_shift"], (0,)*5 + (2, -7, 4))
        for mech, shift, q, v in zip(heat["parameter"], heat["readout_shift"], quad, heat["upper"]):
            self.assertEqual(v, mech+abs(shift)+q)
        self.assertEqual(heat["mach_and_adjusted"], heat["mach_and_same_readout"]+13+sum(quad))
        self.assertGreater(heat["mach_and_adjusted"], r["target"])

    def test_forward_moment_and_open_sonic_endpoint(self):
        r = wave.residual(0, Q(5, 2), Q(1, 100), 2, BOX, order=3)
        cr = r["radius"]
        s = r["state"]
        smooth = s["gain"]*cr
        self.assertEqual(s["off_band"], smooth)
        self.assertEqual(s["excess"], 1)
        for dim, name in ((4, "spacetime_moment"), (3, "each_slice_moment")):
            mass = 2**dim
            swept = cr*(mass//2)
            # The former whole-box bound remains valid. The forward, clipped
            # volume now gives a strictly smaller, independently checked result.
            self.assertLess(s[name], smooth**3*(mass-swept) + (smooth+s["refined_jump"])**3*swept)
            area, maximum, _ = FrontGeometry.independent(Q(0), Q(2), cr, Q(1))
            expected = area if dim == 4 else maximum
            self.assertEqual(s[name], smooth**3*(8-expected) +
                             (smooth+s["refined_jump"])**3*expected)
        for d, noise in ((Q(5, 2), Q(4, 3)), (0, 1)):
            wide = wave.residual(0, d, noise, 2, BOX)
            self.assertLessEqual(wide["center"]-wide["radius"], 1)
            # No estimate assumes the entire radius ball is supersonic.
            geometry = wide["state"]["geometry"]
            self.assertTrue(geometry["alignment"]["open_lower"])
            self.assertEqual(geometry["alignment"]["lower"], 1)
            self.assertGreater(wide["state"]["spacetime_moment"], 0)
            self.assertLessEqual(geometry["spacetime"], 8)
            self.assertIn("sonic", wide["state_status"])
            self.assertGreater(wide["heat"]["upper"][0], 0)

    def test_reject_invalid_inputs(self):
        for k, d, t, box in ((-1, 4, 1, BOX), (0, Q(1, 2), 1, BOX), (0, 3, 0, BOX),
                             (0, 4, 1, (1, 2)), (0, 3, 1, (0, -1, 1, 0))):
            with self.assertRaises(ValueError):
                wave.solve(k, d, t, box)
        for kwargs in ({"n": -1}, {"order": 0}, {"delta": (1,)}, {"quadrature": (0,)*7},
                       {"quadrature": (0,)*7+(-1,)}, {"flow": VORTEX}, {"max_steps": -1},
                       {"flow": (0, 0, 0, 0, -1)}, {"flow": (-1, 0, 0, 0, 0)}):
            with self.assertRaises(ValueError):
                wave.solve(*BASE, **kwargs)
        for args in ((0, 0, Q(1, 2), 2), (0, 3, -1, 2), (0, 3, 1, 1)):
            with self.assertRaises(ValueError):
                wave.residual(*args, BOX)
        with self.assertRaises(ValueError):
            wave.state_controls(2, 1, 1, exposure=2)
        for value in (False, 0.0, "0"):
            with self.assertRaises(TypeError):
                wave.solve(value, *BASE[1:])
            with self.assertRaises(TypeError):
                wave.solve(*BASE, n=value)

    def test_cost_before_bisection_or_power(self):
        with patch.object(drive, "bisect", side_effect=AssertionError):
            with self.assertRaises(wave.WorkLimit):
                wave.solve(*BASE, max_steps=29)
        with self.assertRaises(wave.WorkLimit):
            wave.exp_cap(2, 10**8)
        with self.assertRaises(wave.WorkLimit):
            wave.rounded_exp(10**8)
        with self.assertRaises(wave.WorkLimit):
            wave.solve(*BASE, order=10**8)


class FrontGeometry(unittest.TestCase):
    @staticmethod
    def independent(M, c, r, R):
        """Partition in time at wall hits and integrate each linear piece."""
        speeds = tuple(M-z for z in (max(Q(1), c-r), c, c+r))
        times = sorted({Q(0), R} | {R/abs(s) for s in speeds if abs(s) > 1})
        envelope, peak = {}, Q(0)
        integrals = []
        for end in (0, 2):
            values = []
            for t in times:
                positions = [max(-R, min(R, v*t)) for v in speeds]
                values.append(abs(positions[1]-positions[end])*(2*R)**2)
                envelope[t] = max(envelope.get(t, 0), values[-1])
            peak = max(peak, max(values))
            integrals.append(sum((times[i]-times[i-1])*(values[i]+values[i-1])/2
                                 for i in range(1, len(times))))
        return max(integrals), peak, envelope

    def test_exact_areas_and_times(self):
        rng = random.Random(53)
        for _ in range(220):
            M, R = (Q(rng.randrange(30), 6) for _ in range(2))
            c = 1+Q(rng.randrange(1, 35), 7)
            r = Q(rng.randrange(41), 9)
            total, peak, envelope = self.independent(M, c, r, R)
            g = wave.geometry(M, c, r, R)
            self.assertEqual(g["spacetime"], total)
            self.assertEqual(g["each_slice"], peak)
            for t, expected in {**envelope, Q(-1): 0, R+1: 0}.items():
                self.assertEqual(wave.geometry(M, c, r, R, at=t)["fixed_slice"], expected)
            # The alternate center balances the two endpoint errors.
            a = g["alignment"]
            w = a["strength"]
            self.assertGreater(w, 1)
            self.assertLessEqual(a["lower"], w)
            self.assertLessEqual(w, a["upper"])
            self.assertLessEqual(a["loss"], total)
            for end in (a["lower"], a["upper"]):
                v, _, _ = self.independent(M, (w+end)/2, abs(w-end)/2, R)
                # A second independent integration using just the requested pair.
                cuts = sorted({Q(0), R} | {R/abs(M-q) for q in (w, end) if abs(M-q) > 1})

                def gap(t):
                    return abs(min(R, max(-R, (M-w)*t))-min(R, max(-R, (M-end)*t)))

                mass = sum((b-a0)*(gap(b)+gap(a0))/2 for a0, b in zip(cuts, cuts[1:]))
                self.assertEqual(a["loss"], mass*(2*R)**2)
                self.assertLessEqual(v, a["loss"])

    def test_report_radius_preserves_optimization_interval(self):
        out = wave.residual(0, Q(5, 2), Q(1, 9), 2, (1, 1, 1, 0))
        radius_line = next(line for line in wave.report(out).splitlines()
                           if line.startswith("Relative Mach radius"))
        r = Q(radius_line.split()[-1])
        self.assertEqual(r, Q(1, 12))
        self.assertEqual(wave.alignment(0, 2-r, 2+r, 1), out["state"]["geometry"]["alignment"])

    def test_exterior_times_have_no_field_data(self):
        for t in (Q(-3, 7), 0, 1, Q(8, 7)):
            out = wave.residual(0, Q(5, 2), Q(4, 3), 2, (1, 1, 1, 0), at=t)
            geom = out["state"]["geometry"]
            self.assertEqual(geom["in_forward_box"], 0 <= t <= 1)
            self.assertEqual("empty slice" in wave.report(out), t < 0 or t > 1)
            if t < 0 or t > 1:
                self.assertEqual(geom["fixed_slice"], 0)

    def test_harmonic_and_open_endpoint(self):
        g = wave.geometry(0, 3, 1, 1)
        self.assertEqual(g["spacetime"], Q(1, 3))
        self.assertEqual(g["alignment"]["strength"], Q(8, 3))
        self.assertEqual(g["alignment"]["loss"], Q(1, 4))
        self.assertFalse(g["alignment"]["open_lower"])
        h = wave.geometry(1, 2, 1, 1)
        self.assertTrue(h["alignment"]["open_lower"])
        self.assertEqual(h["spacetime"], 2)
        self.assertEqual(h["alignment"]["strength"], Q(7, 4))
        self.assertEqual(h["alignment"]["loss"], Q(3, 2))

    def test_geometry_invalid(self):
        for args in ((0, 0, 1, 2), (1, 1, 1, 0), (1, 4, 3, 1), (0, 1, 2, -1)):
            with self.assertRaises(ValueError):
                wave.alignment(*args)
        for args in ((1, 1, 0, 3), (1, 2, -1, 1), (-1, 2, 0, 1)):
            with self.assertRaises(ValueError):
                wave.geometry(*args)
        with self.assertRaises(TypeError):
            wave.geometry(1, 2, 1, 2, at=0.1)

    def test_joint_tolerance(self):
        for order in (1, 2, 3, 7):
            for args, flow in ((BASE, wave.ZERO_FLOW), (WEAK, VORTEX)):
                out = wave.solve(*args, order=order, joint=True, flow=flow, at=Q(1, 4))
                state = out["state"]
                self.assertLessEqual(out["heat"]["mach_and_same_readout"], args[2])
                self.assertLessEqual(out["radius"], out["joint"]["limit"])
                self.assertLessEqual(state["off_band"], args[2])
                self.assertLessEqual(state["spacetime_moment"], args[2]**order)
                self.assertLessEqual(state["each_slice_moment"], args[2]**order)
                self.assertLessEqual(state["fixed_slice_moment"], state["each_slice_moment"])
                self.assertEqual(state["geometry"]["time"], Q(1, 4))
        r = wave.solve(*BASE, joint=True)
        self.assertEqual(r["steps"], 79)
        self.assertEqual(r["center"], Q(4835703278458516698824707, 2417851639229258349412352))
        with self.assertRaises(TypeError):
            wave.solve(*BASE, joint=1)
        with self.assertRaises(wave.WorkLimit):
            wave.solve(*BASE, joint=True, max_steps=78)


class Interface(unittest.TestCase):
    def test_joint_slice_cli(self):
        args = ("5/2", "1/10000", "--joint", "--at", "1/4", "--box", "1", "1", "1", "0")
        p = self.run_cli(*args, "--json")
        self.assertEqual(p.returncode, 0, p.stderr)
        r = json.loads(p.stdout)
        self.assertEqual(r["joint"]["moment_target"], "1/100000000")
        self.assertEqual(r["state"]["geometry"]["time"], "1/4")
        self.assertLess(Q(r["state"]["fixed_slice_moment"]), Q(1, 10**8))
        p = self.run_cli("5/2", "--trial", "2", "--joint", "--box", "1", "1", "1", "0")
        self.assertEqual(p.returncode, 2)
        self.assertFalse(p.stdout)

    def run_cli(self, *args):
        path = Path(__file__).with_name("wave.py")
        return subprocess.run([sys.executable, "-B", "-W", "error", str(path), *args],
                              capture_output=True, text=True, check=False)

    def test_json_and_outward_rounding(self):
        p = self.run_cli("5001/10000", "1e-2", "--k", "2", "--box", "2", "3", "1", "1",
                         "--n", "1", "--flow", "2", "1/4", "-1/4", "0", "0", "--json")
        self.assertEqual(p.returncode, 0, p.stderr)
        r = json.loads(p.stdout)
        self.assertEqual(r["center"], "335569480031/335544320000")
        self.assertEqual(r["flow"][2], "-1/4")
        self.assertEqual(r["state"]["refined_jump"], "4")
        p = self.run_cli("5/2", "--trial", "2", "--noise", "1e-6", "--box", "1", "1", "1", "0")
        self.assertEqual(p.returncode, 0, p.stderr)
        expected = wave.residual(0, Q(5, 2), Q(1, 10**6), 2, BOX)
        for name, exact in zip(wave.TERMS, expected["heat"]["upper"]):
            value = next(line.split()[1] for line in p.stdout.splitlines()
                         if line.startswith("  "+name+" "))
            self.assertGreaterEqual(Q(value), exact)

    def test_cli_rejects_bad_requests_without_results(self):
        for code, args in ((2, ("1/2", "1")), (2, ("1", "1", "--trial", "2")),
                           (2, ("1", "1", "--noise", "0")), (2, ("1",)),
                           (3, ("5/2", "1/10000", "--max-steps", "29")),
                           (3, ("1e900000000", "1"))):
            p = self.run_cli(*args, "--box", "1", "1", "1", "0")
            self.assertEqual(p.returncode, code, p.stderr)
            self.assertFalse(p.stdout)
            self.assertNotIn("Traceback", p.stderr)


if __name__ == "__main__":
    unittest.main()
