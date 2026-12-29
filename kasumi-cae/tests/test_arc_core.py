"""Analytic and independent quadrature checks of the cylindrical moving slab."""

import math
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from unittest.mock import patch

import project as pr
from solvers.arc_core import CHANNELS, DEFECTS, evaluate
from solvers.impact_interval import I


def case(**changes):
    return evaluate(pr.checked("arc", pr.select("arc") | changes))


def nodes(order):
    """Decimal Gauss-Legendre nodes for independent integration in the test."""
    for j in range(1, order + 1):
        x = D(math.cos(math.pi * (j - 0.25) / (order + 0.5)))
        for _ in range(10):
            a, b = D(0), D(1)
            for k in range(1, order + 1):
                a, b = b, ((2 * k - 1) * x * b - (k - 1) * a) / k
            slope = order * (a - x * b) / (1 - x**2)
            step = b / slope
            if abs(step) < D("1e-103"):
                break
            x -= step
        else:
            raise AssertionError("Quadrature node did not converge")
        yield x, 2 / ((1 - x**2) * slope**2)


class ArcCore(unittest.TestCase):
    def encloses(self, interval, x):
        self.assertLessEqual(interval.lo, F(x))
        self.assertGreaterEqual(interval.hi, F(x))

    def test_exact_matched_shot_and_individual_faces(self):
        # Both base fluids and the reference solid have ρ=1→2, p=1/2→5/2,
        # and relative speed 2→1. Both time limits are attained at T=1.
        s, q, _ = case(
            mach=0,
            gamma=2,
            material_gamma=2,
            density=1,
            offset=0,
            curl=0,
            alpha=0.01,
            nu=1,
            stiffness=1,
            duration=1,
            drift=1,
            slip=1,
            tension=0.25,
            exchange=0.25,
        )
        self.assertEqual(s["gas_ratio"], I(2))
        self.assertEqual(s["J"], I(F(1, 2)))
        self.assertEqual(s["horizon"], I(1))
        self.assertEqual(s["mechanical_cap"], I(1))
        self.assertEqual(s["cap"], s["thermal_cap"])
        self.assertEqual(q["exposure"], I(2))
        self.assertEqual(q["shock_lower"], I(4))
        self.assertEqual(q["reference"], I(1))
        self.assertEqual(q["storage"], I(0))
        self.assertEqual(q["bottom"], I(0))
        self.assertEqual(q["z_plus"], I(F(307, 50)))
        self.assertEqual(q["z_minus"], -q["z_plus"])
        self.assertEqual(q["capillary_impulse"], I(1))
        self.assertEqual(q["capillary_power"], I(0))
        self.assertEqual(q["viscous"], I(F(1, 5000)))
        self.assertEqual(q["solid"], I(F(7, 10000)))
        self.assertEqual(q["slip"], I(F(3, 50)))
        with localcontext() as ctx:
            ctx.prec = 105
            pi = D(
                "3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982"
            )
            lower = 2 - D(3).sqrt() / 4 - pi / 6
            sigma = D("1.25").ln()
            decay = 1 - D(-2).exp()
            self.encloses(s["lower_area"], lower)
            self.encloses(q["initial"], 30 + lower)
            self.encloses(q["final"], 30 + lower)
            self.encloses(q["x_minus"], -10 - lower)
            self.encloses(q["x_plus"], 25 + lower / 2)
            self.encloses(q["work_reduction"], lower / 2)
            self.encloses(q["work"], 11 - lower / 2 - 5 * sigma / 4)
            self.encloses(q["lower_shock"], lower)
            self.encloses(q["gas_shock"], 3 - lower)
            self.encloses(q["shock"], 4 + 5 * sigma / 4)
            self.encloses(q["width"], 5 * sigma)
            self.encloses(q["drag"], 6 * decay)
            self.encloses(q["top"], 6 * decay + D(".0609"))
            self.encloses(q["exterior"], 6 * decay + D("15.0609") - lower / 2)
            for name, sign in (("plus", 1), ("minus", -1)):
                ds = sigma * (6 + 2 * (D(4 + sign) / (2 + sign)).ln())
                flow = D("3.6") * (D(".01015") + (1 - D(".25") * sign) * decay)
                self.encloses(q["entropy_shock_" + name], ds)
                self.encloses(q["entropy_slip_" + name], D(".036") / (3 + sign))
                self.encloses(q["entropy_" + name], ds + flow / (2 + sign))

    def test_integrate_original_vortex_directly(self):
        # Independent high-precision quadrature of the 2-D curved domains.
        # No logarithmic primitive, moment expansion or arctangent here.
        with localcontext() as ctx:
            ctx.prec = 110
            rule = list(nodes(72))

            def integrate(a, b, fun):
                return (
                    sum(w * fun((x * (b - a) + a + b) / 2) for x, w in rule)
                    * (b - a)
                    / 2
                )

            self.assertLess(abs(sum(w for _, w in rule) - 2), D("1e-95"))
            lo, half = D("-2.5"), D("0.5")
            for sign in (-1, 1):
                s, _, _ = case(curl=sign * 2)

                def sound(x, sign=sign):
                    return 1 - sign * x / (1 + D("6.25") * x**2)

                def strip(z):
                    return integrate(lo, -half - (1 - z**2).sqrt(), sound)

                lower = 2 * integrate(D(0), half, strip)
                self.encloses(s["lower_weighted"], lower)
                for key, fun in (
                    ("weighted", sound),
                    ("inverse_weighted", lambda x: 1 / sound(x)),
                ):
                    result = sum(
                        integrate(lo + D(j) / 4, lo + D(j + 1) / 4, fun)
                        for j in range(12)
                    )
                    self.encloses(s[key], result)
                    self.assertLess(s[key].width, F(1, 10**65))

    def test_unchanged_observations_and_sharp_limits(self):
        for n in (2.0, 12.0):
            p = {
                "gamma": 2,
                "material_gamma": 2,
                "density": 1,
                "offset": 0,
                "shock_mach": n,
            }
            s, mid, _ = case(**p, fraction=0.5)
            self.assertEqual(s["cap"], s["thermal_cap" if n == 2 else "mechanical_cap"])
            self.assertGreater(mid["width"].lo, 0)
            for ratio in (0.000001, 0.25, 0.75, 0.999999):
                ss, q, _ = case(**p, fraction=ratio)
                self.assertEqual(ss | {"rate": s["rate"]}, s)
                for key in (
                    "drag",
                    "solid",
                    "slip",
                    "viscous",
                    "initial",
                    "final",
                    "exterior",
                    "entropy",
                ):
                    self.assertEqual(q[key], mid[key])
                for key in ("total", "shock", "work"):
                    lo, hi = q[key + "_lower"], q[key + "_upper"]
                    self.assertGreater(q[key].lo, lo.hi)
                    self.assertLess(q[key].hi, hi.lo)
                    self.encloses(mid[key] - q[key + "_center"], 0)
                    delta = (F(str(ratio)) - F(1, 2)) * q["width"]
                    self.encloses(
                        q[key] - mid[key] - (-delta if key == "work" else delta), 0
                    )

    def test_each_boundary_independent_of_allocation(self):
        # A separately perturbed flux must break closure.
        with (
            patch("solvers.arc_core._top_current", return_value=I(1)),
            self.assertRaisesRegex(ArithmeticError, "上面"),
        ):
            case()
        with (
            patch("solvers.arc_core._isentropic", return_value=I(0)),
            self.assertRaisesRegex(ArithmeticError, "軸方向"),
        ):
            case()

    def test_change_of_frame_pressure_shift_and_exchange(self):
        state, base, _ = case()
        fast, boost, _ = case(mach=1000)
        self.assertEqual(fast["D"], I(998))
        self.assertEqual(state["curl_post"], I(F(3, 4)))
        self.assertEqual(boost, base)
        _, high, _ = case(tension=100)
        self.assertLess(high["work"].hi, 0)
        for key in (*CHANNELS, "total_center", "entropy", "top"):
            self.assertEqual(high[key], base[key])
        self.encloses(high["work_reduction"] - 200 * base["work_reduction"], 0)
        self.encloses(
            high["exterior"] - base["exterior"] - high["work"] + base["work"], 0
        )
        _, transfer, _ = case(exchange=0.99, capacity=1.0)
        for key in CHANNELS:
            self.assertEqual(transfer[key], base[key])
        self.assertLess(transfer["entropy_plus"].hi, base["entropy_plus"].lo)
        self.assertGreater(transfer["entropy_minus"].lo, base["entropy_minus"].hi)
        _, shifted, _ = case(energy=-7.5, capacity=3.0)
        self.assertNotEqual(shifted["initial"], base["initial"])
        self.encloses(shifted["exterior"] - base["exterior"], 0)
        self.assertEqual(shifted["total"], base["total"])

    def test_weak_shock_and_extreme_profiles(self):
        for inputs in [
            {
                "shock_mach": 1.000001,
                "gamma": 1000,
                "material_gamma": 1.0001,
                "offset": 1e6,
            },
            {
                "shock_mach": 1000,
                "gamma": 1.0001,
                "curl": -1000,
                "radius": 100,
                "variation": 0.999999,
            },
            {
                "curl": 1000,
                "radius": 0.001,
                "variation": 0.000001,
                "density": 1e-6,
                "duration": 1e-8,
            },
            {"mach": 5e-324, "curl": 5e-324, "energy": 5e-324, "offset": 5e-324},
        ]:
            with self.subTest(**inputs):
                s, q, _ = case(**inputs)
                self.assertGreater(s["sound_min"].lo, F(1, 2))
                self.assertGreater(s["cap"].lo, s["reference_rate"].hi)
                for key in CHANNELS:
                    self.assertGreater(q[key].lo, 0)
                for key in DEFECTS:
                    self.assertEqual(q[key].lo, 0)
                    self.assertLess(q[key].hi, F(1, 10**30))
