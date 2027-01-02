"""Independent cylindrical Euler integration and mechanical inversion checks."""

import json
import math
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import pairwise, product

from scipy.integrate import quad, solve_ivp

from solvers import annulus as model
from solvers.sweep_box import ONE, Box


def _direct():
    """Integrate the original two Euler equations in x; stop at V=2x."""

    def derivative(x, state):
        R, V = state[:2]
        W = V - 2 * x
        S = 1.25 * R
        P = S * R / 2
        den = W**2 - S
        dr = R * (V - W * (2 + V / x)) / den
        dv = (S * (2 + V / x) - W * V) / den
        return dr, dv, x * R * V**2 / 2, x * P, -x * P * (dv + V / x)

    def hit(x, state):
        return state[1] - 2 * x

    hit.terminal = True
    return solve_ivp(
        derivative,
        (1 / 8, 5 / 8),
        (2, 1.25, 0, 0, 0),
        events=hit,
        method="DOP853",
        dense_output=True,
        rtol=1e-13,
        atol=1e-15,
    )


def _taps(b, t, T0, alpha, mu, eta):
    """Integrate radial momentum directly, without the stress primitives."""
    q = b * t**2
    H = 2 * b**2 * t**3
    slope = 6 * b**2 * t**2
    rm, rL, rO = (math.sqrt(q**2 + 2 * y) for y in (1 / 16, 1 / 8, 3 / 8))

    def accel(r):
        return slope / r - H**2 / r**3

    def liquid(r):
        return accel(r) + alpha * H / r + 4 * mu * H / r**3

    def solid(r):
        strain = r**2 / (r**2 - q**2 + b**2)
        return 3 * accel(r) + 2 * (strain - 1 / strain) / r + 4 * eta * H / r**3

    Tm = T0 + quad(liquid, q, rm)[0]
    TL = Tm + quad(liquid, rm, rL)[0]
    TO = TL + quad(solid, rL, rO)[0]
    return {"T0": T0, "Tm": Tm, "TL": TL, "TO": TO}


def _values(row):
    return {k: v["rk"] for k, v in row.items()}


class Annulus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model.run()
        cls.budget = cls.data["budget"]
        cls.point = _values(cls.budget)

    def enclosed(self, row, x):
        self.assertLessEqual(row["lo"], Q(x) * ONE)
        self.assertGreaterEqual(row["hi"], Q(x) * ONE)

    def test_independent_euler_and_first_contact(self):
        ref = _direct()
        self.assertEqual(ref.status, 1)
        b = ref.t[-1]
        R, V, kinetic, internal, compression = ref.y[:, -1]
        t = self.data["time"]
        self.assertAlmostEqual(V, 2 * b, delta=2e-14)
        for key, value in (
            ("b", b),
            ("P", 1.25 * R**2 / 2),
            ("kinetic", 8 * t**7 * kinetic),
            ("internal", 8 * t**7 * internal),
            ("compression", t**7 * compression),
        ):
            self.enclosed(self.budget[key], float(value))
            self.assertAlmostEqual(self.point[key], value, delta=2e-11)

        def axial(x):
            rho, u = ref.sol(x)[:2]
            label = t**6 * x * rho * (u - 2 * x)
            return (label + label**2 / 2) / 8

        for sample in self.data["samples"]:
            row = _values(sample)
            x = row["r"] / t**2
            rho, u = ref.sol(x)[:2]
            self.assertAlmostEqual(row["rho"], t**2 * rho, delta=2e-11)
            self.assertAlmostEqual(row["u"], t * u, delta=2e-11)
            self.assertAlmostEqual(row["axial"], axial(x), delta=2e-11)
            if 1 / 8 + 1e-6 < x < b - 1e-6:
                grad = (axial(x + 1e-6) - axial(x - 1e-6)) / (2e-6 * t**2)
                self.assertAlmostEqual(row["gradient"], grad, delta=2e-9)

    def test_jumps_and_receiver_profiles(self):
        t = self.data["time"]
        rows = self.data["samples"]
        left, right, wall = map(_values, (self.data["upstream"], rows[0], rows[-1]))
        self.assertEqual(left["axial"], right["axial"])
        self.assertEqual(right["gradient"], 2 * left["gradient"])
        self.assertEqual(wall["axial"], 0)
        for a, b in pairwise(rows):
            self.assertLess(a["r"]["hi"], b["r"]["lo"])
        for trace in (left, right):
            rel = trace["u"] - t / 4
            self.assertAlmostEqual(trace["rho"] * rel, 2 * t**3)
            self.assertAlmostEqual(
                trace["pressure"] + trace["rho"] * rel**2, 4.5 * t**4
            )
            self.assertAlmostEqual(
                2 * trace["pressure"] / trace["rho"] + rel**2 / 2, 3 * t**2
            )
        liquid, solid = (
            list(map(_values, self.data["receiver"][k])) for k in ("liquid", "solid")
        )
        self.assertAlmostEqual(liquid[0]["u"], wall["u"])
        self.assertAlmostEqual(liquid[0]["rr"], -wall["pressure"])
        for key in ("r", "rr", "rz", "u"):
            self.assertAlmostEqual(liquid[-1][key], solid[0][key])
        self.assertAlmostEqual(solid[-1]["rr"], self.point["outerStress"])
        for row in liquid + solid:
            self.assertAlmostEqual(row["r"] * row["u"], self.point["H"])
            self.assertAlmostEqual(row["r"] ** 2 - self.point["q"] ** 2, 2 * row["y"])
        for row in solid:
            self.assertAlmostEqual(row["axial"], (t - 1) / 2)
            self.assertAlmostEqual(row["r"] * row["rz"], 1.5 * (row["y"] - 1 / 8))
            stretch = row["r"] ** 2 / (self.point["b"] ** 2 + 2 * row["y"])
            self.assertAlmostEqual(row["stored"], stretch + 1 / stretch - 2)
            self.assertAlmostEqual(
                row["hoop"] - row["rr"],
                2 * (stretch - 1 / stretch) + row["u"] / (4 * row["r"]),
            )

    def test_energy_and_independent_receiver_quadrature(self):
        d = self.point
        t = self.data["time"]
        q, H, rL, rO = (d[k] for k in ("q", "H", "rL", "rO"))
        predicted = _taps(d["b"], t, -d["wallP"], 1 / 4, 1 / 32, 1 / 16)
        for k, v in predicted.items():
            self.assertAlmostEqual(self.data["probes"][k]["rk"], v, delta=4e-14)
        for k, value in (
            ("shock", t**7 / 16),
            ("drag", quad(lambda r: r * (H / r) ** 2 / 4, q, rL)[0]),
            ("liquid", quad(lambda r: r * (H / r**2) ** 2 / 8, q, rL)[0]),
            ("solid", quad(lambda r: r * (H / r**2) ** 2 / 4, rL, rO)[0]),
            ("slip", 3 / 16),
        ):
            self.assertAlmostEqual(d[k], value, delta=4e-14)
            self.enclosed(self.data["estimate"][k], value)
            self.assertGreater(self.budget[k]["lo"], 0)
        terms = (
            *model.CHANNELS,
            "rev",
            "compression",
            "kinetic",
            "liquidWork",
            "solidWork",
            "axialWork",
        )
        self.assertAlmostEqual(
            sum(d[k] for k in terms),
            d["incoming"] + d["outerPower"] + d["sleevePower"],
            delta=1e-12,
        )
        for key in (
            "internalResidual",
            "gasResidual",
            "receiverResidual",
            "splitResidual",
            "totalResidual",
        ):
            self.enclosed(self.budget[key], 0)
            self.assertLess(abs(d[key]), 1e-12)
            self.assertLess(self.budget[key]["error"] / ONE, 6e-7)

    def test_taps_only_distinct_materials_and_prestress(self):
        b, t = 0.3, 1.1
        taps = _taps(b, t, -11, 0.7, 0.12, 0.05)
        taps.update(gamma=0.44, s=0.4)
        answers = model.recover(b, t, taps)
        for key, truth in zip(model.COEFFICIENTS, (0.7, 0.12, 0.05, 1.1), strict=True):
            self.assertAlmostEqual(answers[key], truth, delta=3e-13)
        with self.assertRaises(ArithmeticError):
            model.recover(b, t, {**taps, "s": 0})

    def test_six_probe_uncertainty(self):
        probes = _values(self.data["probes"])
        estimate = self.data["estimate"]
        self.assertGreater(estimate["det"]["lo"], 0)
        for key, val in zip(
            model.COEFFICIENTS, (1 / 4, 1 / 32, 1 / 16, 3 / 4), strict=True
        ):
            self.enclosed(estimate[key], val)
        for signs in product((-1, 1), repeat=6):
            noisy = {
                k: probes[k] + self.data["noise"] * sign
                for k, sign in zip(model.TAPS, signs, strict=True)
            }
            recovered = model.recover(self.point["b"], self.data["time"], noisy)
            for k, val in recovered.items():
                # The reference here is binary64, including its perturbed inputs.
                bound = estimate[k]["error"] / ONE
                self.assertLessEqual(
                    abs(val - estimate[k]["rk"]), bound + 4 * math.ulp(val)
                )
        for k in model.CHANNELS:
            self.assertLess(estimate[k]["error"] / ONE, 4.6e-6)

    def test_high_precision_mechanical_inversion(self):
        """Unfactored primitives, exact probe offsets, extended precision."""
        with localcontext() as ctx:
            ctx.prec = 90
            t = Decimal(self.data["time"])
            probes = {k: Decimal(v["rk"]) for k, v in self.data["probes"].items()}
            estimate = self.data["estimate"]
            for b in (Decimal(self.point["b"]), Decimal(1) / 16, Decimal(2) ** 16):
                q = b * t**2
                H = 2 * b**2 * t**3
                D = q**2 - b**2
                rm, rL, rO = ((q**2 + Decimal(k) / 8).sqrt() for k in (1, 2, 6))
                a1, a2 = H * (rm / q).ln(), H * (rL / rm).ln()
                m1 = 2 * H * (1 / q**2 - 1 / rm**2)
                m2 = 2 * H * (1 / rm**2 - 1 / rL**2)
                m3 = 2 * H * (1 / rL**2 - 1 / rO**2)
                det = a2 * m1 - a1 * m2
                observed = model.recover(
                    Box.of(Q(b)),
                    Box.of(Q(t)),
                    {k: Box.of(Q(x)) for k, x in probes.items()},
                )
                self.assertGreater(observed["det"].lo, 0)
                self.assertLessEqual(observed["det"].lo, Q(det) * ONE)
                self.assertGreaterEqual(observed["det"].hi, Q(det) * ONE)
                if b != Decimal(self.point["b"]):
                    continue
                inertia = [
                    6 * b**2 * t**2 * r.ln() + H**2 / (2 * r**2)
                    for r in (q, rm, rL, rO)
                ]
                elastic = [(r**2 - D).ln() - 2 * r.ln() - D / r**2 for r in (rL, rO)]
                for signs in product((-1, 1), repeat=6):
                    T0, Tm, TL, TO, gamma, s = (
                        probes[k] + Decimal(sign) / 10**6
                        for k, sign in zip(model.TAPS, signs, strict=True)
                    )
                    d1 = Tm - T0 - inertia[1] + inertia[0]
                    d2 = TL - Tm - inertia[2] + inertia[1]
                    d3 = (
                        TO
                        - TL
                        - 3 * (inertia[3] - inertia[2])
                        - elastic[1]
                        + elastic[0]
                    )
                    alpha = (d2 * m1 - d1 * m2) / det
                    mu = (a2 * d1 - a1 * d2) / det
                    for key, truth in (
                        ("alpha", alpha),
                        ("mu", mu),
                        ("eta", d3 / m3),
                        ("beta", gamma / s),
                        ("drag", alpha * H * (a1 + a2)),
                        ("liquid", mu * H * (m1 + m2)),
                        ("solid", H * d3),
                        ("slip", gamma * s),
                    ):
                        self.enclosed(estimate[key], Q(truth))

    def test_log_and_absolute_bounds(self):
        with localcontext() as ctx:
            ctx.prec = 90
            for x in (Q(1, 2**112), Q(1, 3), Q(1), Q(5, 4), Q(2), Q(2**200)):
                interval = model._log(Box.of(x))
                exact = Q((Decimal(x.numerator) / Decimal(x.denominator)).ln())
                self.assertLessEqual(interval.lo, exact * ONE)
                self.assertGreaterEqual(interval.hi, exact * ONE)
        with self.assertRaises(ArithmeticError):
            model._log(Box(-1, 1))
        d = self.data
        self.assertEqual(json.loads(model.encode(d)), d)
        for row in [
            d["budget"],
            d["estimate"],
            d["probes"],
            d["upstream"],
            *d["samples"],
            *d["receiver"]["liquid"],
            *d["receiver"]["solid"],
        ]:
            for v in row.values():
                error = max(abs(Q(v["rk"]) * ONE - v[k]) for k in ("lo", "hi"))
                self.assertEqual(v["error"], math.ceil(error))
        self.assertLess(self.budget["b"]["error"] / ONE, 6.63e-9)

    def test_refinement_and_mach_range(self):
        old = None
        for n in (32, 64, 128, 256):
            new = model.run(steps=n)["budget"]
            if old:
                for k in ("b", "wallP", "kinetic", "compression"):
                    self.assertLess(new[k]["error"] * 7, old[k]["error"])
            old = new
        for M in (math.nextafter(1.0, 2.0), 1.001, 3, 100, 1e6):
            data = model.run(steps=64, mach=M)
            self.assertGreater(data["budget"]["shock"]["rk"], 0)
            self.assertGreater(data["estimate"]["det"]["lo"], 0)
            self.enclosed(data["budget"]["splitResidual"], 0)
            self.assertTrue(data["budget"]["front"]["hi"] < data["budget"]["q"]["lo"])

    def test_invalid_input(self):
        for steps in (False, 0, 32.0, 17, -32):
            with self.assertRaises(ValueError):
                model.run(steps=steps)
        for v in (False, 0, -1, "2", math.nan, math.inf):
            with self.assertRaises(ValueError):
                model.run(mach=v)
            with self.assertRaises(ValueError):
                model.run(time=v)
        with self.assertRaises(ValueError):
            model.run(mach=1)
