"""Continuum enclosures and an independent double-precision integration."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

import numpy as np

from solvers import release
from solvers import thermal_rays as rays

ROOT = Path(__file__).resolve().parents[1]


def integrate(axial, feedback, n):
    """Diagnostic Heun solve, with both waves in the same physical orientation.

    Integrate local powers to evolve reservoir temperature, without the
    instantaneous energy closure or the interval solver's difference PDE.
    This calculation is a cross-check only.
    """
    h = 1 / n
    p = float(axial["pressure"][0])
    layer = axial["thin_layer"]
    hit = float(layer["impact_time"][0])
    water = float(axial["waves"]["water"]["loss_rate"][0])
    solid = float(axial["waves"]["release"]["loss_rate"][0])
    gas = float(layer["gas_shock"]["loss_rate"][0])

    def source(t, heat, r, l):
        axial_heat = t * solid + min(t, hit) * water + max(0, t - hit) * gas
        temperature = axial_heat + heat.sum()
        return (1 + feedback * temperature) * (l - r) / 32

    def powers(v, tau, s):
        heating = np.trapezoid(tau * s, dx=h, axis=1)
        return np.array(
            [
                (v[0, -1] - v[1, 0]) ** 2,
                heating[0] + heating[1],
                heating[2],
                p * (v[1, -1] - v[2, 0]) ** 2,
            ]
        )

    def update(r, l, ds):
        rr = np.empty_like(r)
        ll = np.empty_like(l)
        rr[:, 1:] = r[:, :-1] + ds[0]
        ll[:, :-1] = l[:, 1:] - ds[1]
        rr[0, 0] = ll[0, 0]
        ll[2, -1] = rr[2, -1]
        # tau is continuous through the two faces, and equals
        # coefficient times right minus left velocity.
        for j, c in enumerate((1.0, p)):
            tau = (ll[j + 1, 0] - rr[j, -1]) / (1 + 1 / c)
            ll[j, -1] = rr[j, -1] + tau
            rr[j + 1, 0] = ll[j + 1, 0] - tau
        return rr, ll

    x = np.linspace(0, 1, n + 1)
    r = np.zeros((3, n + 1))
    r[1] = 8 * x**2 * (1 - x) ** 2
    l = r.copy()
    heat = np.zeros(4)
    for j in range(n):
        a = source(j * h, heat, r, l)
        first = powers((r + l) / 2, l - r, a)
        rp, lp = update(r, l, (h * a[:, :-1], h * a[:, 1:]))
        b = source((j + 1) * h, heat + h * first, rp, lp)
        second = powers((rp + lp) / 2, lp - rp, b)
        r, l = update(
            r, l, ((a[:, :-1] + b[:, 1:]) * h / 2, (a[:, 1:] + b[:, :-1]) * h / 2)
        )
        heat += h * (first + second) / 2
        if j + 1 == n // 16:
            profile = ((r + l) / 2, l - r)
    energy = np.trapezoid((r * r + l * l) / 2, dx=h, axis=1).sum()
    return dict(zip(rays.CHANNELS, heat, strict=True)), energy, (r + l) / 2, profile


class ThermalRaysTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.axial = release.solve()["direct"]
        cls.data = rays.solve(256, profile="1/16", point=("1/16", "3/8"))

    def encloses(self, box, v):
        lo, hi = map(Q, box)
        self.assertLessEqual(lo, v)
        self.assertLessEqual(v, hi)

    def test_independent_evolution(self):
        n = 1024
        hot = integrate(self.axial, 1, n)
        cold = integrate(self.axial, 0, n)
        for key, (heat, energy, velocity, profile) in (("hot", hot), ("frozen", cold)):
            run = self.data[key]
            self.encloses(run["energy"], energy)
            for name, q in heat.items():
                self.encloses(run["heat"][name], q)
            for name, v in zip(
                ("gas_at_water", "water_at_gas", "water_at_solid", "solid_at_water"),
                (velocity[0, -1], velocity[1, 0], velocity[1, -1], velocity[2, 0]),
                strict=True,
            ):
                self.encloses(run["contact"][name], v)
            for j, layer in enumerate(("gas", "water", "solid")):
                for i, field in enumerate(("velocity", "traction")):
                    saved = np.array(
                        self.data["profile"][key][layer][field], dtype=float
                    )
                    control = profile[i][j, :: n // 256]
                    self.assertTrue((saved[:, 0] <= control).all())
                    self.assertTrue((saved[:, 1] >= control).all())
        self.encloses(self.data["energy_change"], hot[1] - cold[1])
        for name in rays.CHANNELS:
            self.encloses(self.data["heat_change"][name], hot[0][name] - cold[0][name])
        change = self.data["hot_minus_frozen"]["1"]
        self.encloses(change["solid_at_water"], hot[2][2, 0] - cold[2][2, 0])

    def test_between_steps_and_difference(self):
        # At t=1/16 these odd meshes all use whole space-time rectangles.
        # Check both physical ends of every layer against a finer time step.
        hot, cold = (integrate(self.axial, beta, 1024)[3] for beta in (1, 0))
        change = np.subtract(hot, cold)
        for n in (15, 31, 63, 127):
            saved = rays.solve(n, profile="1/16")["profile"]
            for key, control in (
                ("hot", hot),
                ("frozen", cold),
                ("hot_minus_frozen", change),
            ):
                for j, layer in enumerate(("gas", "water", "solid")):
                    for i, field in enumerate(("velocity", "traction")):
                        for end in (0, -1):
                            self.encloses(
                                saved[key][layer][field][end], control[i][j, end]
                            )

    def test_conservation_and_sensitivity(self):
        r = self.data
        for key in ("hot", "frozen"):
            self.assertEqual(
                r[key]["heat"]["shock"], self.axial["thin_layer"]["total_loss"]
            )
            self.encloses(r[key]["mass"], Q(8, 15))
            self.encloses(r[key]["balance"], 0)
            self.assertTrue(all(Q(box[0]) > 0 for box in r[key]["heat"].values()))
        self.encloses(r["balance_change"], 0)
        self.assertEqual(r["heat_change"]["shock"], ["0", "0"])
        self.assertLess(Q(r["energy_change"][1]), Q("-0.000052"))
        self.assertGreater(
            Q(r["hot_minus_frozen"]["1"]["solid_at_water"][0]), Q("0.0001529")
        )
        for key in ("drag", "slip"):
            self.assertLess(Q(r["heat_change"][key][1]), Q("-0.000011"))
        for key in ("fluid", "solid"):
            self.assertGreater(Q(r["heat_change"][key][0]), Q("0.000027"))
        # Independent scalar interval subtraction cannot decide this sign.
        a, b = (r[k]["contact"]["solid_at_water"] for k in ("hot", "frozen"))
        self.assertLess(Q(a[0]) - Q(b[1]), 0)

    def test_clock_against_exact_constant_rates(self):
        # Compare both primitive variables and both integrated ones with
        # closed forms. Use nonuniform steps and k at the allowed endpoints.
        with localcontext() as ctx:
            ctx.prec = 80

            def exact(rate, t):
                a = Decimal(2) * rate
                d = (1 - (-a * t).exp()) / a
                return d, (t - d) / a

            for rate in (32, 24, 16):
                state = rays._Lag(*(rays.I(0) for _ in range(4)))
                start = Q(0)
                for end in (Q(1, 2000), Q(3, 800), Q(1, 40), Q(1, 16)):
                    state = state.advance(start, end, rays._fixed(rays.I(Q(1, rate))))
                    t = Decimal(end.numerator) / end.denominator
                    dc, bc = exact(Decimal(1) / 32, t)
                    dh, bh = exact(Decimal(1) / rate, t)
                    for box, value in zip(
                        state, (dc, dc - dh, bc, bc - bh), strict=True
                    ):
                        self.assertLessEqual(box.lo, Q(value))
                        self.assertGreaterEqual(box.hi, Q(value))
                    start = end

    def test_two_vorticity_reconstructions(self):
        # B_c(t) = 16*t - 256*(1-exp(-t/16)). The comparison uses
        # the derivative of an independently evolved water profile.
        t = 1 / 16
        y = 1 + 2 * t * float(self.axial["waves"]["water"]["speed"][0])
        b = 16 * t + 256 * np.expm1(-t / 16)
        frozen = 2 * (16 * y * (1 - y) * (1 - 2 * y) + (192 * y - 96) * b)
        j = float(self.axial["water_stretch"][0])
        n = 1600
        coords = np.linspace(0, 1, n + 1)
        within = (coords > 0.8) & (coords < 0.935)

        def fitted(beta):
            velocity = integrate(self.axial, beta, n)[3][0][1]
            poly = np.polynomial.Polynomial.fit(coords[within], velocity[within], 4)
            return 2 * poly.deriv()(y)

        hot, cold = fitted(1), fitted(0)
        self.assertAlmostEqual(frozen, cold, places=6)
        for cells in (3, 31, 256, 400):
            curl = rays.solve(cells)["curl"]
            for name, value in (
                ("frozen", frozen),
                ("hot", hot),
                ("hot_minus_frozen", hot - cold),
            ):
                self.encloses(curl["stencil"][name], value)
                self.encloses(curl["memory"][name], value)
                self.encloses(curl[name]["upstream"], value)
                self.encloses(curl[name]["downstream"], value / j)
            if cells == 400:
                self.encloses(curl["stencil"]["hot_minus_frozen"], 0)
                self.assertLess(
                    Q(curl["hot_minus_frozen"]["upstream"][1]), Q("-3.36e-7")
                )
                self.assertLess(
                    Q(curl["hot_minus_frozen"]["downstream"][1]), Q("-3.67e-7")
                )

    def test_reject_inconsistent_curl(self):
        with (
            patch.object(
                rays._Lag,
                "curl",
                return_value=dict.fromkeys(
                    ("hot", "frozen", "hot_minus_frozen"), rays.I(0)
                ),
            ),
            self.assertRaises(ArithmeticError),
        ):
            rays.solve(64)
        for key in ("water_stretch", "speed"):
            data = release.solve()
            target = data["direct"]
            if key == "speed":
                target = target["waves"]["water"]
            target[key] = ["1", "1"]
            with (
                patch.object(release, "solve", return_value=data),
                self.assertRaises(ArithmeticError),
            ):
                rays.solve(32)

    def test_refinement(self):
        coarse = rays.solve(16)
        medium = rays.solve(64)
        for k in ("drag", "slip"):
            self.encloses(coarse["heat_change"][k], 0)
            self.assertLess(Q(medium["heat_change"][k][1]), 0)
        for key in ("max_slab_width", "max_node_width"):
            self.assertLess(Q(self.data["hot"][key]), Q(medium["hot"][key]))
            self.assertLess(Q(medium["hot"][key]), Q(coarse["hot"][key]))
        for name in rays.CHANNELS:
            for value in self.data["hot"]["heat"][name]:
                self.encloses(medium["hot"]["heat"][name], Q(value))

    def test_intervals_and_grid_observations(self):
        r = self.data
        self.assertEqual(len(r["profile"]["x"]), 257)
        self.assertEqual(r["profile"]["x"][96], "3/8")
        for k in ("hot", "frozen", "hot_minus_frozen"):
            for layer in rays.LAYERS:
                for field in ("velocity", "traction"):
                    self.assertEqual(
                        r["point"][k][layer][field], r["profile"][k][layer][field][96]
                    )
        for n in (2, 3, 7, 15):
            state = rays.solve(n, point=("0", "1/2"))["point"]["hot"]
            self.encloses(state["water"]["velocity"], Q(1, 2))
            self.encloses(state["water"]["traction"], 0)
            self.assertEqual(state["gas"]["velocity"], ["0", "0"])
        terminal = rays.solve(17, point=("1", "0"), profile="1")
        self.assertEqual(
            terminal["hot"]["contact"]["solid_at_water"],
            terminal["point"]["hot"]["solid"]["velocity"],
        )
        for layer, endpoint in (("gas", 0), ("solid", -1)):
            self.encloses(terminal["profile"]["hot"][layer]["traction"][endpoint], 0)

    def test_cli_and_invalid_inputs(self):
        actual = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_rays",
                "--cells",
                "11",
                "--point",
                "1/3",
                "4/9",
                "--profile",
                "1/3",
            ],
            cwd=ROOT,
        )
        self.assertEqual(
            json.loads(actual), rays.solve(11, point=("1/3", "4/9"), profile="1/3")
        )
        for n in (True, 0, 1, 2049, 2.5):
            with self.assertRaises(ValueError):
                rays.solve(n)
        for p in (("1/2", "-1"), ("NaN", "0"), (0, 1), ("0",), "12"):
            with self.assertRaises(ValueError):
                rays.solve(point=p)
        for t in ("2", "-1/3", "nan", 1.0):
            with self.assertRaises(ValueError):
                rays.solve(profile=t)

    def test_interval_primitives(self):
        s = rays.S
        large = np.full((2, 6, 2048), 2 * s, dtype=np.int64)
        expected = (2 * s) ** 2 * 6 * 2048
        self.assertGreater(expected, 2**63)
        self.assertEqual(rays._square_sum(large), (expected, expected))
        self.assertEqual(
            rays._product_sum(-2 * large, 2 * large), rays.I(-16 * 6 * 2048)
        )
        a = np.array([[-5, -2, 1], [-1, 1, 4]], dtype=np.int64)
        self.assertEqual(rays._square_sum(a), (2, 45))
        b = (s // 3, s // 3 + 1)
        v = np.array([[-7, 1, -8, -11, 1, 3], [5, 8, 9, -8, 4, 6]], dtype=np.int64)
        out = rays._scatter(v, b)
        for u in (v[0], v[1]):
            for p in b:
                for j, k in ((3, 4), (4, 3)):
                    i, l = (2, 5) if j == 3 else (5, 2)
                    z = Q(int(u[i]) * (s - p) + int(u[l]) * p, s)
                    self.assertTrue(out[0, j] <= z <= out[1, j])
                self.assertEqual(int(out[0, 1]), -9)
                self.assertEqual(int(out[1, 1]), -1)
        with self.assertRaises(ArithmeticError):
            rays._bound(large, s)

    def test_reject_bad_axial_coupling(self):
        for field in ("total_loss", "impact_time"):
            data = release.solve()
            data["direct"]["thin_layer"][field] = ["3", "3"]
            with (
                patch.object(release, "solve", return_value=data),
                self.assertRaises(ArithmeticError),
            ):
                rays.solve(16)
