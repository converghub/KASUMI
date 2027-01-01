"""Independent high-precision checks of the release and split-wave family."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from solvers.impact_interval import I, precision
from solvers.release import solve

ROOT = Path(__file__).resolve().parents[1]
X, U = D("0.68"), D("0.54")


def pressure(j, mu=3):
    return 1 / j**2 + 4 * mu * j * (1 - j**2) / 3


def wave(a, b, v, *, fluid=False, fluid_rho=4):
    """Start from momentum balance and compute the moving energy flux jump."""
    rho, mu, side = (fluid_rho, 0, -1) if fluid else (2, 3, 1)
    pa, pb = pressure(a, mu), pressure(b, mu)
    s = side * ((pb - pa) / (rho * (a - b))).sqrt()
    w = v + (pb - pa) / (rho * s)

    def energy(j, u):
        return rho * u**2 / 2 + 1 / j + mu * (j**2 - 1) ** 2 / 3

    rate = side * (s * (energy(a, v) - energy(b, w)) - (pa * v - pb * w))
    return w, s, rate


def residual(y, z):
    v = U if y == X else wave(X, y, U)[0]
    j = 1 / pressure(z).sqrt()
    return wave(y, z, v)[0] - wave(D(1), j, D(0), fluid=True)[0]


def reference(y):
    lo, hi = D("0.97"), D("0.99")
    for _ in range(240):
        mid = (lo + hi) / 2
        if residual(y, mid) < 0:
            hi = mid
        else:
            lo = mid
    z = (hi + lo) / 2
    p = pressure(z)
    j = 1 / p.sqrt()
    waves = {"water": wave(D(1), j, D(0), fluid=True)}
    v = U
    if y != X:
        waves["compression"] = wave(X, y, U)
        v = waves["compression"][0]
    waves["release"] = wave(y, z, v)
    return {
        "z": z,
        "pressure": p,
        "interface_displacement": waves["water"][0],
        "water_stretch": j,
        "intermediate_velocity": v,
        "wedge_stretch_integral": D("0.02") * y,
        "total_loss": sum(rate for _, _, rate in waves.values()),
    }, waves


def thin_velocity_gap(j, data):
    # Integrate du/dJ = -1/sqrt(2J³) in the water and compare with the
    # momentum jump in the gas, using the common fluid stretch as unknown.
    water = (
        data["interface_displacement"]
        + (2 / j).sqrt()
        - (2 / data["water_stretch"]).sqrt()
    )
    return water - wave(D(1), j, D(0), fluid=True, fluid_rho=1)[0]


def thin_reference(data, waves):
    a, b = data["water_stretch"], D(1)
    for _ in range(240):
        j = (a + b) / 2
        if thin_velocity_gap(j, data) < 0:
            b = j
        else:
            a = j
    j = (a + b) / 2
    u, speed, rate = wave(D(1), j, D(0), fluid=True, fluid_rho=1)
    g = D("-0.5")
    impact = g / waves["water"][1]
    time = 1 - impact
    gas_x = g + speed * time
    return (
        {
            "impact_time": impact,
            "r": 1 / j.sqrt(),
            "pressure": pressure(j, 0),
            "surface_velocity": u,
            # Reconstruct the physical coordinate from the gas stretch.
            "surface_position": gas_x + j * (g - gas_x),
            "total_loss": data["total_loss"] + time * (rate - waves["water"][2]),
        },
        {
            "speed": speed,
            "loss_rate": rate,
            "X": gas_x,
            "sound_upstream": D(2).sqrt(),
            "sound_downstream": (2 / j**3).sqrt(),
        },
        {
            "left_X": g + time / (2 * j**3).sqrt(),
            "right_X": g + time / (2 * data["water_stretch"] ** 3).sqrt(),
        },
    )


class ReleaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = solve()

    def check_enclosure(self, branch, y, data, waves, *, family=False):
        def contains(pair, value):
            lo, hi = map(D, pair)
            self.assertLessEqual(lo, value)
            self.assertLessEqual(value, hi)
            if not family:
                self.assertLess(hi - lo, D("1e-20"))

        for key, value in data.items():
            contains(branch[key], value)
        self.assertEqual(set(branch["waves"]), set(waves))
        states = {
            "water": (D(1), data["water_stretch"], 4, 0),
            "release": (y, data["z"], 2, 3),
            "compression": (X, y, 2, 3),
        }
        for key, (_, s, rate) in waves.items():
            item = branch["waves"][key]
            contains(item["speed"], s)
            contains(item["loss_rate"], rate)
            a, b, rho, mu = states[key]
            # Approximate the pressure derivative independently.
            h = D("1e-35")
            for sound, j in (("sound_upstream", a), ("sound_downstream", b)):
                c2 = (pressure(j - h, mu) - pressure(j + h, mu)) / (2 * h * rho)
                contains(item[sound], c2.sqrt())
        signs = branch["residuals"]
        self.assertGreater(Q(signs["lower"][0]), 0)
        self.assertLess(Q(signs["upper"][1]), 0)
        for key, z in zip(("lower", "upper"), branch["z"], strict=True):
            contains(signs[key], residual(y, D(z)))

    def test_independent_secants_energy_flux_and_endpoint_signs(self):
        extra = solve("1201/2000")
        self.assertEqual(len(extra["split"]), 1)
        self.assertEqual(extra["split_family"], self.report["split_family"])
        points = [self.report["direct"], *self.report["split"], *extra["split"]]
        with localcontext() as ctx:
            ctx.prec = 110
            for branch, y in zip(
                points, map(D, (".68", ".600", ".601", ".6005")), strict=True
            ):
                with self.subTest(y=y):
                    self.assertEqual(Q(branch["y"]), Q(y))
                    data, waves = reference(y)
                    self.assertLess(
                        abs(waves["water"][0] - waves["release"][0]), D("1e-70")
                    )
                    self.check_enclosure(branch, y, data, waves)
                    if y != X:
                        self.check_enclosure(
                            self.report["split_family"], y, data, waves, family=True
                        )

    def test_wave_order_and_lax_separation(self):
        direct = self.report["direct"]
        family = self.report["split_family"]
        self.assertEqual(list(map(Q, family["y"])), [Q(3, 5), Q(601, 1000)])
        self.assertEqual(Q(self.report["T"]), 1)
        self.assertEqual(self.report["wedge"], ["2.04", "2.06"])
        for branch in (direct, *self.report["split"], family):
            waves = branch["waves"]
            self.assertGreater(Q(waves["water"]["speed"][0]), -1)
            self.assertLess(Q(waves["water"]["speed"][1]), 0)
            self.assertGreater(Q(waves["release"]["speed"][0]), 0)
            self.assertLess(Q(waves["release"]["speed"][1]), Q("2.04"))
            if branch is not direct:
                self.assertGreater(Q(waves["compression"]["speed"][0]), Q("2.06"))
            for key, item in waves.items():
                self.assertGreater(Q(item["loss_rate"][0]), 0)
                s = abs(I(*map(Q, item["speed"])))
                ca, cb = (
                    I(*map(Q, item[name]))
                    for name in ("sound_upstream", "sound_downstream")
                )
                self.assertLess(s.hi, cb.lo)
                if key == "release" and branch is not direct:
                    self.assertFalse(item["strict_lax"])
                    self.assertLess(s.hi, ca.lo)
                else:
                    self.assertTrue(item["strict_lax"])
                    self.assertLess(ca.hi, s.lo)

    def test_surface_impact_against_fluid_stretch_solver(self):
        extra = solve("0.6005")["split"][0]
        cases = [self.report["direct"], *self.report["split"], extra]
        with localcontext() as ctx:
            ctx.prec = 110
            for branch in cases:
                q = Q(branch["y"])
                y = D(q.numerator) / q.denominator
                data, waves = reference(y)
                expected, shock, fan = thin_reference(data, waves)
                candidates = [branch]
                if y != X:
                    candidates.append(self.report["split_family"])
                for candidate in candidates:
                    thin = candidate["thin_layer"]
                    for actual, target in (
                        (thin, expected),
                        (thin["gas_shock"], shock),
                        (thin["rarefaction"], fan),
                    ):
                        for key, value in target.items():
                            lo, hi = map(D, actual[key])
                            with self.subTest(y=y, key=key, case=candidate["y"]):
                                self.assertLessEqual(lo, value)
                                self.assertLessEqual(value, hi)
                                if candidate is branch:
                                    self.assertLess(hi - lo, D("1e-20"))
                    for key, r in zip(("lower", "upper"), thin["r"], strict=True):
                        gap = thin_velocity_gap(1 / D(r) ** 2, data)
                        lo, hi = map(D, thin["residuals"][key])
                        self.assertLessEqual(lo, gap)
                        self.assertLessEqual(gap, hi)

    def test_surface_order_and_error_floors(self):
        direct = self.report["direct"]["thin_layer"]
        for branch in (
            self.report["direct"],
            *self.report["split"],
            self.report["split_family"],
        ):
            thin = branch["thin_layer"]
            g = Q(thin["initial_surface"])
            self.assertEqual(g, Q(-1, 2))
            self.assertLess(Q(thin["residuals"]["lower"][1]), 0)
            self.assertGreater(Q(thin["residuals"]["upper"][0]), 0)
            self.assertTrue(thin["gas_shock"]["strict_lax"])
            self.assertGreater(Q(thin["gas_shock"]["loss_rate"][0]), 0)
            self.assertLess(Q(thin["gas_shock"]["X"][1]), g)
            self.assertLess(Q(thin["surface_position"][1]), g)
            fan = thin["rarefaction"]
            self.assertLess(g, Q(fan["left_X"][0]))
            self.assertLess(Q(fan["left_X"][1]), Q(fan["right_X"][0]))
            self.assertLess(Q(fan["right_X"][1]), 0)
            if thin is direct:
                continue
            for key, minimum in {
                "impact_time": "8.51e-6",
                "pressure": "2.97e-5",
                "surface_velocity": "1.92e-5",
                "surface_position": "7.25e-6",
                "total_loss": "0.00581",
            }.items():
                floor = Q(thin["error_floors"][key])
                a, b = map(Q, direct[key])
                c, d = map(Q, thin[key])
                self.assertGreaterEqual(floor, Q(minimum))
                self.assertLessEqual(2 * floor, max(a - d, c - b))

    def test_error_floors_from_published_endpoints(self):
        direct = self.report["direct"]
        for branch in (*self.report["split"], self.report["split_family"]):
            for key, minimum in {
                "pressure": "0.000046",
                "interface_displacement": "0.000014",
                "total_loss": "0.00581",
                "wedge_stretch_integral": "0.00079",
            }.items():
                floor = Q(branch["error_floors"][key])
                a, b = map(Q, direct[key])
                c, d = map(Q, branch[key])
                self.assertGreaterEqual(floor, Q(minimum))
                self.assertLessEqual(2 * floor, max(a - d, c - b))

    def test_point_queries_cover_uncertain_front_traces(self):
        def regions(branch):
            return [state["region"] for state in branch["point_states"]]

        self.assertEqual(regions(solve(point="-1")["direct"]), ["gas", "water_rest"])
        at_contact = solve(point="0")["split_family"]["point_states"]
        for key in ("u", "p", "x"):
            self.assertEqual(at_contact[0][key], at_contact[1][key])
        report = solve(point="41/20")
        self.assertEqual(regions(report["direct"]), ["solid_initial"])
        self.assertEqual(report["direct"]["point_states"][0]["x"], ["1.934", "1.934"])
        self.assertEqual(regions(report["split_family"]), ["solid_compressed"])
        self.assertEqual(
            report["split_family"]["point_states"][0]["J"], ["0.6", "0.601"]
        )
        for name, expected in {
            "water": ["water_rest", "water_compressed"],
            "release": ["solid_released", "solid_compressed"],
            "compression": ["solid_compressed", "solid_initial"],
        }.items():
            lo, hi = map(Q, self.report["split"][0]["waves"][name]["speed"])
            item = solve("0.6", point=str((lo + hi) / 2))["split"][0]
            self.assertEqual(regions(item), expected)

    def test_exact_input_beyond_display_precision(self):
        y = "0.6" + "0" * 61 + "1"
        result = solve(y, point="2.05")["split"][0]
        self.assertEqual(Q(result["y"]), Q(y))
        lo, hi = map(Q, result["point_states"][0]["J"])
        self.assertLessEqual(lo, Q(y))
        self.assertLessEqual(Q(y), hi)

    def test_minimax_and_observations(self):
        g = self.report["thin_surface"]
        lo, last = map(Q, g["split_enclosure"])
        direct, top = map(Q, g["direct_enclosure"])
        self.assertLess(last, direct)
        centre = Q(g["prediction"])
        self.assertLessEqual(max(top - centre, centre - lo), Q(g["worst_error_upper"]))
        self.assertLessEqual(Q(g["worst_error_upper"]), Q("0.0000090746"))
        r, R = map(Q, g["minimax_radius"])
        self.assertTrue(Q("0.0000090744") <= r <= R <= Q(g["worst_error_upper"]))
        self.assertLessEqual((top - lo) / 2, R)
        pair = self.report["split"][0]["thin_layer"]["surface_position"]
        self.assertLessEqual(r, (direct - Q(pair[1])) / 2)
        for value, tolerance, possible, decision in (
            ("-0.52895", "0.0000085", ["direct"], "direct"),
            ("-0.5289671", "0.0000085", ["split"], "split"),
            ("-0.5289585", "0.0000085", [], None),
            ("-0.52896", "1/50000", ["direct", "split"], None),
            ("0", "0", [], None),
        ):
            output = solve("0.6005", surface_reading=(value, tolerance))
            result = output["thin_surface"]
            self.assertEqual(result["minimax_radius"], g["minimax_radius"])
            self.assertEqual(result["measurement"]["not_excluded"], possible)
            self.assertEqual(
                result["measurement"].get("pattern_if_model_holds"), decision
            )

    def test_bad_reading(self):
        for invalid in ("12", ["1"], ["nan", "0"], ["1", "-1/3"], [0.0, "0"]):
            with self.assertRaises(ValueError):
                solve(surface_reading=invalid)

    def test_cli_negative_fraction(self):
        output = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.release",
                "--point",
                "-1/2",
                "--surface-reading",
                "-52895/100000",
                "8.5e-6",
            ],
            cwd=ROOT,
        )
        result = json.loads(output)
        self.assertEqual(result["point"], "-1/2")
        self.assertEqual(
            result["thin_surface"]["measurement"]["not_excluded"], ["direct"]
        )

    def test_cli_and_ambient_precision(self):
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.release",
                "--intermediate",
                "0.6005",
                "--point",
                "2.05",
            ],
            cwd=ROOT,
            text=True,
            check=True,
            capture_output=True,
        )
        with localcontext() as ctx, precision(80):
            ctx.prec = 4
            self.assertEqual(
                json.loads(result.stdout), solve("1201/2000", point="41/20")
            )

    def test_reject_invalid_or_unresolved_data(self):
        for arg in (
            "0.599999999999999999999999",
            ".60100000000000000000000000001",
            ".68",
            "1/0",
            "nan",
            0.6,
            True,
        ):
            with self.assertRaises(ValueError):
                solve(arg)
        for arg in ("1/0", "NaN", True, 2.05):
            with self.assertRaises(ValueError):
                solve(point=arg)
        with (
            patch("solvers.release._residual", return_value=I(-1, 1)),
            self.assertRaises(ArithmeticError),
        ):
            solve()
        with (
            patch("solvers.release._gas_velocity", return_value=I(-1, 1)),
            self.assertRaises(ArithmeticError),
        ):
            solve()
