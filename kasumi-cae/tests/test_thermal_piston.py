"""Checks for the incremental pressure and its return to the shear solver."""

import json
import subprocess
import sys
import unittest
from decimal import Context, Decimal
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

from solvers import release
from solvers import thermal_piston as piston
from solvers import thermal_rays as rays
from solvers.impact_interval import I

ROOT = Path(__file__).resolve().parents[1]


def diagnostic(branch, enabled, n=1024, *, probe=False):
    """Independent floating-point predictor-corrector using nodal energy.

    All rays point along their travel coordinates. The two runs provide
    a check of the sign and magnitude of the small rate difference.
    """
    h = 1 / n
    thin, waves = branch["thin_layer"], branch["waves"]
    p = float(branch["pressure"][0])
    hit = float(thin["impact_time"][0])
    water = float(waves["water"]["loss_rate"][0])
    solid = float(waves["release"]["loss_rate"][0])
    gas = float(thin["gas_shock"]["loss_rate"][0])
    x = np.linspace(0, 1, n + 1)
    u = np.zeros((6, n + 1))
    u[2:4] = 8 * (x * (1 - x)) ** 2
    q = shift = 0

    def rhs(t, v, speed):
        shock = solid * t + water * min(t, hit) + gas * max(0, t - hit)
        heat = shock + 32 / 315 - np.trapezoid(v**2 / 2, dx=h).sum() - speed**2 / 2
        rate = (1 + heat) / 32
        return rate * (v[[1, 0, 3, 2, 5, 4], ::-1] - v), enabled * heat / 8, rate

    def advance(delta):
        v = np.empty_like(u)
        v[:, 1:] = u[:, :-1] + delta
        a, b, c, d, e, f = v[:, -1]
        v[:, 0] = (
            b,
            (a + d) / 2,
            (a + d) / 2,
            (c + p * f) / (1 + p),
            (p * c + f) / (1 + p),
            e,
        )
        return v

    result = {}
    for j in range(n):
        source, acc, _ = rhs(j * h, u, q)
        guess = advance(h * source[:, :-1])
        end, acc1, _ = rhs((j + 1) * h, guess, q + h * acc)
        u = advance(h / 2 * (source[:, :-1] + end[:, 1:]))
        shift += h * (q + h * acc / 2)
        q += h / 2 * (acc + acc1)
        if probe and 16 * (j + 1) == n:
            # Fit a physical velocity profile without using the lag equations.
            # The local packet is quartic away from the returning signals.
            velocity = (u[2] + u[3, ::-1]) / 2
            interior = (x > 0.87) & (x < 0.925)
            poly = np.polynomial.Polynomial.fit(x[interior], velocity[interior], 4)
            origin = float(waves["water"]["speed"][0]) / 16
            return shift, 2 * poly.deriv()(1 + 2 * origin)
        if (j + 1) % (n // 4) == 0:
            t = (j + 1) * h
            result[t] = q, shift, rhs(t, u, q)[2]
    return result


def endpoint(pair, upper):
    # Each physical quantity has been rounded independently. Recover
    # the single directed decimal bin for this particular endpoint.
    value = Decimal(pair[upper])
    if value == 0:
        return I(0)
    ctx = Context(prec=24)
    if upper:
        return I(Q(ctx.next_minus(value)), Q(value))
    return I(Q(value), Q(ctx.next_plus(value)))


class ThermalPistonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.branch = release.solve()["direct"]
        cls.data = piston.solve(400)

    def encloses(self, box, value):
        lo, hi = map(Q, box)
        self.assertLessEqual(lo, value)
        self.assertLessEqual(value, hi)

    def test_independent_integration_and_rate_drop(self):
        enabled = diagnostic(self.branch, True)
        disabled = diagnostic(self.branch, False)
        for t, (speed, shift, rate) in enabled.items():
            sample = self.data["history"][int(t * 400)]
            self.encloses(sample["speed"], speed)
            self.encloses(sample["shift"], shift)
            self.encloses(sample["rate"], rate)
            self.encloses(sample["kinetic"], speed**2 / 2)
        self.encloses(self.data["work"], enabled[1][0] ** 2 / 2)
        self.encloses(self.data["rate_drop"], disabled[1][2] - enabled[1][2])
        self.assertGreater(Q(self.data["rate_drop"][0]), 0)

    def test_curl_in_current_coordinates(self):
        aligned = self.data["curl"]
        self.assertEqual(aligned["shift"], self.data["history"][25]["shift"])
        shift, slope = diagnostic(self.branch, True, n=2048, probe=True)
        x = Q(self.branch["waves"]["water"]["speed"][0]) / 16
        stretch = rays._interval(self.branch["water_stretch"])
        # For n=401, 1/16 is only 1/16 of the way into step 26.
        off_grid = piston.solve(401)
        curl = off_grid["curl"]
        for i in (0, 1):
            self.assertLess(Q(off_grid["history"][25]["shift"][i]), Q(curl["shift"][i]))
            self.assertLess(Q(curl["shift"][i]), Q(off_grid["history"][26]["shift"][i]))
        coarse = piston.solve(7)["curl"]
        for key in ("shift", "position", "slope", "left", "right"):
            self.assertLess(
                rays._interval(aligned[key]).width, rays._interval(coarse[key]).width
            )
        for probe in (coarse, aligned, curl):
            self.assertEqual(probe["time"], "1/16")
            self.encloses(probe["origin"], x)
            self.encloses(probe["position"], float(x) + (1 + 4 * float(x)) * shift)
            self.encloses(probe["slope"], slope)
            self.encloses(probe["shift"], shift)
            self.encloses(probe["left"], slope / (1 + 4 * shift))
            self.encloses(probe["right"], slope / (float(stretch.lo) + 4 * shift))
            self.assertLess(Q(probe["right"][1]), Q(probe["left"][0]))
            # The opening correction is small compared with the interval
            # width. Check both directed endpoints, including the 4I terms.
            for i in (0, 1):
                opening = endpoint(probe["shift"], i)
                s = endpoint(probe["slope"], i)
                origin = endpoint(probe["origin"], i)
                for key, expected in (
                    ("position", origin + (1 + 4 * origin) * opening),
                    ("left", s / (1 + 4 * opening)),
                    ("right", s / (I((stretch.lo, stretch.hi)[i]) + 4 * opening)),
                ):
                    observed = endpoint(probe[key], i)
                    self.assertLessEqual(
                        max(observed.lo, expected.lo), min(observed.hi, expected.hi)
                    )

    def test_positive_curl_reduction_with_overlapping_intervals(self):
        # A geometry-only estimate must survive a very coarse time step.
        stretch = rays._interval(self.branch["water_stretch"])
        for data in (self.data, piston.solve(2)):
            probe = data["curl"]
            a = rays._interval(probe["shift"])
            s = rays._interval(probe["slope"])
            self.assertGreater(a.lo, 0)
            for key, base in (("left", I(1)), ("right", stretch)):
                value = Q(probe["reduction_lower"][key])
                self.assertGreater(value, 0)
                expected = (-s.hi) * 4 * a.lo / (base.hi * (base.hi + 4 * a.hi))
                self.assertLess(abs(value - expected), Q("1e-26"))
        self.assertGreater(Q(self.data["curl"]["reduction_lower"]["left"]), Q("1e-6"))

    def test_motion_and_five_heats(self):
        history = self.data["history"]
        self.assertEqual(len(history), 401)
        start = history[0]
        for key in (
            "gross",
            "theta",
            "speed",
            "shift",
            "pressure_increment",
            "kinetic",
            "contact",
        ):
            self.assertEqual(start[key], ["0", "0"])
        self.assertEqual(start["surface"], ["-0.5", "-0.5"])
        self.assertEqual(start["rate"], ["0.03125", "0.03125"])
        last = history[-1]
        thin = self.branch["thin_layer"]
        self.assertEqual(last["heat"]["shock"], thin["total_loss"])
        self.assertEqual(set(last["heat"]), {"shock", "drag", "fluid", "solid", "slip"})
        self.assertTrue(all(Q(box[0]) > 0 for box in last["heat"].values()))
        self.assertLess(Q(last["surface"][1]), Q(thin["surface_position"][0]))
        self.assertGreater(
            Q(last["contact"][0]), Q(self.branch["interface_displacement"][1])
        )
        for j, sample in enumerate(history):
            self.assertEqual(Q(sample["time"]), Q(j, 400))
            self.assertLess(Q(sample["surface"][1]), Q(sample["contact"][0]))
            if j:
                for key in ("speed", "shift"):
                    self.assertGreater(Q(sample[key][1]), Q(history[j - 1][key][1]))
            gross, theta = (rays._interval(sample[k]) for k in ("gross", "theta"))
            self.assertGreaterEqual(theta.lo, 0)
            self.assertLess(theta.hi, 1)
            self.assertLessEqual(theta.hi, gross.hi)
            if j:
                for i in (0, 1):
                    bounds = [
                        endpoint(sample["theta"], i),
                        16 * endpoint(sample["pressure_increment"], i),
                        32 * endpoint(sample["rate"], i) - 1,
                    ]
                    self.assertLess(
                        max(x.lo for x in bounds), min(x.hi for x in bounds)
                    )

    def test_balances_and_grid_refinement(self):
        coarse = piston.solve(63)
        for data in (coarse, self.data):
            self.encloses(data["mass"], Q(8, 15))
            self.encloses(data["balance"], 0)
            self.encloses(data["work_balance"], 0)
            self.assertEqual(data["traction_radius"], data["max_slab_width"])
            self.assertGreaterEqual(
                2 * Q(data["ray_radius"]), Q(data["max_slab_width"])
            )
        self.assertLess(Q(self.data["ray_radius"]), Q(1, 200))
        self.assertLess(Q(self.data["ray_radius"]), Q(coarse["ray_radius"]))
        for field in ("shift", "speed", "theta", "pressure_increment"):
            a, b = (
                rays._interval(r["history"][-1][field]) for r in (coarse, self.data)
            )
            self.assertLess(b.width, a.width)
            self.assertLessEqual(max(a.lo, b.lo), min(a.hi, b.hi))

    def test_feedback_subtracts_work_inside_each_step(self):
        # Synthetic zero field after complete dissipation, near t=1.
        # A small slab resolves the kinetic subtraction directly.
        axial = rays._axial()
        tube = np.zeros((2, 6, 1000), dtype=np.int64)
        heat = [I(rays.E0), I(0), I(0), I(0)]
        h = Q(1, 1000)
        q = Q(1, 100)
        box = piston._step_heat(tube, axial, 1, h, heat, I(0), I(q))
        self.assertLess(box.hi, axial.at(1 - h).lo + rays.E0)
        self.assertEqual(box.hi, axial.at(1).hi + rays.E0 - q**2 / 2)
        with self.assertRaises(ArithmeticError):
            piston._sample(1, axial, self.branch, tube, heat, I(q), I(0), I(0))
        with self.assertRaises(ArithmeticError):
            piston._gross(I(0), I(0), I(0))

    def test_point_and_profile_include_non_grid_times(self):
        for t in ("0", "1/16", "1/7", "1"):
            report = piston.solve(32, point=(t, "3/8"), profile=t)
            for name in rays.LAYERS:
                point = report["point"][name]
                line = report["profile"][name]
                for field in ("velocity", "traction"):
                    self.assertEqual(point[field], line[field][12])
            if t == "0":
                self.encloses(
                    report["point"]["water"]["velocity"],
                    8 * Q(3, 8) ** 2 * Q(5, 8) ** 2,
                )
        # The interval at a time between nodes must cover solutions on a
        # finer fitted grid. Compare the same physical point, not indices.
        coarse = piston.solve(16, point=("1/7", "2/7"))["point"]
        fine = piston.solve(112, point=("1/7", "2/7"))["point"]
        for key in ("velocity", "traction", "left", "right"):
            self.assertLessEqual(Q(coarse["water"][key][0]), Q(fine["water"][key][0]))
            self.assertGreaterEqual(
                Q(coarse["water"][key][1]), Q(fine["water"][key][1])
            )
        for point in (("1", "9/8"), ("-1/8", "0"), ("1",)):
            with self.assertRaises(ValueError):
                piston.solve(32, point=point)
        with self.assertRaises(ValueError):
            piston.solve(32, profile="2")

    def test_split_and_unknown_gain_cover_the_full_history(self):
        def boxes(y, beta):
            return piston.solve(17, intermediate=y, gain=beta, point=("1/16", "1/3"))

        family = boxes("all", "all")
        for y, beta in (("3/5", "0"), ("1201/2000", "2/5"), ("0.601", "1")):
            with self.subTest(y=y, gain=beta):
                run = boxes(y, beta)
                self.assertEqual(run["branch"], "split")
                self.assertEqual(Q(run["intermediate"]), Q(y))
                self.encloses(run["gain"], Q(beta))
                self.encloses(run["balance"], 0)
                self.encloses(run["work_balance"], 0)
                if beta == "0":
                    self.assertEqual(run["rate_drop"], ["0", "0"])
                    self.assertEqual(run["time_radius"]["rate"], "0")
                    self.assertTrue(
                        all(row["rate"] == ["0.03125"] * 2 for row in run["history"])
                    )
                branch = release.solve(y)["split"][0]
                self.assertEqual(
                    tuple(map(Q, run["history"][-1]["heat"]["shock"])),
                    tuple(map(Q, branch["thin_layer"]["total_loss"])),
                )
                # Both solid fronts heat the layer from the first step.
                waves = branch["waves"]
                lower = sum(
                    Q(waves[key]["loss_rate"][0])
                    for key in ("compression", "release", "water")
                )
                self.assertGreaterEqual(
                    Q(run["history"][1]["heat"]["shock"][1]) * 17, lower
                )
                for whole, part in zip(family["history"], run["history"], strict=True):
                    for key in (
                        "rate",
                        "speed",
                        "theta",
                        "surface",
                        "contact",
                        "shift",
                        "kinetic",
                    ):
                        for endpoint_value in part[key]:
                            self.encloses(whole[key], Q(endpoint_value))
                    for key, pair in part["heat"].items():
                        for end in pair:
                            self.encloses(whole["heat"][key], Q(end))
                for layer in ("water", "gas", "solid"):
                    for key, pair in run["point"][layer].items():
                        for end in pair:
                            self.encloses(family["point"][layer][key], Q(end))

    def test_meter_boxes_between_time_nodes(self):
        for y, beta in ((None, "1"), ("all", "all"), ("1201/2000", "0")):
            branch = (
                release.solve()["direct"]
                if y is None
                else (
                    release.solve()["split_family"]
                    if y == "all"
                    else release.solve(y)["split"][0]
                )
            )
            for time, j in (("0", 0), ("1/2", 7), ("661/1000", 10), ("1", 15)):
                with self.subTest(y=y, beta=beta, time=time):
                    run = piston.solve(
                        16, point=(time, "1/3"), profile=time, intermediate=y, gain=beta
                    )
                    point = run["point"]
                    self.assertEqual(point["meters"], run["profile"]["meters"])
                    self.assertEqual(
                        point["time_interval"], [str(Q(j, 16)), str(Q(j + 1, 16))]
                    )
                    self.assertEqual(set(point["meters"]), set(run["time_radius"]))
                    for key, pair in point["meters"].items():
                        a, b = map(Q, pair)
                        self.assertLessEqual(a, b)
                        self.assertLessEqual(b - a, 2 * Q(run["time_radius"][key]))
                    if time == "0":
                        for key, pair in point["meters"].items():
                            self.encloses(
                                pair,
                                Q("-0.5")
                                if key == "surface"
                                else Q(1, 32)
                                if key == "rate"
                                else 0,
                            )
                    if time == "661/1000":
                        # This step straddles impact. The two ends must enclose
                        # the intermediate surface even as its speed jumps.
                        hit = branch["thin_layer"]["impact_time"]
                        self.assertTrue(
                            Q(j, 16) < Q(hit[0]) <= Q(hit[1]) < Q(j + 1, 16)
                        )
                        a, b = map(Q, point["meters"]["surface"])
                        self.assertEqual(a, Q(run["history"][j + 1]["surface"][0]))
                        self.assertEqual(b, Q(run["history"][j]["surface"][1]))
                        v = branch["interface_displacement"]
                        c, d = map(Q, point["meters"]["contact"])
                        self.assertLessEqual(
                            c, Q(v[0]) * Q(j + 1, 16) + Q(run["history"][j]["shift"][0])
                        )
                        self.assertGreaterEqual(
                            d, Q(v[1]) * Q(j, 16) + Q(run["history"][j + 1]["shift"][1])
                        )

    def test_parameters_and_cli(self):
        for gain in ("-1/100", "1.0001", 1.0, True, None, "0/0", "nan"):
            with self.assertRaises(ValueError):
                piston.solve(8, gain=gain)
        for y in ("0.5999", "0.601001", False, "nan"):
            with self.assertRaises(ValueError):
                piston.solve(8, intermediate=y)
        run = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_piston",
                "--cells",
                "8",
                "--gain",
                "2/3",
                "--intermediate",
                "all",
            ],
            cwd=ROOT,
        )
        self.assertEqual(
            json.loads(run), piston.solve(8, gain="2/3", intermediate="all")
        )

    def test_cli_and_domain(self):
        for bad in (None, 1, 2.0, "4", True, 2049):
            with self.assertRaises(ValueError):
                piston.solve(bad)
        command = [
            sys.executable,
            "-B",
            "-W",
            "error",
            "-m",
            "solvers.thermal_piston",
            "--cells",
        ]
        out = subprocess.check_output([*command, "7"], cwd=ROOT)
        self.assertEqual(json.loads(out), piston.solve(7))
        proc = subprocess.run(
            [*command, "0"], cwd=ROOT, capture_output=True, check=False
        )
        self.assertEqual(proc.returncode, 2)
        self.assertFalse(proc.stdout)


if __name__ == "__main__":
    unittest.main()
