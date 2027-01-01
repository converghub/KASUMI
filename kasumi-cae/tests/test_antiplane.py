"""Independent physical-coordinate quadrature and release compatibility checks."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import pairwise
from math import prod
from pathlib import Path
from unittest.mock import patch

from solvers import antiplane
from solvers.impact_interval import I, precision
from solvers.release import solve as release

ROOT = Path(__file__).resolve().parents[1]
LABELS = ("shock", "drag", "fluid", "solid", "slip")


def weights(n):
    """Closed Newton–Cotes weights computed by rational Lagrange integration."""
    nodes = [Q(i, n) for i in range(n + 1)]
    result = []
    for x in nodes:
        coefs = [Q(1)]
        for y in nodes:
            if y != x:
                coefs = [
                    u - y * v for u, v in zip([0, *coefs], [*coefs, 0], strict=True)
                ]
        integral = sum(u / (k + 1) for k, u in enumerate(coefs))
        result.append(integral / prod(x - y for y in nodes if y != x))
    return list(zip(nodes, result, strict=True))


def samples(cuts, rule):
    grid = sorted(set(cuts))
    for a, b in pairwise(grid):
        for x, w in rule:
            yield a + (b - a) * x, w * (b - a)


def integrated(p, cells):
    """Integrate v² and τ² directly over the Euler time/material label plane.

    At fixed time the squared states are piecewise degree eight or lower in X.
    Their moving breakpoints meet at half-grid times. The time integrands
    have degree at most ten (moving width and lambda*D² each add one).
    """

    def pulse(x):
        if not 0 < x < 1:
            return Q(0)
        f = 16 * x * x * (1 - x) * (1 - x)
        if cells:
            a = Q(int(x * cells), cells)
            b = a + Q(1, cells)
            f -= 16 * (x - a) ** 2 * (b - x) ** 2
        return f

    # Solve traction and slip using the two shear impedances.
    force = 2 / (1 / p + 1 + Q(1, 2))
    reflected = 1 - force
    transmitted = force / 2
    n = cells or 1
    grid = [Q(i, n) for i in range(n + 1)]
    time = [Q(i, 2 * n) for i in range(2 * n + 1)]
    rule = weights(8)
    drag = fluid = solid = slip = Q(0)
    for t, dt in samples(time, weights(10)):
        decay = 1 - t / 2
        rate = 1 / (2 - t)
        knots = {Q(-1, 2), Q(0)}
        for k in grid:
            for x in ((t - k) / 4, (-t - k) / 4, (k - t) / 4):
                if Q(-1, 2) < x < 0:
                    knots.add(x)
        for x, dx in samples(knots, rule):
            a = pulse(t - 4 * x)
            b = pulse(-t - 4 * x) + reflected * pulse(t + 4 * x)
            v = decay * (a + b)
            stress = decay * (b - a)
            drag += dt * dx * rate * 4 * v * v
            fluid += dt * dx * rate * 4 * stress * stress
        for x, dx in samples([Q(0), Q(1), *(t - k for k in grid if t > k)], rule):
            v = transmitted * decay * pulse(t - x)
            stress = -2 * v
            drag += dt * dx * rate * 2 * v * v
            solid += dt * dx * rate * stress * stress / 2
        slip += dt * p * ((1 + reflected - transmitted) * decay * pulse(t)) ** 2
    return drag, fluid, solid, slip


def axial_integral(branch):
    """Independent integration of E(X,1)-E(X,0) on each material region.

    Refine the two release roots inside the reported brackets. Merely
    taking midpoints of individual fronts would break their correlation
    and lose more digits than the narrow shock interval. Integrate
    E(r)-1 in the fan with dX = 3 r² s/√2 dr, exact to degree four with
    five Newton–Cotes nodes. The high-precision values are a cross-check.
    """

    def refine(box, decreasing):
        a, b = map(Decimal, box)
        if not decreasing(a) > 0 > decreasing(b):
            raise ArithmeticError("Missing independent root bracket")
        for _ in range(80):
            c = (a + b) / 2
            if decreasing(c) > 0:
                a = c
            else:
                b = c
        return (a + b) / 2

    def pressure(j):
        return 1 / j**2 + 4 * j * (1 - j**2)

    def solid(j, u):
        return 1 / j + (j**2 - 1) ** 2 + u**2

    def secant(j, k):
        return ((pressure(j) - pressure(k)) / (2 * (k - j))).sqrt()

    def liquid(z):
        p = pressure(z)
        return -((p - 1) * (1 - 1 / p.sqrt())).sqrt() / 2

    with localcontext() as ctx:
        ctx.prec = 70
        j, v0 = Decimal("0.68"), Decimal("0.54")
        y = Decimal(Q(branch["y"]).numerator) / Q(branch["y"]).denominator
        tail = secant(j, y) if y < j else Decimal(0)
        middle = v0 + (j - y) * tail
        z = refine(branch["z"], lambda z: middle - (z - y) * secant(y, z) - liquid(z))
        u = liquid(z)
        root = Decimal(2).sqrt()
        hi = pressure(z).sqrt().sqrt()
        thin = branch["thin_layer"]
        lo = refine(
            thin["r"], lambda r: -(r - 1 / r) * (1 + r**2).sqrt() - u - root * (r - hi)
        )
        v = u + root * (lo - hi)
        g = Decimal("-0.5")
        s = 1 - g * (1 - 1 / hi**2) / u
        x = g + s * v / (1 - 1 / lo**2)
        left = g + s * lo**3 / root
        right = g + s * hi**3 / root
        delta = (g - x) * (lo**2 - 1 + v**2 / 2)
        delta += (left - g) * (lo**2 - 1 + 2 * v**2)
        for r, dr in samples((Q(lo), Q(hi)), weights(4)):
            r = Decimal(r.numerator) / r.denominator
            dr = Decimal(dr.numerator) / dr.denominator
            velocity = v + root * (r - lo)
            delta += (r**2 + 2 * velocity**2 - 1) * 3 * r**2 * s * dr / root
        delta -= right * (hi**2 + 2 * u**2 - 1)
        edge = secant(y, z)
        initial = solid(j, v0)
        delta += edge * (solid(z, u) - initial)
        delta += (tail - edge) * (solid(y, middle) - initial)
        return Q(delta)


class AntiplaneTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = antiplane.solve(point=("1/2", "0"))

    def encloses(self, box, y):
        self.assertLessEqual(Q(box[0]), y)
        self.assertGreaterEqual(Q(box[1]), y)

    def test_direct_quadrature(self):
        # Include a coarse cubic without relying on the production prefix sums.
        sample = antiplane.solve(cells=2)["direct"]
        p = sum(map(Q, sample["pressure"])) / 2
        for data, n in ((sample, None), (sample["grid"], 2)):
            totals = integrated(p, n)
            for key, v in zip(LABELS[1:], totals, strict=True):
                self.encloses(data["heat"][key], v)
            self.encloses(data["balance"], 0)
            self.assertLessEqual(
                Q(data["initial_energy"][0]) - Q(data["final_energy"][1]), sum(totals)
            )
            self.assertGreaterEqual(
                Q(data["initial_energy"][1]) - Q(data["final_energy"][0]), sum(totals)
            )
        self.encloses(sample["initial_energy"], Q(256, 315))

    def test_pressure_and_interface(self):
        axial = release()
        branches = [self.data["direct"], *self.data["split"], self.data["split_family"]]
        inputs = [axial["direct"], *axial["split"], axial["split_family"]]
        for d, s in zip(branches, inputs, strict=True):
            self.assertEqual(d["pressure"], s["pressure"])
            self.assertEqual(d["heat"]["shock"], s["thin_layer"]["total_loss"])
            p = sum(map(Q, d["pressure"])) / 2
            force = 2 / (1 / p + 1 + Q(1, 2))
            v = force / 2
            self.encloses(d["T"], v)
            self.encloses(d["R"], 1 - force)
            f, b = d["point_states"]
            self.assertEqual(f["material"], "water")
            self.assertEqual(b["material"], "solid")
            self.encloses(f["velocity"], Q(3, 4) * (2 - force))
            self.encloses(b["velocity"], Q(3, 4) * v)
            for field in (f, b):
                self.encloses(field["stress"], -Q(3, 4) * force)
            self.encloses(d["interface"]["solid_displacement"], Q(2, 5) * v)
            self.encloses(d["interface"]["fluid_displacement"], Q(2, 5) * (2 - 2 * v))
            self.encloses(d["interface"]["slip_displacement"], Q(2, 5) * (2 - 3 * v))
            for medium in ("fluid", "solid", "slip"):
                key = medium + "_displacement"
                for a, b in zip(
                    d["interface"][key], d["grid"]["interface"][key], strict=True
                ):
                    self.assertLessEqual(
                        abs(Q(a) - Q(b)), Q(self.data["error_bounds"]["16"][key])
                    )
            self.encloses(d["balance"], 0)
            for lo, _ in d["heat"].values():
                self.assertGreater(Q(lo), 0)

    def test_axial_residual_and_quadrature(self):
        axial = release()
        j = Q("0.68")
        work = -Q("0.54") * (1 / j**2 + 4 * j * (1 - j**2))
        family = self.data["split_family"]
        self.encloses(family["axial_balance"], 0)
        self.encloses(family["axial_supply"], work)
        for data, branch in zip(
            (self.data["direct"], *self.data["split"]),
            (axial["direct"], *axial["split"]),
            strict=True,
        ):
            delta = axial_integral(branch)
            self.encloses(data["axial_change"], delta)
            self.encloses(data["axial_supply"], work)
            self.encloses(data["heat"]["shock"], work - delta)
            for key in ("axial_balance", "balance"):
                self.encloses(data[key], 0)
                self.assertLess(max(abs(Q(v)) for v in data[key]), Q("1e-20"))
            if branch is not axial["direct"]:
                self.encloses(family["axial_change"], delta)

    def test_independent_axial_checks(self):
        for mutation in ("gas_position", "loss", "compression"):
            with self.subTest(mutation=mutation):
                data = release()
                thin = data["direct"]["thin_layer"]
                if mutation == "gas_position":
                    thin["gas_shock"]["X"] = ["-1", "-1"]
                elif mutation == "compression":
                    data["split"][0]["waves"]["compression"]["speed"] = ["2", "2"]
                else:
                    thin["total_loss"] = ["0.03", "0.03"]
                with (
                    patch("solvers.antiplane.release.solve", return_value=data),
                    self.assertRaisesRegex(ArithmeticError, "軸方向"),
                ):
                    antiplane.solve()

    def test_cubic_reconstruction(self):
        for n in (2, 7, 16, 128):
            for i in range(4 * n + 1):
                q = Q(i, 4 * n)
                a = Q(i // 4, n)
                b = a + Q(1, n)
                true, derivative = antiplane._jet(q, None)
                grid, estimate = antiplane._jet(q, n)
                self.assertEqual(true - grid, 16 * (q - a) ** 2 * (q - b) ** 2)
                self.assertLessEqual(true - grid, Q(1, n**4))
                self.assertGreaterEqual(grid, 0)
                if not i % 4:
                    self.assertEqual(derivative, estimate)
        for x in (-1, 2):
            self.assertEqual(antiplane._jet(Q(x), 7), (0, 0))

    def test_initial_and_boundaries(self):
        for x, v in (("-1/8", 2), ("-1/2", 0), ("1/5", 0)):
            f = antiplane.solve(point=("0", x))["direct"]["point_states"][0]
            self.encloses(f["velocity"], v)
            self.encloses(f["stress"], 0)
        for x in ("-1/2", "1", "0.9"):
            f = antiplane.solve(point=("3/4", x))["direct"]["point_states"][0]
            self.assertEqual(f["velocity"], ["0", "0"])
            self.assertEqual(f["stress"], ["0", "0"])

    def test_grid_certificates(self):
        direct = self.data["direct"]
        family = self.data["split_family"]
        for n in (8, 16, 32, 64, 128):
            key = str(n)
            e = self.data["error_bounds"][key]
            h4 = Q(1, n**4)
            h3 = Q(1, n**3)
            for k, bound in {
                "fluid_velocity_X": 96 * h3,
                "solid_velocity_X": 4 * h3,
                "fluid_acceleration": 24 * h3 + 3 * h4 / 2,
                "solid_acceleration": 4 * h3 + h4 / 4,
                "fluid_displacement": 2 * h4,
                "solid_displacement": h4,
                "slip_displacement": 2 * h4,
            }.items():
                self.assertGreaterEqual(Q(e[k]), bound)
                self.assertLess(Q(e[k]) - bound, Q("1e-23"))
            for k, m in zip(LABELS, (0, 20, 16, 4, 12), strict=True):
                self.assertEqual(Q(e[k]), m * h4)
                for d in (direct, *self.data["split"], family):
                    record = d["refinement"][key]
                    self.encloses(record["balance"], 0)
                    for x in d["heat"][k]:
                        self.encloses(record["heat_enclosure"][k], Q(x))
                for branch in self.data["split"]:
                    for x in branch["heat"][k]:
                        self.encloses(family["heat"][k], Q(x))
                left = direct["refinement"][key]["heat_enclosure"][k]
                right = family["refinement"][key]["heat_enclosure"][k]
                delta = self.data["direct_minus_split"][key][k]
                self.encloses(delta, Q(left[0]) - Q(right[1]))
                self.encloses(delta, Q(left[1]) - Q(right[0]))
        for k in ("drag", "fluid"):
            self.encloses(self.data["direct_minus_split"]["64"][k], 0)
        for k in LABELS:
            a, b = map(Q, self.data["direct_minus_split"]["128"][k])
            if k in ("fluid", "solid"):
                self.assertLess(b, 0)
            else:
                self.assertGreater(a, 0)

    def test_single_nonstandard_grid_needs_no_control_moments(self):
        moments = antiplane._moments
        jet = antiplane._jet

        def grid_moments(n):
            self.assertEqual(n, 129)
            return moments(n)

        def grid_jet(q, n):
            self.assertEqual(n, 129)
            return jet(q, n)

        with (
            patch.object(antiplane, "_moments", side_effect=grid_moments),
            patch.object(antiplane, "_jet", side_effect=grid_jet),
        ):
            single = antiplane.solve(129, point=("1/2", "-1/15"), grid_only=True)
        full = antiplane.solve(129, point=("1/2", "-1/15"))
        self.assertNotIn("heat", single["direct"])
        self.assertEqual(list(single["error_bounds"]), ["129"])
        self.assertEqual(single["direct"]["grid"], full["direct"]["grid"])
        self.assertEqual(
            single["direct_minus_split"], {"129": full["direct_minus_split"]["129"]}
        )
        for key in LABELS:
            lo, hi = map(Q, single["direct_minus_split"]["129"][key])
            self.assertFalse(lo <= 0 <= hi)

    def test_point_error_and_acceleration(self):
        for name, x in (("fluid", "-1/16"), ("solid", "1/5")):
            report = antiplane.solve(7, point=("1/2", x))
            exact = report["direct"]["point_states"][0]
            grid = report["direct"]["grid"]["point_states"][0]
            for k in ("velocity", "stress", "velocity_X", "acceleration"):
                for a, b in zip(exact[k], grid[k], strict=True):
                    self.assertLessEqual(
                        abs(Q(a) - Q(b)), Q(report["error_bounds"]["7"][name + "_" + k])
                    )
            self.assertFalse(
                Q(exact["acceleration"][0]) <= 0 <= Q(exact["acceleration"][1])
            )
            self.assertFalse(
                Q(exact["velocity_X"][0]) <= 0 <= Q(exact["velocity_X"][1])
            )

    def test_cli_and_input(self):
        data = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.antiplane",
                "--cells",
                "7",
                "--point",
                "1/2",
                "-1/16",
            ],
            cwd=ROOT,
        )
        with precision(80):
            self.assertEqual(
                json.loads(data), antiplane.solve(7, point=("0.5", "-0.0625"))
            )
        for cells in (True, 1, 0, 7.5, 4097):
            with self.assertRaises(ValueError):
                antiplane.solve(cells)
        for point in (
            ("1",),
            ("1", "-0.6"),
            ("2", "0"),
            ("0", "1.1"),
            ("NaN", "0"),
            "12",
            (0.5, "0"),
        ):
            with self.assertRaises(ValueError):
                antiplane.solve(point=point)

    def test_inconsistent_moment_rejected(self):
        bad = antiplane._moments(None)._replace(slip=Q(0))
        with (
            patch("solvers.antiplane._moments", return_value=bad),
            self.assertRaises(ArithmeticError),
        ):
            antiplane.solve()
        with (
            patch("solvers.antiplane._quadratics", return_value=(I(-1),) * 5),
            self.assertRaises(ArithmeticError),
        ):
            antiplane.solve()
