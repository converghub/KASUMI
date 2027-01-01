"""Check the material diagnostics against the three-dimensional stored energy."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from solvers.material import analyze


def constitutive(a, b, k, p, shear):
    """Recover energy and Cauchy stress from F, without a well assumption."""
    f = ((a, 0, 0), (0, b, shear), (0, 0, b))
    jac = a * b**2
    axes = range(3)
    c = [[sum(f[r][i] * f[r][j] for r in axes) for j in axes] for i in axes]
    mean = Q(sum(c[i][i] for i in axes), 3)
    for i in axes:
        c[i][i] -= mean
    energy = k * sum(x**2 for row in c for x in row) / 2 + p / jac
    sigma = [
        [
            2 * k / jac * sum(f[i][r] * c[r][s] * f[j][s] for r in axes for s in axes)
            - (p / jac**2 if i == j else 0)
            for j in axes
        ]
        for i in axes
    ]
    return energy, sigma


class MaterialTests(unittest.TestCase):
    def test_threshold_without_roundoff(self):
        eps = Q(1, 10**40)
        for delta in (-eps, 0, eps):
            report = analyze(
                axial=str(4 + delta), lateral="2", stiffness="3", pressure="1e40"
            )
            m = report["material"]
            self.assertIs(m["strongly_elliptic"], delta < 0)
            self.assertEqual(Q(m["minimum"]), -2 * delta * (8 + delta))
            self.assertIs(m["well_squared"] is None, delta <= 0)
            self.assertIs(m["fluid_pressure"] is None, delta <= 0)
        self.assertTrue(analyze(axial="1")["material"]["strongly_elliptic"])

    def test_nonunit_stretch_and_distinct_fixed_case(self):
        a, b, k, p = Q(9), Q(3, 2), Q(7, 11), Q(3, 5)
        report = analyze(str(a), str(b), str(k), str(p))
        m = report["material"]
        self.assertEqual(Q(m["well_squared"]), 36)
        self.assertEqual(Q(m["minimum"]), -48 * k)
        self.assertEqual(Q(m["normal_difference"]), k / 192)
        for shear in (6, -6):
            energy, sigma = constitutive(a, b, k, p, shear)
            self.assertEqual(sigma[1][2], 0)
            self.assertEqual(sigma[2][2], -Q(m["fluid_pressure"]))
            self.assertLess(energy, constitutive(a, b, k, p, 0)[0])
        self.assertEqual(report["benchmark"], analyze()["benchmark"])

    def test_quartic_normal_force_on_unit_shear_experiment(self):
        for shear in (Q(1, 16), Q(2, 7), Q(5)):
            k, p = Q(7, 11), Q(3, 5)
            report = analyze(stiffness=str(k), pressure=str(p), probe=str(shear))
            energy, stress = constitutive(Q(1), Q(1), k, p, shear)
            # At J=1, contraction F:F=3+s² and cofactor(3,3)=1.
            contraction = 3 + shear**2
            quartic_energy = k * contraction * (contraction - 3) / 3 + p
            quartic_normal = (
                k * (2 * (2 * contraction / 3 - 1) - 2 * contraction / 3) - p
            )
            self.assertEqual(energy, quartic_energy)
            self.assertEqual(
                stress[2][2] - quartic_normal,
                Q(report["material"]["quartic_difference"]),
            )

    def test_common_observations_for_both_shears(self):
        result = analyze()
        obs = result["benchmark"]["observations"]
        self.assertEqual(obs["solid_jacobian"], "6")
        self.assertEqual(obs["solid_pressure"], "1/36")
        self.assertEqual(obs["fluid_jacobian"], "2")
        for val, rho in [
            ("liquid_density", 2),
            ("gas_density", 1),
            ("fluid_energy", 1),
        ]:
            self.assertEqual(Q(obs[val]), rho / Q(obs["fluid_jacobian"]))
        self.assertEqual(obs["fluid_pressure"], result["material"]["fluid_pressure"])
        for shear in (4, -4):
            energy, sigma = constitutive(Q(6), Q(1), Q(2, 3), Q(1), shear)
            self.assertEqual(energy, Q(obs["solid_energy"]))
            self.assertEqual(6 * sigma[2][2], Q(obs["normal_piola"]))
            self.assertEqual(sigma[2][2], -Q(obs["fluid_pressure"]))
            for i in range(3):
                for j in range(3):
                    expected = Q(obs["solid_cauchy_diagonal"][i]) if i == j else 0
                    self.assertEqual(sigma[i][j], expected)

    def test_unresolved_tent_and_minimax_errors(self):
        for h in (Q(1, 8), Q(2, 7), Q(1, 10**30)):
            tent = analyze(step=str(h))["benchmark"]["tent"]
            samples = tent["samples"]
            z = [Q(row["z"]) for row in samples]
            w = [Q(row["plus"]) for row in samples]
            self.assertEqual(z, [h * i / 8 for i in range(-8, 1)])
            self.assertEqual(w, [-Q(row["minus"]) for row in samples])
            self.assertEqual(w[0], 0)
            self.assertEqual(w[-1], 0)
            self.assertEqual(tent["grid_difference"], "0")
            self.assertEqual(w[4], 2 * h)
            self.assertEqual(Q(tent["position_error"]), max(w))
            slopes = [(b - a) * 8 / h for a, b in pairwise(w)]
            self.assertEqual(slopes, [4] * 4 + [-4] * 4)
            self.assertEqual(Q(tent["gradient_error"]), max(map(abs, slopes)))

    def test_closed_noise_intervals_touch_at_threshold(self):
        for d in (Q(1, 16), Q(1, 9), Q(17, 3)):
            threshold = 64 * d / 9
            for delta in (-1, 0, 1):
                noise = threshold + Q(delta, 10**40)
                probe = analyze(probe=str(d), noise=str(noise))["benchmark"]["probe"]
                self.assertEqual(Q(probe["noise_threshold"]), threshold)
                for name, s in [("plus", 4), ("minus", -4)]:
                    _, sigma = constitutive(Q(6), Q(1), Q(2, 3), Q(1), s + d)
                    value = 6 * sigma[2][2]
                    self.assertEqual(Q(probe[name]), value)
                    self.assertEqual(
                        probe[name + "_interval"],
                        [str(value - noise), str(value + noise)],
                    )
                gap = Q(probe["plus_interval"][0]) - Q(probe["minus_interval"][1])
                self.assertEqual(gap, 2 * (threshold - noise))
                self.assertIs(probe["separated"], gap > 0)

    def test_growth_of_forced_response_relative_to_load(self):
        prev = None
        for n in (1, 128, 8192, 65536):
            pulse = analyze(frequency=str(n))["benchmark"]["pulse"]
            self.assertEqual(pulse["frequency"], str(n))
            self.assertEqual(pulse["fluid_pressure"], "283/108")
            velocity = Q(pulse["centre_speed"])
            bound = Q(pulse["integrated_force_bound"])
            ratio = Q(pulse["ratio_lower"])
            self.assertEqual(velocity, Q(n + 2, n**2))
            self.assertEqual(bound, Q(2048, n**2))
            self.assertEqual(velocity, bound * ratio)
            if prev:
                self.assertLess(velocity, prev[0])
                self.assertLess(bound, prev[1])
                self.assertGreater(ratio, prev[2])
            prev = velocity, bound, ratio

    def test_strict_domain_and_input(self):
        for key, x in [
            ("axial", "0.99"),
            ("lateral", "0"),
            ("stiffness", "0"),
            ("pressure", "-1"),
            ("probe", "0"),
            ("step", "-1/8"),
            ("noise", "-0.5"),
            ("frequency", "0.999"),
            ("pressure", 0.1),
            ("step", "1/0"),
            ("pressure", "1e64"),
            ("probe", "NaN"),
        ]:
            with self.subTest(key=key, x=x), self.assertRaises(ValueError):
                analyze(**{key: x})

    def test_cli(self):
        def run(*args):
            return subprocess.run(
                [sys.executable, "-B", "-W", "error", "-m", "solvers.material", *args],
                cwd=Path(__file__).resolve().parents[1],
                check=False,
                capture_output=True,
                text=True,
            )

        self.assertEqual(json.loads(run().stdout), analyze())
        result = run("--axial", "2", "--noise", "4/9", "--frequency", "1.5")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(
            json.loads(result.stdout), analyze(axial="2", noise="4/9", frequency="3/2")
        )
        bad = run("--frequency", "1/0")
        self.assertEqual(bad.returncode, 2)
        self.assertEqual(bad.stdout, "")
        self.assertNotIn("Traceback", bad.stderr)
