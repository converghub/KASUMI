"""Check the full-profile bounds against independently reconstructed transits."""

import json
import subprocess
import sys
import unittest
from bisect import bisect_left
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from solvers.transmission_fields import query, solve
from tests.test_transmission import root, stretch, wave

ROOT = Path(__file__).resolve().parents[1]


def reference():
    # Rebuild all states by Newton and bisection on the pressure law.
    with localcontext() as ctx:
        ctx.prec = 100
        one, p, mu = D(1), D(4), D("0.5")
        q = root(1, 0, p)
        r = root(2, mu, q)
        ug = wave(1, 0, one, p)[0]
        dg, sg, _ = wave(1, 0, p, q)
        uw, sw, _ = wave(2, 0, one, q)
        dw, sr, _ = wave(2, 0, q, r)
        us, ss, _ = wave(2, mu, one, r)

        def level(rho, m, pressure, velocity):
            j = stretch(m, pressure)
            e = 1 / j + m * (j**2 - 1) ** 2 / 3 + rho * velocity**2 / 2
            return {
                "pressure": Q(pressure),
                "velocity": Q(velocity),
                "stretch": Q(j),
                "momentum": Q(rho * velocity),
                "energy": Q(e),
            }

        states = {
            "gas_p": level(1, 0, p, ug),
            "gas_q": level(1, 0, q, ug - dg),
            "water_q": level(2, 0, q, uw),
            "water_1": level(2, 0, one, D(0)),
            "water_r": level(2, 0, r, uw - dw),
            "solid_r": level(2, mu, r, us),
            "solid_1": level(2, mu, one, D(0)),
        }
        return states, Q(sg), Q(sw), Q(sr), Q(ss)


def mid(pair):
    return sum(map(Q, pair)) / 2


def lerp(track, f):
    return (1 - f) * mid(track[0]) + f * mid(track[1])


class FieldTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = solve()
        cls.reference = reference()

    def test_bounds_by_exact_partition_of_two_step_profiles(self):
        states, sg, sw, sr, ss = self.reference
        for name, state in states.items():
            for key, value in state.items():
                lo, hi = map(Q, self.data["states"][name][key])
                self.assertLessEqual(lo, value)
                self.assertLessEqual(value, hi)

        for i, slab in enumerate(self.data["phases"]):
            for f in map(Q, ("0", "1/7", "1/3", "4/5", "1")):
                t = 1 / sw + f / sr if i else f / sw
                exact = [-sg * t, 0, 1 - f if i else f, 1]
                if i:
                    exact.append(1 + ss * f / sr)
                trial = [lerp(track, f) for track in slab["fronts"]]
                for z, y, limit in zip(
                    exact, trial, slab["front_error_upper"], strict=True
                ):
                    self.assertLessEqual(abs(z - y), Q(limit))
                cuts = sorted({-1, 0, 1, 2, *(x for x in exact + trial if -1 < x < 2)})
                # Integrate the difference exactly for these rationalized
                # high-precision states, including all slivers at shocks.
                for key, bound in slab["l1_upper"].items():
                    total = Q(0)
                    for a, b in pairwise(cuts):
                        x = (Q(a) + b) / 2
                        left = slab["states"][bisect_left(exact, x)]
                        right = slab["states"][bisect_left(trial, x)]
                        diff = states[left][key] - mid(self.data["states"][right][key])
                        total += (b - a) * abs(diff)
                    self.assertLessEqual(total, Q(bound))
                    self.assertLessEqual(Q(bound), Q(self.data["l1_upper"][key]))
                    self.assertLess(Q(self.data["l1_upper"][key]), Q("2e-18"))
                # Independent position via propagation from the outer states.
                for x in (-1, 0, Q(1, 2), 1, 2):
                    sample = query(i + 1, f, x)
                    x_ref = Q(x) / 2 + states["gas_p"]["velocity"] * t
                    for z, (l, r) in zip(exact, pairwise(slab["states"]), strict=True):
                        dx = states[r]["stretch"] - states[l]["stretch"]
                        x_ref += max(x - z, 0) * dx
                    self.assertLessEqual(
                        abs(x_ref - Q(sample["trial_placement"])),
                        Q(slab["placement_upper"]),
                    )
                    lo, hi = map(Q, sample["placement"])
                    self.assertLessEqual(lo, x_ref)
                    self.assertLessEqual(x_ref, hi)
                    self.assertIn(
                        slab["states"][bisect_left(exact, x)], sample["possible_states"]
                    )

    def test_front_ambiguity_and_left_trace(self):
        phases = self.data["phases"]
        x = lerp(phases[0]["fronts"][0], Q(1, 4))
        result = query(1, "1/4", x)
        self.assertEqual(result["trial_state"], "gas_p")
        self.assertEqual(result["possible_states"], ["gas_p", "gas_q"])
        self.assertEqual(Q(result["enclosure"]["pressure"][0]), 4)
        self.assertGreater(Q(result["enclosure"]["pressure"][1]), Q("4.85"))
        self.assertEqual(query(1, 0, 0)["possible_states"], ["gas_p"])
        self.assertEqual(query(1, "1/3", "1/3")["possible_states"], ["water_q"])
        self.assertEqual(query(2, "1/3", 1)["possible_states"], ["water_r"])

    def test_no_position_jump_at_impact(self):
        for x in (-1, 0, "5/9", 1, 2):
            a, b = query(1, 1, x), query(2, 0, x)
            for k in ("trial_state", "time", "trial_placement", "possible_states"):
                self.assertEqual(a[k], b[k])

    def test_invalid_phase_progress_and_label(self):
        for arg in (0, 3, True, "1", 1.0):
            with self.assertRaises(ValueError):
                query(arg, 0, 0)
        for arg in (-2, "2.1", True, 0.5, "NaN", "Inf", "1/0", "1e1000", "9" * 65):
            with self.assertRaises(ValueError):
                query(1, arg, 0)
            with self.assertRaises(ValueError):
                query(2, 0, arg)

    def test_cli_and_rounding_independence(self):
        for args, expected in (
            ([], self.data),
            (["--point", "2", "1/2", "3/4"], query(2, "1/2", "3/4")),
        ):
            output = subprocess.check_output(
                [
                    sys.executable,
                    "-B",
                    "-W",
                    "error",
                    "-m",
                    "solvers.transmission_fields",
                    *args,
                ],
                cwd=ROOT,
            )
            self.assertEqual(json.loads(output), expected)
        with localcontext() as ctx:
            ctx.prec = 4
            self.assertEqual(solve(), self.data)
