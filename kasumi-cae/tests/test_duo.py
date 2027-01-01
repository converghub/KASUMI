"""Independent checks on the translation and shear experiment."""

import copy
import hashlib
import io
import json
import math
import unittest
from fractions import Fraction as F
from itertools import pairwise

import numpy as np
from scipy.integrate import solve_ivp

from solvers import duo
from tests.check_duo import KEYS, SCALE, verify


def experiment(alpha=0, panels=512):
    trace = io.StringIO()
    output = duo.run(panels, alpha, trace=trace)
    return output, trace.getvalue().encode("ascii")


class TranslationAndShear(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {a: experiment(a) for a in (0, 4, 5)}

    def test_uniform_response(self):
        # Spatial endpoints in the alpha=0 case move in opposite directions.
        # Bounds apply to every instant, including times between frames.
        for alpha, (data, trace) in self.cases.items():
            center, edge, solid, slip = verify(data, trace)
            last = data["frames"][-1]
            self.assertLess(edge[1], 0)
            self.assertLess(last["edge"][1], 2 * SCALE)
            self.assertLess(slip[1], 0)
            if alpha == 0:
                self.assertGreater(center[0], F("0.05024"))
                self.assertLess(edge[1], F("-0.09102"))
                self.assertGreater(solid[0], F("0.01389"))
                self.assertLess(slip[1], F("-0.14406"))
            else:
                self.assertLess(solid[1], 0)
            if alpha == 5:
                self.assertLess(center[1], F("-0.0003949"))
                self.assertLess(last["center"][1], SCALE)
            else:
                self.assertGreater(center[0], F("0.0000212"))
                self.assertGreater(last["center"][0], SCALE)
            for key in KEYS[4:9]:
                self.assertGreater(last[key][0], 0)
            self.assertLess(last["balance"][0], 0)
            self.assertGreater(last["balance"][1], last["shock"][1])

    def test_refinement(self):
        fine = self.cases[0][0]["frames"][-1]
        levels = [duo.run(n)["frames"][-1] for n in (32, 128)] + [fine]
        for coarse, refined in pairwise(levels):
            for key, value in refined.items():
                if key.endswith("Radius"):
                    self.assertLess(3 * value, coarse[key])
                else:
                    lo, hi = coarse[key]
                    self.assertLessEqual(lo, value[0])
                    self.assertLessEqual(value[1], hi)
                    self.assertLess(3 * (value[1] - value[0]), hi - lo)
        self.assertLess(fine["surfaceRadius"] * 10**8, 8515 * SCALE)
        self.assertLess(fine["velocityRadius"] * 10**8, 34604 * SCALE)

    def test_arguments_and_metadata(self):
        for bad in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                duo.run(alpha=bad)
        for bad in (-16, True, 0, 15, 16.0, 17):
            with self.assertRaises(ValueError):
                duo.run(panels=bad)
        data, trace = experiment(alpha=1, panels=48)
        verify(data, trace)
        for key, bad in (
            ("alpha", True),
            ("alpha", -1),
            ("steps", 0),
            ("bits", 112.0),
            ("time", "1/2"),
            ("step", [0, 0]),
            ("moments", [[0, 0]] * 5),
            ("alpha", 0),
        ):
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                verify(data | {key: bad}, trace)
        with self.assertRaisesRegex(ValueError, "digest"):
            verify(data, trace[:-1])

    def test_rehashed_trace(self):
        data, trace = self.cases[0]
        rows = trace.splitlines(keepends=True)
        for check in (
            "panel order",
            "open box",
            "endpoint",
            "dimension",
            "invalid tick",
        ):
            index, window, end = json.loads(rows[0])
            if check == "panel order":
                index = 2
            elif check == "open box":
                # Accepting non-strict containment would miss this substitution.
                window[4][0] = 0
            elif check == "endpoint":
                end[2] = [0, 0]
            elif check == "dimension":
                end.pop()
            else:
                window[0] = [False, 1]
            changed = (
                json.dumps([index, window, end]).encode("ascii")
                + b"\n"
                + b"".join(rows[1:])
            )
            other = data | {"panelSha256": hashlib.sha256(changed).hexdigest()}
            with self.subTest(check=check), self.assertRaisesRegex(ValueError, check):
                verify(other, changed)

    def test_observations(self):
        original, trace = experiment(panels=16)
        for key, bad, message in (
            ("b", [0, 0], "frame"),
            ("edge", [0, 0], "observation"),
            ("centerVelocity", [0, 0], "observation"),
            ("balance", [0, 0], "balance"),
            ("mechanicalChange", [0, 0], "mechanical"),
            ("surfaceRadius", 0, "radius"),
            ("velocityRadius", 0, "radius"),
        ):
            data = copy.deepcopy(original)
            data["frames"][1][key] = bad
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, message):
                verify(data, trace)

    def test_second_integrator(self):
        # Use unexpanded probe forces and a dense linear solve, independently
        # of both interval implementations. A floating point cross-check only.
        volume = math.pi / 48
        mass = np.array(
            [
                [12 + volume, 16 + volume * 101 / 80],
                [16 + volume * 101 / 80, 112 / 5 + volume * 2879 / 1792],
            ]
        )
        probes = np.array([[1, 1], [1, 2], [1, 1.25], [0, 1]])
        a, b = math.pi * 7 / 160, math.pi * 731 / 20160

        def rhs(_, state):
            q = state[1]
            v = state[2:4]
            readings = probes @ v
            r = max(0, -readings[1])
            mach = 0.75 * r + math.hypot(0.75 * r, 1)
            factor = 1 + max(0, sum(state[4:9]))
            force = (
                mach * r * probes[1]
                - factor * (probes.T @ readings)
                - [0, q * (a + b * q**2)]
            )
            acceleration = np.linalg.solve(inertia, force)
            reversible = mach * (3 * mach**2 / (mach**2 + 2) - 1) / 2
            total = r * (1 + mach * r) / 2
            return [
                *v,
                *acceleration,
                *(factor * readings**2),
                total - reversible,
                reversible,
                total + mach * r * readings[1],
            ]

        for alpha, (data, _) in self.cases.items():
            inertia = mass + alpha * np.eye(2)
            result = solve_ivp(
                rhs,
                (0, 0.25),
                [0, 1] + [0] * 9,
                t_eval=np.linspace(0, 0.25, 17),
                method="DOP853",
                rtol=1e-12,
                atol=1e-16,
                max_step=1 / 128,
            )
            self.assertTrue(result.success)
            for values, frame in zip(result.y.T, data["frames"], strict=True):
                for key, value in zip(KEYS, values, strict=True):
                    self.assertLessEqual(frame[key][0] / SCALE, value)
                    self.assertLessEqual(value, frame[key][1] / SCALE)
