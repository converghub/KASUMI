"""Checks independent of the Lean proof of the real-valued step implication."""

import hashlib
import io
import json
import math
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from scipy.integrate import solve_ivp

from solvers import medium as m
from solvers.medium_view import page
from tests.check_medium import verify

HERE = Path(__file__).resolve().parents[2] / "research" / "records" / "free_result"


class Lake(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        trace = io.StringIO()
        cls.study = m.study(trace)
        cls.data = trace.getvalue()
        cls.fine = cls.study["main"]
        cls.frames = cls.fine["frames"]

    def test_three_moments(self):
        with localcontext() as ctx:
            ctx.prec = 70
            pi = Decimal(
                "3.141592653589793238462643383279502884197169399375105820974944592307816"
            )
            expected = (
                Decimal(117) / 5 + pi * 2879 / (48 * 1792),
                pi * 7 / 160,
                pi * 731 / 20160,
            )
            for (a, b), v in zip(self.fine["moments"], expected, strict=True):
                self.assertLessEqual(a, v * m.ONE)
                self.assertLessEqual(v * m.ONE, b)
                self.assertLess(b - a, 80)

    def test_reproduce(self):
        self.assertEqual(json.loads((HERE / "medium.json").read_text()), self.study)
        self.assertEqual((HERE / "medium.html").read_text(), page(self.study))
        self.assertEqual(
            hashlib.sha256(self.data.encode("ascii")).hexdigest(),
            self.fine["panelSha256"],
        )
        self.assertEqual(len(self.data.splitlines()), 512)
        x = m.START
        for n, row in enumerate(self.data.splitlines(), 1):
            i, u, v = json.loads(row)
            self.assertEqual(i, n)
            u, v = (tuple(m.Box(*p) for p in a) for a in (u, v))
            m.replay(x, m.Box.of(Q(1, 1024)), u, v, m.moments(), 1)
            x = v
        self.assertEqual(m.record(x, m.moments()), self.frames[-1])

    def test_independent_rational_replay(self):
        verify(self.study, self.data.encode("ascii"))
        rows = self.data.splitlines(keepends=True)
        j, u, v = json.loads(rows[0])
        u[1] = [-1, 1]
        rows[0] = json.dumps([j, u, v]) + "\n"
        altered = "".join(rows).encode("ascii")
        # The mathematical check must fail even if the digest is updated.
        other = {
            "main": self.fine | {"panelSha256": hashlib.sha256(altered).hexdigest()},
            "time": "1/2",
        }
        with self.assertRaisesRegex(ValueError, "open box"):
            verify(other, altered)

    def test_exit_and_endpoint(self):
        h = m.Box.of(Q(1, 1024))
        u, y = m.panel(m.START, h, m.moments(), 1)
        # The box contains the start but cannot contain the negative velocities.
        bad = (*u[:1], m.Box(-1, 1), *u[2:])
        self.assertTrue(m.inside(m.START, bad))
        with self.assertRaisesRegex(ValueError, "区間内"):
            m.replay(m.START, h, bad, y, m.moments(), 1)
        with self.assertRaisesRegex(ValueError, "終点"):
            m.replay(m.START, h, u, (*y[:-1], y[-1] + m.Box.point(1)), m.moments(), 1)
        with self.assertRaises(ValueError):
            m.replay(m.START, m.ZERO, u, y, m.moments(), 1)
        with self.assertRaises(ArithmeticError):
            m.record((*m.START[:-1], m.Box.of(1)), m.moments())

    def test_refinement_and_separation(self):
        for bad in (0, True, 15, 17, -16):
            with self.assertRaises(ValueError):
                m.run(bad)
        values = [item["last"] for item in self.study["refinement"]] + [self.frames[-1]]
        for coarse, fine in pairwise(values):
            for k in ("surfaceRadius", "velocityRadius"):
                self.assertLess(3 * fine[k], coarse[k])
            for k in (*m.KEYS, "balance"):
                self.assertLessEqual(coarse[k][0], fine[k][0])
                self.assertLessEqual(fine[k][1], coarse[k][1])
        end = values[-1]
        self.assertLess(end["surfaceRadius"] * 10**8, 702 * m.ONE)
        self.assertLess(end["velocityRadius"] * 10**8, 933 * m.ONE)
        self.assertLess(
            end["height"][1], self.study["control"]["frames"][-1]["height"][0]
        )
        for k in m.KEYS[2:7]:
            self.assertGreater(end[k][0], 0)
        self.assertLess(end["balance"][0], 0)
        self.assertGreater(end["balance"][1], end["shock"][1])
        for frame in self.study["control"]["frames"]:
            for key in m.KEYS:
                exact = m.ONE if key == "height" else 0
                self.assertLessEqual(frame[key][0], exact)
                self.assertLessEqual(exact, frame[key][1])

    def test_different_integrator(self):
        # Numerical cross-check only. Use direct formulas and independent constants.
        mass = 117 / 5 + math.pi * 2879 / (48 * 1792)
        a, b = 7 * math.pi / 160, 731 * math.pi / 20160

        def rhs(t, y):
            height, velocity = y[:2]
            r = max(-velocity, 0)
            mach = 0.75 * r + math.hypot(0.75 * r, 1)
            heating = 1 + max(0, sum(y[2:7]))
            rates = [heating * (i * velocity) ** 2 for i in range(1, 5)]
            accel = (
                mach * r - 30 * velocity * heating - height * (a + b * height**2)
            ) / mass
            rev = mach * (3 * mach**2 / (mach**2 + 2) - 1) / 2
            shock = r * (1 + mach * r) / 2 - rev
            return [
                velocity,
                accel,
                *rates,
                shock,
                rev,
                mach * r * velocity + rev + shock,
            ]

        result = solve_ivp(
            rhs,
            (0, 0.5),
            [1] + [0] * 8,
            t_eval=[i / 32 for i in range(17)],
            method="DOP853",
            rtol=1e-12,
            atol=1e-16,
            max_step=1 / 64,
        )
        self.assertTrue(result.success)
        for exact, box in zip(result.y.T, self.frames, strict=True):
            for key, x in zip(m.KEYS, exact, strict=True):
                self.assertLessEqual(box[key][0] / m.ONE, x)
                self.assertLessEqual(x, box[key][1] / m.ONE)
