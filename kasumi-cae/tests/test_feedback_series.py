"""Check all normalized Taylor coefficients against the unsimplified feedback laws."""

import json
import unittest
from pathlib import Path

from flint import arb as R
from flint import arb_series as Series
from flint import ctx

from solvers import feedback_verified as solver

ORDER = 42
HEAT = ("bulk", "drag", "liquid", "solid")


def reference(x, t, external):
    """Evaluate the Lean loadBand and loadSpring with FLINT power series."""
    Q, H, K = x[:8], x[8:16], x[16:24]
    V = [(a - b) / 2 for a, b in zip(Q, [0] + Q[:-1], strict=True)]
    D = [a - b for a, b in zip(H, [0] + H[:-1], strict=True)]
    p = [k / v**2 for k, v in zip(K, V, strict=True)]
    P = [r - 3 * d / (200 * v) for r, d, v in zip(p, D, V, strict=True)]
    dK = [3 * d**2 / 200 for d in D]
    q, h = Q[-1], H[-1]
    u, w = q + R(1) / 4, q + R(3) / 4

    def band(rho, alpha, mu, v):
        return alpha / 2 * h * v.log() + (rho * h**2 - 4 * mu * h) / (2 * v)

    def spring(y):
        return (1 + 2 * y).log() - (q + 2 * y).log() - (q - 1) / (q + 2 * y)

    mass = (u / q).log() / 2 + 3 * (w / u).log() / 2
    resistance = (
        band(1, R(1) / 4, R(1) / 32, u)
        - band(1, R(1) / 4, R(1) / 32, q)
        + band(3, R(0), R(1) / 16, w)
        - band(3, R(0), R(1) / 16, u)
        + spring(R(3) / 8)
        - spring(R(1) / 8)
    )
    accel = [H[i] ** 2 / Q[i] + 16 * Q[i] * (P[i] - P[i + 1]) for i in range(7)]
    accel.append((P[-1] - external - resistance) / mass)

    bulk = sum(dk / v for dk, v in zip(dK, V, strict=True))
    drag = (u / q).log() * h**2 / 8
    liquid = h**2 * (1 / q - 1 / u) / 16
    solid = h**2 * (1 / u - 1 / w) / 8
    rates = [2 * v for v in H] + accel + dK + [bulk, drag, liquid, solid]
    compression = -sum(r * d for r, d in zip(p, D, strict=True))
    outer = -external * h
    sleeve = 3 * (1 + t) / 16
    slip = R(3) / 16
    loss = drag + liquid + solid
    powers = {
        "compression": compression,
        "outerWork": outer,
        "sleeveWork": sleeve,
        "work": outer + sleeve,
        "slip": slip,
        "shell": (P[-1] - external) * h - loss,
        "internal": compression + bulk,
        "mechanical": outer + sleeve - loss - slip - compression - bulk,
        "energy": outer + sleeve - loss - slip,
    }
    return rates, {"p": p, "P": P, "radius": [q.sqrt()]}, powers


class FeedbackSeries(unittest.TestCase):
    def check_rate(self, key, series, rhs, dt):
        residual = series.derivative() - dt * rhs
        self.assertEqual(residual.prec, ORDER)
        for k in range(ORDER):
            c = residual[k]
            self.assertTrue(c.is_finite() and c.contains(0), (key, k, c))

    def check_point(self, row, amp, active):
        state = [R(v) for key in ("Q", "H", "K") for v in row[key]]
        state.extend(R(row["heat"][name]) for name in HEAT)
        t, dt = R(row["time"]), R(1) / 256
        if t == 0:
            self.assertEqual(state, solver.seed())
        jets = solver.jets(state, amp, t, dt, active, ORDER)
        self.assertEqual([len(a) for a in jets], [ORDER + 1] * 28)
        self.assertEqual([a[0] for a in jets], state)
        x = [Series(a) for a in jets]
        time = Series([t, dt])
        external = 1 + amp * time.sin_pi() ** 2 if active else 1
        rates, expected, powers = reference(x, time, external)
        for i, (z, rate) in enumerate(zip(x, rates, strict=True)):
            self.check_rate(i, z, rate, dt)

        # Differentiate the solver's ledger formulas, including the recovered work.
        totals = solver.snapshot(x, time)
        self.check_rate("bias", totals["bias"], totals["biasRate"], dt)
        self.check_rate("excess", totals["excess"], totals["biasRate"] + rates[24], dt)
        for name, rate in powers.items():
            self.check_rate(name, totals[name], rate, dt)
            if t == 0:
                initial = R(1) / 2 if name in ("internal", "energy") else R(0)
                self.assertEqual(totals[name][0], initial, name)
        dense = solver.derived(jets)
        for name, fields in expected.items():
            saved = [totals[name]] if name == "radius" else totals[name]
            for i, (a, b, c) in enumerate(zip(dense[name], fields, saved, strict=True)):
                self.assertEqual(len(a), 3)
                self.assertEqual(min(b.prec, c.prec), ORDER + 1)
                for k in range(ORDER + 1):
                    self.assertTrue(
                        c[k].is_finite() and c[k].overlaps(b[k]), (name, i, k)
                    )
                for k, v in enumerate(a):
                    self.assertTrue(v.is_finite() and v.overlaps(b[k]), (name, i, k))

    def test_coefficients(self):
        path = (
            Path(__file__).resolve().parents[2]
            / "research/records/free_result/feedback.json"
        )
        cases = json.loads(path.read_bytes())["cases"]
        self.addCleanup(setattr, ctx, "cap", ctx.cap)
        ctx.cap = ORDER + 1
        with ctx.workprec(512):
            for case, amp in zip(cases, (R(3) / 5, -R(3) / 10), strict=True):
                self.assertEqual(case["amplitude"], float(amp))
                # Use both analytic extensions at the end of the pulse.
                for j in (0, 5, 15, 16, 17, 31):
                    self.assertEqual(case["rows"][j]["time"], j / 16)
                    for active in (True, False) if j == 16 else (j < 16,):
                        with self.subTest(
                            amplitude=case["amplitude"], sample=j, active=active
                        ):
                            self.check_point(case["rows"][j], amp, active)
