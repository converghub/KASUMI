"""Check signs, independent work identities and the limits of the moving inlet."""

import json
import unittest
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from solvers.coupled_bounds import outward
from solvers.coupled_grid import DRAG, GAS
from solvers.reaction_grid import CHANNELS, SCALE, assemble
from solvers.receiver import Stepper, inlet, mechanical, solve, study, vtk

CASE = Path(__file__).resolve().parents[1] / "examples/receiver/case.json"


class ResponseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = json.loads(CASE.read_text(encoding="utf-8"))["parameters"] | {
            "grid": 8,
            "steps": 8,
        }
        cls.a = assemble(cls.p)

    def test_face_restoration(self):
        a, g = self.a, self.a.grid
        p = a.ports[0]
        first = g.mass2.size
        e = np.zeros(a.mass2.size, dtype=np.int64)
        e[first] = 1
        z = a.B @ e
        self.assertEqual(z[p], 1)
        self.assertEqual(z[p + g.cells], 1)
        self.assertEqual(z[-a.ports.size], -1)
        self.assertEqual(a.centered(e)[0, p], 0.5)
        self.assertEqual(z[: g.cells].sum(), 1)
        shared = np.flatnonzero((a.kind == DRAG) & (a.damping0 > 0) & (z != 0))
        self.assertTrue(shared.size)
        for j in shared:
            self.assertGreater(a.share[p, j], 0)
        self.assertTrue((np.asarray(a.share.sum(axis=0)) == 4).all())
        self.assertFalse((a.B[: g.cells] @ a.initial).any())
        self.assertTrue((g.material.ravel()[a.ports] == GAS).all())

    def test_load_and_mass_jump(self):
        for speed in (-5.0, 0.0, 1e-4, 0.4, 3.0, 70.0):
            force, derivative, heat, mach = inlet(np.array([speed]))
            if speed <= 0:
                self.assertEqual(
                    (force[0], derivative[0], heat[0], mach[0]), (0, 0, 0, 1)
                )
                continue
            compression = 3 * mach**2 / (mach**2 + 2)
            np.testing.assert_allclose((mach - speed) * compression, mach)
            np.testing.assert_allclose(
                0.5 * speed * (1 + force),
                heat + 0.5 * mach * (compression - 1),
                rtol=1e-10,
            )
            h = 1e-6
            grad = (inlet(speed + h)[0] - inlet(speed - h)[0]) / (2 * h)
            self.assertAlmostEqual(float(derivative[0] / grad), 1, places=7)

    def test_work_off_solution_and_linearization(self):
        rng = np.random.default_rng(75)
        a = self.a
        st = Stepper(a, 100)
        g = a.grid
        x, v, w, r = rng.integers(
            -SCALE // 25, SCALE // 25, (4, a.mass2.size), dtype=np.int64
        )
        d = a.damping(np.full(g.cells, 0.07)) / a.dscale
        s = (a.B @ x) / (SCALE * g.tick)
        res, tangent, z, load, shock, mach = st.evaluate(s, v / SCALE, d, w / SCALE)
        src, power, compression = st.sources(d, z, load, shock, mach)
        lhs = float(mechanical(a, x + w, 2 * w - v) - mechanical(a, x, v))
        lhs += src.sum() * st.volume + compression - power
        self.assertAlmostEqual(
            lhs, float(np.sum(res * (w / SCALE)) * st.volume), places=14
        )
        vec = r / SCALE
        predicted = a.mass2 * vec + st.h * (a.B.T @ (tangent * (a.B @ vec)))
        eps = 1e-5
        actual = (
            st.evaluate(s, v / SCALE, d, w / SCALE + eps * vec)[0]
            - st.evaluate(s, v / SCALE, d, w / SCALE - eps * vec)[0]
        ) / (2 * eps)
        np.testing.assert_allclose(predicted, actual, rtol=1e-7, atol=2e-10)
        self.assertGreater(np.sum(predicted * vec), np.sum(vec**2))

    def test_fixed_point_and_disconnect(self):
        summary, _, data = solve(self.p | {"shock_mach": 1.0, "swirl": 0.0}, periods=1)
        self.assertEqual(summary["budget"]["energy_upper"], 0)
        self.assertEqual(summary["restart_bounds"]["work"], [0, 0])
        self.assertEqual(summary["restart_bounds"]["midpoint_l2_max_upper"], 0)
        self.assertFalse(data["thermal"].any())

    def test_evolution(self):
        doc, history, data = study(self.p, 3, 8, True)
        self.assertEqual(len(history), 24)
        summary = doc["primary"]
        self.assertGreater(summary["min"]["volume_min"], 0.8)
        self.assertLess(summary["max_balance_discrepancy"], 1e-14)
        self.assertGreater(summary["max"]["acceleration"], 0.0)
        self.assertGreater(summary["max"]["shear"], 0.0)
        self.assertLess(
            summary["budget"]["recorded_energy"][1], summary["budget"]["energy_upper"]
        )
        self.assertLess(summary["restart_bounds"]["midpoint_l2_max_upper"], 1e-8)
        for key in CHANNELS:
            lo, hi = summary["restart_bounds"]["heat"][key]
            self.assertGreater(lo, 0)
            self.assertLess(hi - lo, 1e-8)
            self.assertAlmostEqual(
                summary["heating"][key],
                float(data["heat_" + key].sum() / 8**3),
                places=14,
            )
        for diagnostic in doc["comparisons"].values():
            self.assertGreater(diagnostic["endpoint_difference"]["surface"], 0.0)
        self.assertTrue((np.diff([v["heat"] for v in history], axis=0) >= 0).all())
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "fields.vtk"
            vtk(path, data)
            out = path.read_bytes()
            self.assertIn(b"DIMENSIONS 16 8 8", out)
            self.assertIn(b"SCALARS step_velocity_error_upper", out)
            for k in CHANNELS:
                self.assertIn(b"SCALARS heat_" + k.encode(), out)

    def test_reject_invalid_and_nonconvergent(self):
        for p in (
            {"shock_mach": 0.5},
            {"steps": 0},
            {"swirl": float("nan")},
            {"slip": -1},
        ):
            with self.assertRaises(ValueError):
                assemble(self.p | p)
        with self.assertRaisesRegex(ArithmeticError, "CG failed"):
            solve(self.p | {"iterations": 1}, periods=1)
        with self.assertRaisesRegex(
            ArithmeticError, "linearized volume ratio .* at step"
        ):
            solve(
                self.p | {"grid": 6, "shock_mach": 1.6, "swirl": 0.18},
                periods=32,
                certify=False,
            )
        with self.assertRaises(ArithmeticError):
            self.a.damping(np.full(self.a.grid.cells, 1e20))
        with self.assertRaises(ValueError):
            assemble(self.p, gain=-1)

    def test_two_roundings(self):
        for q in [Q(7, 11), Q(-7, 11), Q(1, 3), Q(0), Q(-1, 1000)]:
            lo = outward(q, False)
            hi = outward(q, True)
            self.assertLessEqual(max(Q(lo), Q(str(lo))), q)
            self.assertGreaterEqual(min(Q(hi), Q(str(hi))), q)
