"""Refine one time increment and enclose the peak pressure separation."""

import json
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

from solvers.reaction_grid import SCALE, assemble
from solvers.reaction_history import Recorder
from solvers.reaction_pair import _validate
from solvers.reaction_refinement import (
    _peak,
    _push,
    _refined,
    _without_edges,
    refinement,
)
from solvers.receiver import Stepper, study


class RefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        case = Path(__file__).resolve().parents[1] / "examples/receiver/case.json"
        cls.p = json.loads(case.read_text(encoding="utf-8"))["parameters"] | {
            "grid": 8,
            "steps": 8,
            "slip": 0.13,
        }

    def test_pressure(self):
        self.assertEqual(_push(Q(-9), True), 0)
        self.assertEqual(_push(Q(0), False), 0)
        # r = 1 gives sqrt(9+16) = 5, hence pressure jump exactly 2.
        self.assertEqual(_push(Q(1), True), 2)
        self.assertEqual(_push(Q(1), False), 2)
        with localcontext() as ctx:
            ctx.prec = 145
            for r in (Q(1, 3), Q(1, 10**16), Q(2213, 17), Q(40, 567890)):
                v = Decimal(r.numerator) / r.denominator
                p = v * (3 * v + (9 * v * v + 16).sqrt()) / 4
                self.assertLessEqual(_push(r, False), Q(p))
                self.assertGreaterEqual(_push(r, True), Q(p))

    def test_maximum_at_matching_faces(self):
        # Two equal high-speed samples must not swamp a smaller difference
        # at a different port when taking the maximum over matching pairs.
        self.assertEqual(
            _peak([0, SCALE], [10 * SCALE, 0], [10 * SCALE, -SCALE], (0, 0)), [2, 2]
        )
        self.assertEqual(_peak([0], [0], [0], (1, 0)), [0, 2])
        self.assertEqual(
            _peak([0], [0], [SCALE], (0, 1)), _peak([0], [SCALE], [0], (1, 0))
        )
        lo, hi = _peak([0], [SCALE], [-SCALE], (Q(1, 256), Q(1, 4)))
        self.assertLessEqual(Q(str(lo)), _push(Q(255, 256), False))
        self.assertGreaterEqual(Q(str(hi)), _push(Q(257, 256), True))

    def test_coefficients(self):
        a = assemble(self.p)
        thermal = np.linspace(0, 0.1, a.grid.cells)
        naive = assemble(self.p | {"steps": self.p["steps"] * 8})
        self.assertTrue((naive.damping0 != a.damping0 * 8).any())
        refined = _refined(a, self.p, 8)
        np.testing.assert_array_equal(refined.damping(thermal), 8 * a.damping(thermal))
        self.assertEqual(refined.dscale, 8 * a.dscale)
        with self.assertRaisesRegex(ValueError, "mass2"):
            _refined(a, self.p | {"density": 3}, 2)
        with self.assertRaisesRegex(ValueError, "k16"):
            _refined(a, self.p | {"modulus": 5}, 2)

    def test_weak_drag_and_off_diagonal(self):
        p = self.p | {"drag": 0.0001, "steps": 12, "grid": 12}
        a = assemble(p)
        b = _refined(a, p, 8)
        self.assertTrue((a.B != b.B).nnz == 0)
        self.assertTrue((a.damping0 * 8 == b.damping0).all())
        off = _without_edges(a)
        _validate(a, off, True)
        np.testing.assert_array_equal(off.k16[~a.cubic], a.k16[~a.cubic])
        self.assertTrue(a.cubic.any())
        self.assertFalse(off.k16[a.cubic].any())
        with self.assertRaises(ValueError):
            _validate(a, off)
        with self.assertRaises(ValueError):
            _validate(a, assemble(p | {"modulus": 0}), True)

    def test_shared_state(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            data = {}
            with Recorder(folder / "trajectory.gz") as record:
                doc, _, _ = study(self.p, 1, 8, True, data, record)
            doc["trajectory_sha256"] = record.hexdigest()
            summary = folder / "summary.json"
            summary.write_text(json.dumps(doc), encoding="utf-8")
            np.savez_compressed(folder / "witness.npz", **data)
            original = Stepper.solve
            observed = []

            def capture(method, s, v, d):
                observed.append((method.a.grid.tick, s, v, d))
                return original(method, s, v, d)

            with patch.object(Stepper, "solve", capture):
                result = refinement(folder)
            self.assertEqual(
                result["levels"][0]["comparison"], doc["common_start"]["comparison"]
            )
            self.assertEqual([v[0] for v in observed], [32, 32, 64, 64, 128, 128])
            a = assemble(self.p)
            strain = (a.B @ data["x"]) / (16 * SCALE)
            for _, s, v, d in observed:
                np.testing.assert_array_equal(s, strain)
                np.testing.assert_array_equal(v, data["v"] / SCALE)
                np.testing.assert_array_equal(d, a.damping(data["thermal"]) / a.dscale)
            for level in result["levels"]:
                lo, hi = level["pressure_jump_max"]
                self.assertGreaterEqual(lo, 0)
                self.assertGreaterEqual(hi, lo)
                self.assertGreaterEqual(
                    hi, level["comparison"]["faces"]["port"]["pressure_jump"]
                )
            fine = refinement(folder, bits=96)
            self.assertEqual(fine["trajectory_sha256"], result["trajectory_sha256"])
            for coarse, polished in zip(result["levels"], fine["levels"], strict=True):
                self.assertEqual(coarse["tick"], polished["tick"])
                lo, hi = coarse["pressure_jump_max"]
                left, right = polished["pressure_jump_max"]
                self.assertLessEqual(lo, left)
                self.assertLessEqual(right, hi)
                self.assertGreater(left, 0)
                self.assertLess(max(polished["comparison"]["radius_upper"]), 1e-22)
            edge = refinement(folder, bits=96, edges_only=True)
            self.assertEqual(edge["removed"], "off_diagonal_elasticity")
            for level in edge["levels"]:
                self.assertIn("zero_edges", level["comparison"]["rotation"])
                self.assertGreater(level["pressure_jump_max"][0], 0)
            with self.assertRaises(ValueError):
                refinement(folder, bits=97)
            doc["trajectory_sha256"] = "wrong"
            summary.write_text(json.dumps(doc), encoding="utf-8")
            with (
                patch.object(Stepper, "solve", side_effect=AssertionError),
                self.assertRaisesRegex(ValueError, "trajectory digest"),
            ):
                refinement(folder)
