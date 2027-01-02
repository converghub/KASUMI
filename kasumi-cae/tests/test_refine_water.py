"""Water retries keep the input physics, output clock and diagnostic extrema."""

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from motion import film
from solvers import water
from solvers.refine_water import candidates


def solve(p, folder):
    result = water.solve(p, folder, lambda *_: None)
    trace = np.genfromtxt(folder / "gauges.csv", names=True, delimiter=",")
    return result, trace


class WaterRefinementTests(unittest.TestCase):
    def test_retry_controls(self):
        p = {"mode": "gate", "count": 0, "mesh": 2, "dt": 0.002, "duration": 0.084}
        original = p.copy()
        overrides = list(candidates(p))
        self.assertEqual(
            overrides, [{"mesh": 4}, {"mesh": 6}, {"mesh": 6, "substeps": 16}]
        )
        self.assertEqual(p, original)
        for change in overrides:
            self.assertEqual(water.validate(p | change), water.validate(p) | change)
        high = p | {"mesh": 6}
        self.assertEqual(list(candidates(high)), [{"substeps": 16}])
        self.assertFalse(list(candidates(high | {"substeps": 16})))
        self.assertFalse(list(candidates(high | {"mode": "still"})))
        radial = p | {"mode": "cylinder", "depth": 0.0}
        self.assertEqual(next(candidates(radial)), {"mesh": 6})
        # Refuse an invalid source. Respect a physical body too massive for
        # an otherwise available fine grid instead of altering its density.
        with self.assertRaises(ValueError):
            list(candidates(p | {"mesh": 7}))
        bodies = {"mesh": 2, "count": 1, "a": 0.2, "b": 0.2}
        attempts = list(candidates(bodies))
        self.assertTrue(attempts)
        for change in attempts:
            water.validate(bodies | change)
            self.assertLess(change["mesh"], 6)

    def test_static_retry_preserves_the_mixed_cell_check(self):
        p = water.SPEC["presets"][1]["values"] | {"mesh": 2, "depth": 0.47}
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            coarse, _ = solve(p, folder)
            fine, _ = solve(p | next(candidates(p)), folder)
        label = "静水荷重の理論差"
        initial = {row[0]: row for row in coarse["checks"]}
        retried = {row[0]: row for row in fine["checks"]}
        self.assertEqual(initial.keys(), retried.keys())
        self.assertEqual(initial[label][2:], retried[label][2:])
        self.assertGreater(initial[label][1], initial[label][3])
        self.assertLessEqual(retried[label][1], retried[label][3])

    def test_dyadic_clock_and_legacy_commands(self):
        p = {"mesh": 1, "count": 0, "mode": "still"}
        _, args, *_ = water._controls(p)
        explicit = p | {"substeps": 1}
        self.assertEqual(water._controls(explicit)[1], args)
        self.assertEqual(
            film.plan({"parameters": p}), film.plan({"parameters": explicit})
        )
        for n in (True, 0, 1.5, 3, 5, 32, "4"):
            with self.subTest(n=n), self.assertRaises(ValueError):
                water.validate(p | {"substeps": n})
        with (
            TemporaryDirectory() as tmp,
            self.assertRaisesRegex(RuntimeError, "power of two"),
        ):
            water._execute(args + ["3"], Path(tmp), lambda *_: None)

    def test_subcycling_matches_dense_steps_and_film(self):
        p = water.SPEC["presets"][3]["values"] | {
            "mesh": 1,
            "duration": 0.048,
            "dt": 0.006,
            "frames": 0,
            "substeps": 4,
        }
        count = p["substeps"]
        dense = p | {"dt": p["dt"] / count, "substeps": 1}
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            _, fine = solve(dense, folder)
            report, sampled = solve(p, folder)
            (folder / "case.json").write_text(json.dumps({"parameters": p}))
            film.build(folder)
            head = film.head(folder)
            self.assertEqual(head["size"][0], len(sampled) + 1)
            self.assertEqual(head["time"][-1], p["duration"])
            self.assertLessEqual(head["gap"], 0.501 / 255)
        self.assertEqual(len(fine), count * len(sampled))
        metrics = {k: v for k, *_, v in report["metrics"]}
        self.assertEqual(metrics["steps"], len(fine))
        groups = fine.reshape(len(sampled), count)
        samples = ("time_s", "dt_last_s", "water_m3", "wall_N", "probe_Pa", "front50_m")
        for key in samples:
            np.testing.assert_array_equal(sampled[key], groups[key][:, -1])
        for key in (
            "cfl",
            "div_per_s",
            "residual_ratio",
            "imbalance",
            "alpha_over",
            "alpha_under",
            "max_dt_s",
        ):
            np.testing.assert_array_equal(sampled[key], groups[key].max(axis=1))
        np.testing.assert_array_equal(
            sampled["min_dt_s"], groups["min_dt_s"].min(axis=1)
        )
        for key in ("parts", "extra_cycles", "cut_trials", "cut_used"):
            np.testing.assert_array_equal(sampled[key], groups[key].sum(axis=1))
