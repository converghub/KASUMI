"""Opt-in shock retries must preserve the problem and all its diagnostics."""

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from solvers import shock
from solvers.refine_shock import candidates
from tests.test_shock import NITROGEN, metrics, missed, nitrogen


def solve(p):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        report = shock.solve(p, folder, lambda *_: None)
        audit = json.loads((folder / "shock-budget.json").read_text())
    return report, audit


class ShockRefinementTests(unittest.TestCase):
    def test_unlisted_grids_and_limits(self):
        for case, limit in (("vortex", 320), ("tube", 1024), ("wedge", 1024)):
            with self.subTest(case=case):
                p = {"case": case, "nx": 107}
                attempts = list(candidates(p))
                self.assertEqual(attempts[0], {"nx": 214})
                self.assertEqual(attempts[-1], {"nx": limit})
                for override in attempts:
                    shock.validate(p | override)
                largest = p | {"nx": limit}
                self.assertEqual(list(candidates(largest)), [])
                self.assertEqual(
                    list(candidates(largest | {"scheme": "rusanov"})),
                    [{"scheme": "muscl"}],
                )
                with self.assertRaises(ValueError):
                    list(candidates(p | {"nx": limit + 1}))

    def test_rusanov_and_first_muscl_miss_remain_visible(self):
        p = {"case": "tube", "nx": 160, "scheme": "rusanov"}
        original = p.copy()
        coarse, _ = solve(p)
        attempts = candidates(p)
        first, _ = solve(p | next(attempts))
        fine, audit = solve(p | next(attempts))
        self.assertEqual(p, original)
        self.assertIn("Rusanov", coarse["method"])
        self.assertTrue(missed(coarse))
        self.assertTrue(missed(first))
        self.assertFalse(missed(fine))
        for result in first, fine:
            self.assertIn("MUSCL", result["method"])
            self.assertEqual(
                [(c[0], *c[2:]) for c in result["checks"]],
                [(c[0], *c[2:]) for c in coarse["checks"]],
            )
        self.assertEqual(audit["blend"]["cell_count"], 320)
        self.assertEqual(audit["merge"]["upper_binary64"], metrics(fine)["merge_cap"])

    def test_nitrogen_keeps_measurement_separate_from_ideal_check(self):
        shot = NITROGEN[2]
        p = nitrogen(shot, 256)
        override = next(candidates(p))
        self.assertEqual(override, {"nx": 512})
        result, _ = solve(p | override)
        self.assertFalse(missed(result))
        self.assertEqual(p, nitrogen(shot, 256))
        self.assertGreater(abs(metrics(result)["mach_tof"] - shot[2]), shot[3])
