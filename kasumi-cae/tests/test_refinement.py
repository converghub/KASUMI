"""Retry policy, case compatibility, mesh caps, criteria and receipt replay."""

import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import jobs
import project as pr
import refinement as ref
from solvers import geometry
from solvers.simplex import MeshCapacityError
from tests import refinement_study as study


class Refinement(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))

    def cli(self, code, *args):
        proc = subprocess.run(
            [sys.executable, "-B", "-W", "error", "cae.py", *args],
            cwd=pr.ROOT,
            check=False,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, code, proc.stderr)
        return json.loads(proc.stdout) if not code else proc.stderr

    def test_policy_and_evidence(self):
        ledger = pr.load(study.PUBLISHED / "results.json")
        attempts = ledger["cases"][study.CAPACITY]
        self.assertEqual(
            [a["override"] for a in attempts],
            [
                {},
                {"edge_refine": 1.25},
                {"surface_refine": 1.5, "edge_refine": 3.0},
            ],
        )
        for index, a in enumerate(attempts):
            self.assertEqual(bool(a["missed"]), index < 2)
            grid = ledger["runs"][a["run"]]["output"]["mesh_attempts"]
            self.assertLessEqual(grid[-1][1], 24000)
            self.assertTrue(all(n > 24000 for _, n in grid[:-1]))
        self.assertGreater(
            len(ledger["runs"][attempts[0]["run"]]["output"]["mesh_attempts"]), 1
        )
        attempts.pop(0)
        pr.store(self.root / "results.json", ledger)
        with self.assertRaisesRegex(ValueError, "retry history"):
            study.check(self.root)

    def test_protect_physics_and_criteria(self):
        with (
            patch.object(ref.refine_shock, "candidates", return_value=[{"mach": 1.7}]),
            self.assertRaisesRegex(ValueError, "物理条件"),
        ):
            list(ref.candidates("shock", pr.select("shock")))

        def rules(checks):
            return ref.criteria("water", {"metrics": {"wall": -20}, "checks": checks})

        load = next(iter(ref.LOADS))
        base = (load, 0.05, "<=", 0.1, "N")
        with self.assertRaisesRegex(ValueError, "荷重に比例"):
            rules([(load, 0.05, "<=", 0.101, "N")])
        with self.assertRaisesRegex(ValueError, "重複"):
            rules([base, base])
        rule = ("error", 1, "<=", 2, "%")
        a = rules([rule, base])
        ref.require_preserved(a, rules([base, rule]))
        for change in [
            [],
            [("error", 1, ">=", 2, "%")],
            [("error", 1, "<=", 2.1, "%")],
            [("error", 1, "<=", 2, "Pa")],
        ]:
            with self.assertRaisesRegex(ValueError, "判定条件"):
                ref.require_preserved(a, rules(change + [base]))

    def test_mesh_retries_only_capacity(self):
        with patch.object(
            geometry,
            "Mesh",
            side_effect=[
                MeshCapacityError(25000),
                SimpleNamespace(m=23500),
            ],
        ):
            grid, attempts = geometry._graded_grid(float, 3, 0, True)
            self.assertEqual(grid.m, 23500)
            self.assertEqual(attempts, ((0.26, 25000), (0.31, 23500)))
        for error, dimension, body, count in [
            (ValueError("inverted"), 3, True, 1),
            (MeshCapacityError(24001), 3, True, 3),
            (MeshCapacityError(24001), 3, False, 1),
            (MeshCapacityError(90001), 2, True, 1),
        ]:
            with patch.object(geometry, "Mesh", side_effect=error) as mesh:
                with self.assertRaises(type(error)):
                    geometry._graded_grid(float, dimension, 0, body)
                self.assertEqual(mesh.call_count, count)

    def test_cli_and_tampering(self):
        out = self.root / "retry"
        args = (
            "run",
            "shock",
            "--set",
            "scheme=rusanov",
            "--set",
            "nx=96",
            "--refine",
            "--out",
            out,
        )
        self.cli(2, *args, "--label", "bad\nname")
        self.assertFalse(out.exists())
        record = self.cli(0, *args)
        self.assertEqual(self.cli(0, "verify", out), record | {"same_sources": True})
        first, final = record["attempts"]
        self.assertTrue(first["missed"])
        self.assertEqual(final["override"], {"scheme": "muscl"})
        self.assertFalse(final["missed"])
        extra = out / "attempt-02"
        extra.mkdir()
        self.cli(2, "verify", out)
        extra.rmdir()
        last = out / "refinement.json"
        pr.store(last, record | {"attempts": [final]})
        self.cli(2, "verify", out)
        pr.store(last, record)
        (out / "attempt-00" / "report.json").write_text("{}")
        self.cli(2, "verify", out)

    def test_previous_water_case(self):
        src = self.root / "old"
        p = pr.load(study.EVIDENCE / "water" / "results.json")["offgrid-48"][
            "parameters"
        ]
        self.assertNotIn("substeps", p)
        doc = pr.create(src, "water", p)
        pr.store(src / "case.json", doc | {"parameters": p})
        pr.store(src / "progress.json", {"state": "queued"})
        old_hash = pr.digest(src / "case.json")
        self.assertEqual(jobs.row(src)["case"]["parameters"]["substeps"], 1)
        out = self.root / "tank"
        record = self.cli(
            0, "run", "--case", src, "--set", "substeps=2", "--refine", "--out", out
        )
        self.assertEqual(record["attempts"][-1]["override"], {"mesh": 4})
        self.assertEqual(
            pr.load(out / "attempt-01" / "case.json")["parameters"]["substeps"], 2
        )
        self.assertEqual(pr.digest(src / "case.json"), old_hash)
        self.assertTrue(self.cli(0, "verify", out)["passed"])


if __name__ == "__main__":
    unittest.main()
