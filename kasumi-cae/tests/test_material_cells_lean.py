"""Exercise the continuum replay generator on material and fluid cells."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from solvers.material_cells import demo, evaluate
from solvers.material_cells_lean import module


def run_cli(raw):
    return subprocess.run(
        [
            sys.executable,
            "-B",
            "-W",
            "error",
            "-m",
            "solvers.material_cells_lean",
            "--stdin",
        ],
        input=raw,
        text=True,
        capture_output=True,
        check=False,
        cwd=Path(__file__).resolve().parents[1],
    )


class CellsReplayTests(unittest.TestCase):
    def test_default_roundtrip(self):
        inputs = [row["input"] for row in demo()["cells"]]
        self.assertEqual(module(), module(inputs))
        output = module()
        for value in ("14609281/18432", "6337/8", "8833/18432"):
            self.assertIn(value, output)
        self.assertIn("cell_bound_from_moments h he hu hw hG hJ", output)
        self.assertIn("∫ x, cellError c x ∂c.μ", output)
        self.assertEqual(output.count("#print axioms"), 2)

    def test_mixed_cells(self):
        # The second cell has zero stiffness. In the third, neither the
        # reference gradient nor its determinant agrees with the measurement.
        row = demo()["cells"][0]["input"]
        eye = [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]]
        fluid = dict(row, F=eye, A=eye, J="1", j="1", upper="1", rho="1", k="0")
        solid = dict(
            row,
            F=[["8", "1/2", "0"], ["0", "1", "2"], ["0", "0", "1"]],
            A=eye,
            v=["3", "-2", "1"],
            W=["0", "1/3", "0"],
            J="17/2",
            m="5/4",
            upper="20000",
        )
        cells = [row, fluid, solid]
        result = run_cli(json.dumps(cells))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, module(cells))
        self.assertEqual(result.stdout.count("cell_bound_from_moments"), 3)
        for i, cell in enumerate(evaluate(cells)["cells"]):
            self.assertIn(f"theorem measured_{i} ", result.stdout)
            self.assertIn(f"≤ ({cell['error_bound']})", result.stdout)
        total = sum(Fraction(x["error_bound"]) for x in evaluate(cells)["cells"])
        self.assertIn(f"= ({total}) := by norm_num", result.stdout)
        self.assertIn("theorem measured_total : (0 : ℝ) = (0)", module([]))

    def test_reject_malformed_rows(self):
        row = demo()["cells"][0]["input"]
        bad = dict(row, upper="0) --")
        for raw in [
            "null",
            '[{"m":"1","m":"2"}]',
            json.dumps([row, bad]),
            json.dumps([dict(row, k=False)]),
        ]:
            result = run_cli(raw)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
