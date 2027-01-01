"""Compare the cell bounds with integrals of finite 3D fields."""

import json
import subprocess
import sys
import unittest
from decimal import Decimal
from fractions import Fraction as Q
from pathlib import Path

from solvers.material_cells import demo, evaluate


def run_cli(raw=None):
    return subprocess.run(
        [
            sys.executable,
            "-B",
            "-W",
            "error",
            "-m",
            "solvers.material_cells",
            *([] if raw is None else ["--stdin"]),
        ],
        cwd=Path(__file__).resolve().parents[1],
        input=raw,
        capture_output=True,
        text=True,
        check=False,
    )


def nonconstant():
    # Weight 1 on (I, (1,2,-1)), weight 2 on (2I + e1 ⊗ e2, (0,-1,3)).
    # The determinant moment is 1 + 2*8, whereas m det(A/m) = 125/9.
    return {
        "m": "3",
        "rho": "1.5",
        "k": "2/5",
        "p": "7/3",
        "F": [["1", "1", "0"], ["0", "1", "0"], ["0", "0", "1"]],
        "j": "1",
        "v": ["2", "-1", "1/2"],
        "W": ["1", "0", "5"],
        "A": [["5", "2", "0"], ["0", "5", "0"], ["0", "0", "5"]],
        "J": "17",
        "upper": "1553/60",
    }


class MaterialCellTests(unittest.TestCase):
    def test_example_uses_measured_energy(self):
        result = demo()
        cell = result["cells"][0]
        self.assertEqual(cell["input"]["W"], ["0"] * 3)
        self.assertEqual(cell["input"]["A"], cell["input"]["F"])
        self.assertEqual(cell["input"]["J"], "8")
        self.assertEqual(
            result["totals"],
            {"lower": "6337/8", "upper": "14609281/18432", "error_bound": "8833/18432"},
        )
        point_errors = []
        for sign, s in zip([1, -1], result["demo"]["samples"], strict=True):
            self.assertEqual(s["weight"], "1/2")
            self.assertEqual(s["r"], "2")
            shear, velocity = Q(s["G"][1][2]), Q(s["w"][1])
            self.assertEqual((shear, velocity), (Q(sign, 8), Q(sign, 4)))
            point_errors.append(velocity**2 + Q(80, 3) * shear**2)
        actual = Q(result["demo"]["actual_error"])
        self.assertEqual(actual, sum(point_errors) / 2)
        self.assertEqual(actual, Q(23, 48))
        self.assertEqual(Q(cell["error_bound"]) - actual, Q(1, 18432))

    def test_integrals_not_means_or_determinant_of_average(self):
        cell = evaluate([nonconstant()])["cells"][0]
        self.assertEqual(cell["input"]["rho"], "3/2")
        self.assertNotEqual(Q(cell["input"]["J"]), Q(125, 9))
        # Integrate the two energy densities, predictions and errors separately.
        energy = Q(3, 4) * (6 + 2 * 10) + Q(7, 3) + 2 * (Q(26, 15) + Q(7, 24))
        self.assertEqual(energy, Q(cell["input"]["upper"]))
        kinetic = Q(3, 2) * (Q(-1, 2) + 2 * Q(5, 2) - 3 * Q(21, 8))
        prediction = (
            kinetic + 3 * Q(43, 15) + Q(4, 3) * (-1 + 2 * 3) - Q(17, 5) * (0 + 2 * 7)
        )
        self.assertEqual(Q(cell["lower"]), prediction)
        self.assertEqual(prediction, Q(-1795, 48))
        actual = (
            Q(3, 4) * (Q(49, 4) + 2 * Q(41, 4))
            + Q(2, 3) * (1 + 2 * 3)
            + 2 * Q(7 * 49, 3 * 8)
        )
        self.assertLessEqual(actual, Q(cell["error_bound"]))
        self.assertEqual(Q(cell["error_bound"]), energy - prediction)

    def test_subunit_reference_volume_and_changed_determinant(self):
        # F = I/2, G = I,  m = 2/3. Both elastic shear energies vanish,
        # but the affine correction and the pressure remainder are nonzero.
        def diagonal(x):
            return [[x if i == j else "0" for j in range(3)] for i in range(3)]

        cell = dict(
            nonconstant(),
            m="2/3",
            k="1/2",
            p="1/7",
            j="1/2",
            F=diagonal("1/2"),
            v=["0"] * 3,
            W=["0"] * 3,
            A=diagonal("2/3"),
            J="2/3",
            upper="2/21",
        )
        totals = evaluate([cell])["totals"]
        self.assertEqual(Q(totals["lower"]), Q(16, 21) - Q(1, 6) - Q(16, 3))
        actual = Q(1, 16) + Q(14, 3)
        self.assertEqual(Q(totals["error_bound"]) - actual, Q(5, 48))

    def test_exact_constant_state_and_zero_coefficients(self):
        f = [["2", "1", "1"], ["1", "1", "1"], ["1", "1", "2"]]
        # det F = 1, with nonzero off-diagonal entries.
        c = dict(
            nonconstant(),
            F=f,
            A=[[str(2 * int(x)) for x in row] for row in f],
            m="2",
            k="0",
            rho="2",
            p="3",
            J="2",
            v=["1/2", "0", "0"],
            W=["1", "0", "0"],
            upper="13/2",
        )
        self.assertEqual(
            evaluate([c])["totals"],
            {"lower": "13/2", "upper": "13/2", "error_bound": "0"},
        )
        c.update(p="0", W=["0"] * 3, v=["0"] * 3, upper="0")
        self.assertEqual(evaluate([c])["totals"]["error_bound"], "0")

    def test_sum_and_cli_roundtrip(self):
        example = run_cli()
        self.assertEqual(example.returncode, 0, example.stderr)
        self.assertEqual(json.loads(example.stdout), demo())
        cells = [demo()["cells"][0]["input"], nonconstant()]
        result = run_cli(json.dumps(cells))
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report, evaluate(cells))
        self.assertNotIn("demo", report)
        totals = report["totals"]
        self.assertEqual(Q(totals["upper"]), Q(14609281, 18432) + Q(1553, 60))
        self.assertEqual(Q(totals["lower"]), Q(6337, 8) - Q(1795, 48))
        self.assertEqual(
            Q(totals["error_bound"]), sum(Q(c["error_bound"]) for c in report["cells"])
        )
        self.assertEqual(
            evaluate([]),
            {"cells": [], "totals": {"upper": "0", "lower": "0", "error_bound": "0"}},
        )

    def test_many_denominators(self):
        base = dict(nonconstant(), k="0", p="0", v=["0"] * 3, W=["0"] * 3)
        cells = [dict(base, upper=f"1/{10**63 + i}") for i in range(80)]
        total = evaluate(cells)["totals"]["error_bound"]
        numerator, denominator = total.split("/")
        self.assertGreater(len(denominator), 4300)
        self.assertEqual(
            Q(int(Decimal(numerator)), int(Decimal(denominator))),
            sum(Q(c["upper"]) for c in cells),
        )

    def test_domain_schema_and_inconsistent_upper(self):
        example = demo()["cells"][0]["input"]
        for key, value in [
            ("m", "0"),
            ("rho", "-2"),
            ("k", "-1"),
            ("p", "-1"),
            ("j", "0"),
            ("j", "3"),
            ("J", "0"),
            ("J", "-8"),
            ("j", 2),
            ("W", ["0", False, "0"]),
            ("W", [0, 0, 0]),
            ("v", "000"),
            ("F", [["1"]] * 3),
            ("A", ["123"] * 3),
            ("A", example["A"][:2]),
            ("k", "1/0"),
            ("upper", "1e65"),
            ("upper", "792"),
            ("W", ["2", "0", "0"]),
            ("extra", "1"),
        ]:
            with self.subTest(key=key, value=value):
                self.assertRaises(ValueError, evaluate, [{**example, key: value}])
        for malformed in (example, [[]], [{}], [None], {**example, "upper": "1"}):
            self.assertRaises(ValueError, evaluate, malformed)
        # Even when lower is negative, kinetic and pressure averages require
        # a positive upper. No simultaneous cancellation across cells is allowed.
        self.assertRaises(
            ValueError, evaluate, [example, dict(nonconstant(), upper="0")]
        )

    def test_bad_json_and_invalid_second_cell_give_no_partial_result(self):
        text = json.dumps([nonconstant()])
        duplicate = text.replace('"m": "3"', '"m": "3", "m": "3"')
        self.assertNotEqual(duplicate, text)
        for raw in (
            duplicate,
            text[:-1],
            json.dumps([nonconstant(), dict(nonconstant(), j="2")]),
        ):
            failed = run_cli(raw)
            self.assertEqual(failed.returncode, 2)
            self.assertEqual(failed.stdout, "")
            self.assertNotIn("Traceback", failed.stderr)
