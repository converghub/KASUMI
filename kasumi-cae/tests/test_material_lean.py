"""Regression tests at the JSON to Lean boundary for the material demo."""

import json
import subprocess
import sys
import unittest
from collections import OrderedDict
from fractions import Fraction
from pathlib import Path

from solvers.material import analyze
from solvers.material_lean import module


def run_cli(raw):
    return subprocess.run(
        [sys.executable, "-B", "-W", "error", "-m", "solvers.material_lean"],
        cwd=Path(__file__).resolve().parents[1],
        input=raw,
        check=False,
        capture_output=True,
        text=True,
    )


class MaterialLeanTests(unittest.TestCase):
    def test_cli_and_constant_order(self):
        report = analyze()
        result = run_cli(json.dumps(report, sort_keys=True))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, module(report))
        header, section, body, theorem, footer = result.stdout.split("\n\n")
        self.assertEqual(
            header,
            "import material_transition\nimport material_identify\n"
            "import material_loss\nimport material_compatible",
        )
        self.assertEqual(
            section,
            "noncomputable section\nnamespace Kasumi.FreeBoundary.Material.Record",
        )
        self.assertTrue(theorem.startswith("theorem checked_material :"))
        self.assertEqual(
            footer,
            "end Kasumi.FreeBoundary.Material.Record\nend\n"
            "#print axioms Kasumi.FreeBoundary.Material.Record.checked_material\n",
        )
        fields = {}
        for line in body.splitlines():
            head, literal = line.split(" : ℝ := ")
            self.assertTrue(head.startswith("def "))
            name = head[4:]
            self.assertNotIn(name, fields)
            self.assertEqual(str(Fraction(literal)), literal)
            fields[name] = literal
        self.assertEqual(
            list(fields),
            [
                *report["input"],
                "minimum",
                "well_squared",
                "fluid_pressure",
                "normal_difference",
                "quartic_difference",
                "position_error",
                "gradient_error",
                "plus",
                "minus",
                "noise_threshold",
                "centre_speed",
                "integrated_force_bound",
                "ratio_lower",
                "pulse_pressure",
                "solid_jacobian",
                "fluid_jacobian",
                "liquid_density",
                "gas_density",
                "solid_pressure",
                "normal_piola",
                "solid_energy",
                "fluid_energy",
            ],
        )
        self.assertEqual(fields["minimum"], "-128/9")
        self.assertEqual(fields["quartic_difference"], "1/576")
        self.assertEqual(fields["fluid_pressure"], "1/4")
        self.assertEqual(fields["pulse_pressure"], "283/108")
        self.assertEqual(fields["normal_piola"], "-3/2")

    def test_nondefault_report_and_absent_wells(self):
        custom = analyze(axial="7", step="0.2", frequency="1.5", noise="1/8")
        text = module(custom)
        self.assertIn("def position_error : ℝ := 2/5\n", text)
        self.assertIn("def centre_speed : ℝ := 14/9\n", text)
        self.assertIn(
            "def fluid_pressure : ℝ := " + custom["material"]["fluid_pressure"] + "\n",
            text,
        )
        self.assertNotIn("def fluid_pressure : ℝ := 1/4\n", text)
        for a in ("1", "2"):
            stable = analyze(axial=a)
            text = module(stable)
            self.assertNotIn("def well_squared ", text)
            self.assertNotIn("def fluid_pressure ", text)
            self.assertIn("def pulse_pressure ", text)
            stable["material"]["well_squared"] = "0"
            self.assertRaises(ValueError, module, stable)

    def test_checked_material_covers_both_sides_of_transition(self):
        common = [
            "0 < lateral",
            "lateral ≤ axial",
            "0 < stiffness",
            "0 < pressure",
            "0 < step",
            "0 < probe",
            "0 ≤ noise",
            "1 ≤ frequency",
            "minimum = axialMinimum stiffness axial lateral",
            "normal_difference = 4*stiffness*probe^2/3",
            "quartic_difference = 2*stiffness*probe^2/3",
        ]
        wells = [
            "2*lateral < axial",
            "well_squared = (axial^2-4*lateral^2)/2",
            "fluid_pressure = matchPressure axial lateral stiffness pressure",
        ]
        for axial in ("5/3", "7/4", "2"):
            with self.subTest(axial=axial):
                source = module(analyze(axial=axial, lateral="7/8"))
                theorem = source.split("\n\n")[3]
                statement, proof = theorem.split(" := by\n")
                claims = statement.removeprefix("theorem checked_material :").split("∧")
                self.assertEqual(
                    [claim.strip() for claim in claims],
                    common + (wells if axial == "2" else ["axial ≤ 2*lateral"]),
                )
                self.assertTrue(proof.strip().startswith("norm_num ["))
                self.assertEqual("matchPressure" in proof, axial == "2")
                if axial != "2":
                    self.assertNotIn("well_squared", source)
                    self.assertNotIn("fluid_pressure", source)

    def test_reject_noncanonical_inputs(self):
        for value in (
            6,
            6.0,
            True,
            None,
            "06",
            "+6",
            "6.0",
            "6e0",
            " 6",
            "12/2",
            "6/1",
            "6/0",
            "6\nend",
        ):
            with self.subTest(value=value):
                report = analyze()
                report["input"]["axial"] = value
                self.assertRaises(ValueError, module, report)

    def test_require_exact_schema(self):
        report = analyze()
        for value in (
            None,
            [],
            OrderedDict(report),
            {"input": []},
            {"input": report["input"]},
            {**report, "extra": True},
            {**report, "input": OrderedDict(report["input"])},
            {**report, "input": {**report["input"], "extra": "1"}},
            {**report, "benchmark": OrderedDict(report["benchmark"])},
        ):
            self.assertRaises(ValueError, module, value)
        del report["input"]["probe"]
        self.assertRaises(ValueError, module, report)

    def test_reject_tampered_or_mistyped_derived_values(self):
        for path, value in [
            (("material", "minimum"), "-256/18"),
            (("material", "normal_difference"), "0"),
            (("material", "quartic_difference"), "1/288"),
            (("material", "strongly_elliptic"), 0),
            (("benchmark", "probe", "separated"), 1.0),
            (("benchmark", "probe", "plus_interval"), ("-101/96", "-101/96")),
            (("benchmark", "tent", "samples", 4, "minus"), "1/4"),
            (("benchmark", "observations", "solid_cauchy_diagonal", 0), "0"),
            (("benchmark", "observations", "solid_energy"), "431/2\nend"),
            (("benchmark", "pulse", "fluid_pressure"), "1/4"),
            (("benchmark", "scope"), ""),
            (("input", "frequency"), "8191"),
        ]:
            with self.subTest(path=path):
                report = analyze()
                row = report
                for index in path[:-1]:
                    row = row[index]
                row[path[-1]] = value
                self.assertRaises(ValueError, module, report)

    def test_malformed_or_duplicate_json_emits_no_lean(self):
        raw = json.dumps(analyze())
        duplicate = raw.replace('"plus": "0"', '"plus": "0", "plus": "0"', 1)
        self.assertNotEqual(raw, duplicate)
        for bad in (
            duplicate,
            raw[:-1],
            raw.replace('"separated": true', '"separated": 1'),
        ):
            result = run_cli(bad)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertNotIn("Traceback", result.stderr)
