"""Tie the acceleration and grid results to the replayed sources and evidence."""

import gzip
import json
import re
import subprocess
import sys
import unittest
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import ClassVar

from test_general_records import GraphArticle


class ReactionRecords(GraphArticle, unittest.TestCase):
    entry = "reaction_result"
    new_count = 1297
    reused: ClassVar[set[str]] = {
        "free_body",
        "free_elastic",
        "free_tests",
        "free_virial",
        "free_pde",
        "free_balance",
        "free_dilation",
        "free_labels",
        "free_kinetic",
        "free_rigidity",
        "free_transport",
        "free_profile",
        "free_map",
        "free_relative",
        "free_estimate",
        "free_bound",
        "free_flight",
        "free_corrected",
        "free_path",
        "free_bootstrap",
        "free_jac",
        "free_lifespan",
        "free_motion",
    }
    graph: ClassVar[dict[str, tuple[str, ...]]] = {
        "free_body": (),
        "free_elastic": (),
        "free_tests": (),
        "free_virial": (),
        "free_pde": ("free_body", "free_elastic", "free_tests", "free_virial"),
        "free_balance": ("free_pde",),
        "free_dilation": ("free_pde",),
        "free_labels": ("free_pde",),
        "free_kinetic": ("free_pde",),
        "free_rigidity": (
            "free_dilation",
            "free_balance",
            "free_labels",
            "free_kinetic",
        ),
        "free_transport": ("free_rigidity",),
        "free_profile": ("free_transport",),
        "free_map": ("free_profile",),
        "reaction_acceleration": ("free_balance", "free_map"),
        "reaction_riesz": (),
        "reaction_response": ("reaction_acceleration", "reaction_riesz"),
        "reaction_material": ("reaction_response",),
        "reaction_limit": ("reaction_material",),
        "reaction_modulus": ("reaction_limit",),
        "reaction_local": ("reaction_response",),
        "reaction_layer": (),
        "reaction_map": ("reaction_layer", "free_map"),
        "reaction_load": (),
        "reaction_row": ("reaction_load", "free_elastic"),
        "reaction_operator": ("reaction_row",),
        "reaction_shock": ("reaction_load",),
        "reaction_balance": ("reaction_operator", "reaction_shock"),
        "reaction_power": ("reaction_balance",),
        "reaction_minimum": (),
        "reaction_solve": ("reaction_operator", "reaction_minimum"),
        "reaction_bracket": ("reaction_operator",),
        "reaction_feedback": ("reaction_power", "reaction_solve", "reaction_bracket"),
        "reaction_contrast": ("reaction_solve", "reaction_bracket"),
        "traction_rate": ("free_pde",),
        "traction_start": ("traction_rate", "reaction_material"),
        "traction_extension": ("traction_start", "free_labels"),
        "traction_chain": ("free_pde",),
        "traction_scale": ("traction_chain", "reaction_material"),
        "traction_frozen": ("reaction_material",),
        "free_relative": ("free_profile",),
        "free_estimate": ("free_relative",),
        "free_bound": ("free_virial",),
        "free_flight": ("free_profile",),
        "free_corrected": ("free_estimate", "free_bound", "free_flight"),
        "free_path": ("free_profile",),
        "free_bootstrap": ("free_corrected", "free_map", "free_path"),
        "free_jac": ("free_flight", "free_map"),
        "free_lifespan": ("free_transport",),
        "free_motion": ("free_bootstrap", "free_jac", "free_lifespan"),
        "traction_frame": ("traction_scale", "traction_frozen", "free_motion"),
        "traction_probe": ("free_pde",),
        "traction_uniform": ("reaction_material", "traction_rate"),
        "traction_layer": ("traction_probe", "traction_start", "traction_uniform"),
        "traction_tangent": ("traction_probe",),
        "traction_flux": ("traction_layer", "traction_tangent"),
        "traction_patch": ("traction_flux",),
        "traction_condition": ("traction_patch",),
        "traction_slab": ("free_body",),
        "traction_family": ("traction_rate", "traction_slab", "free_map"),
        "traction_cube": ("traction_condition", "traction_family"),
        "traction_evolution": ("traction_extension", "traction_frame", "traction_cube"),
        "traction_perturb": ("traction_evolution",),
        "traction_line": ("free_pde",),
        "traction_sample": ("traction_line", "traction_evolution"),
        "traction_witness": ("traction_sample",),
        "traction_range": ("traction_witness",),
        "transmission_law": ("free_elastic",),
        "transmission_jump": ("transmission_law",),
        "transmission_match": ("transmission_jump",),
        "transmission_front": ("transmission_match",),
        "transmission_test": ("transmission_front",),
        "transmission_run": ("transmission_test",),
        "transmission_join": ("transmission_run",),
        "transmission_inverse": ("transmission_join",),
        "transmission_check": ("transmission_inverse",),
        "transmission_example": ("transmission_check",),
        "transmission_map": ("transmission_join",),
        "transmission_particle": ("transmission_map",),
        "transmission_bound": ("transmission_particle",),
        "transmission_field": ("transmission_bound",),
        "transmission_position": ("transmission_field",),
        "transmission_interface": ("transmission_particle",),
        "transmission_shear": ("transmission_interface", "free_pde"),
        "orbit_distance": ("reaction_feedback",),
        "orbit_work": ("orbit_distance",),
        "orbit_error": ("orbit_work",),
        "enclose_force": ("reaction_feedback",),
        "enclose_heat": ("reaction_feedback",),
        "orbit_step": ("orbit_error", "enclose_force", "enclose_heat"),
        "orbit_path": ("orbit_step",),
        "orbit_fields": ("orbit_path",),
        "release_base": (),
        "release_bounds": ("release_base",),
        "release_medium": ("transmission_front", "release_bounds"),
        "release_order": ("release_base",),
        "release_rises": ("release_order", "release_bounds"),
        "release_root": ("release_medium", "release_rises"),
        "release_gas": ("release_root",),
        "release_wave": ("release_root", "transmission_shear"),
        "release_fan": ("transmission_run",),
        "release_lax": ("release_bounds",),
        "release_selection": ("release_medium", "release_fan", "release_lax"),
        "release_solution": ("release_wave", "release_selection"),
        "release_arrival": ("release_gas", "release_solution"),
        "release_simple": ("release_medium", "transmission_test"),
        "release_rays": ("transmission_test",),
        "release_rarefaction": (
            "release_solution",
            "release_gas",
            "release_simple",
            "release_rays",
        ),
        "release_interaction": ("release_arrival", "release_rarefaction"),
        "release_motion": ("release_interaction",),
        "release_wedge": ("release_solution",),
        "release_cert": ("release_order", "release_bounds"),
        "release_decimal": ("release_root", "release_cert"),
        "release_surface_box": ("release_arrival", "release_decimal", "release_simple"),
        "release_shear": ("release_solution", "release_arrival"),
        "release_guarantee": (
            "release_motion",
            "release_wedge",
            "release_surface_box",
            "release_shear",
        ),
        "release_thermal": ("release_root",),
        "release_loss": ("release_interaction", "release_thermal"),
        "release_decision": ("release_guarantee", "release_loss"),
        "shear_axial": ("release_loss",),
        "shear_data": (),
        "shear_law": ("shear_data",),
        "shear_integral": ("shear_law",),
        "shear_energy": ("shear_integral",),
        "shear_balance": ("shear_energy",),
        "shear_solution": ("shear_law",),
        "shear_pulse": ("shear_data",),
        "shear_moments": ("shear_energy", "shear_pulse"),
        "shear_cross": ("shear_energy", "shear_pulse"),
        "shear_difference": (
            "shear_balance",
            "shear_solution",
            "shear_moments",
            "shear_cross",
        ),
        "shear_diagonal": ("shear_difference",),
        "shear_incoming": ("shear_cross", "shear_moments"),
        "shear_pressures": ("shear_data", "release_guarantee"),
        "shear_gap": ("shear_difference", "shear_pressures", "release_decision"),
        "shear_closed": ("shear_diagonal", "shear_incoming", "shear_gap"),
        "shear_hermite": ("shear_pulse",),
        "shear_bound": ("shear_data",),
        "shear_grid": (
            "shear_balance",
            "shear_hermite",
            "shear_bound",
            "shear_solution",
        ),
        "shear_separation": ("shear_grid", "shear_gap"),
        "shear_kinematics": (
            "shear_solution",
            "shear_hermite",
            "shear_moments",
            "release_motion",
        ),
        "shear_shock": ("shear_kinematics", "release_shear"),
        "shear_unique": ("shear_balance", "shear_solution"),
        "shear_joint": (
            "shear_axial",
            "shear_closed",
            "shear_separation",
            "shear_shock",
            "shear_unique",
        ),
        "bath_data": ("shear_integral",),
        "bath_paths": ("bath_data",),
        "bath_path_bound": ("bath_paths",),
        "bath_memory": ("bath_path_bound",),
        "bath_fixed": ("bath_memory",),
        "bath_strip": ("bath_data",),
        "bath_tube": ("bath_paths", "bath_strip"),
        "bath_flux": ("bath_data",),
        "bath_bulk": ("bath_flux",),
        "bath_response": ("bath_fixed", "bath_tube", "bath_bulk"),
        "bath_release": ("bath_memory", "bath_flux", "release_decision"),
        "bath_transport": ("bath_strip",),
        "bath_balance": ("bath_bulk", "bath_transport"),
        "bath_heat": ("bath_response", "bath_release", "bath_balance", "shear_axial"),
        "bath_contrast": ("bath_heat",),
        "bath_positive": ("bath_heat",),
        "bath_enclose": ("bath_tube",),
        "bath_errors": ("bath_heat",),
        "bath_residual": ("bath_response",),
        "bath_motion": ("bath_residual", "shear_kinematics"),
        "bath_certificate": ("bath_errors", "bath_motion"),
        "bath_cone": ("bath_heat",),
        "bath_ode": ("bath_heat",),
        "bath_packet": ("bath_ode",),
        "bath_shock": ("bath_heat",),
        "bath_quartic": ("bath_shock",),
        "bath_linear": ("bath_shock",),
        "bath_crossing": ("bath_quartic", "bath_linear", "bath_motion", "shear_shock"),
        "bath_diagnostic": ("bath_crossing",),
        "bath_amplification": ("bath_cone", "bath_packet", "bath_diagnostic"),
        "bath_lag_step": ("bath_amplification",),
        "bath_input": ("bath_response",),
        "bath_pressure": ("bath_input", "bath_ode"),
        "bath_stroke": ("bath_fixed",),
        "bath_cycle": ("bath_pressure", "bath_stroke", "bath_motion"),
        "bath_work_step": ("bath_cycle",),
        "bath_piston": ("bath_cycle", "bath_positive"),
        "bath_shape": ("bath_crossing",),
        "bath_contact": ("bath_heat", "release_shear"),
        "bath_selection": ("bath_piston", "bath_shape", "bath_contact"),
        "bath_prefix": ("bath_input",),
        "bath_return": ("bath_prefix", "bath_piston", "bath_amplification"),
        "bath_opening": ("bath_selection",),
        "bath_emission": ("bath_piston",),
        "bath_storage": ("bath_piston",),
        "bath_scatter": ("bath_piston",),
        "bath_independent": ("bath_emission", "bath_storage", "bath_opening"),
        "bath_reverse": (
            "bath_opening",
            "bath_emission",
            "bath_storage",
            "bath_scatter",
            "bath_independent",
            "release_decision",
        ),
        "bath_guarantee": ("bath_certificate", "bath_piston", "bath_shape"),
        "bath_window": ("bath_selection",),
        "echo_core": ("bath_input", "bath_positive"),
        "echo_fields": ("echo_core",),
        "echo_clock": ("echo_core",),
        "echo_drive": ("echo_fields", "echo_clock", "bath_cycle"),
        "echo_shock": ("echo_core",),
        "echo_mechanics": ("echo_fields", "echo_clock"),
        "echo_stability": ("echo_drive", "echo_shock", "echo_mechanics"),
        "echo_power": ("echo_stability",),
        "echo_solve": ("echo_power",),
        "echo_defect": ("echo_solve", "bath_certificate"),
        "echo_jump": ("echo_shock",),
        "echo_reservoir": ("echo_solve", "echo_jump"),
        "echo_solid": ("echo_drive",),
        "echo_advance": ("echo_reservoir", "echo_solid"),
        "echo_gain": ("echo_advance",),
        "echo_place": ("echo_solid", "echo_mechanics"),
        "echo_displacement": ("echo_place",),
        "echo_energy": ("echo_mechanics", "echo_drive", "echo_jump"),
        "echo_tail": ("echo_solid",),
        "echo_ledger": ("echo_reservoir", "echo_energy", "echo_tail"),
        "echo_capture": ("echo_jump", "echo_clock", "echo_mechanics"),
        "echo_trace": ("echo_mechanics", "echo_drive"),
        "echo_curl": ("echo_trace", "echo_reservoir", "bath_diagnostic"),
        "echo_inventory": ("echo_energy",),
        "echo_rectangle": ("echo_mechanics",),
        "echo_local": ("echo_inventory", "echo_rectangle"),
        "reaction_result": (
            "reaction_modulus",
            "reaction_local",
            "reaction_map",
            "reaction_feedback",
            "reaction_contrast",
            "traction_perturb",
            "traction_range",
            "transmission_example",
            "transmission_position",
            "transmission_shear",
            "orbit_fields",
            "release_decision",
            "shear_joint",
            "bath_contrast",
            "bath_positive",
            "bath_enclose",
            "bath_certificate",
            "bath_lag_step",
            "bath_work_step",
            "bath_selection",
            "bath_return",
            "bath_reverse",
            "bath_guarantee",
            "bath_window",
            "echo_defect",
            "echo_gain",
            "echo_place",
            "echo_displacement",
            "echo_ledger",
            "echo_capture",
            "echo_curl",
            "echo_local",
        ),
    }

    def test_article_counts_and_theorem_references(self):
        root = Path(__file__).resolve().parent
        article = (root / "papers/reaction_result.typ").read_text()
        notes = (self.records / "README.md").read_text()
        audit = (self.records / "audit.txt").read_text().splitlines()
        named = int(audit[3].split()[-1])
        modules = int(audit[6].split()[1].split("=")[1])
        self.assertIn(
            f"{modules} modules with {named} named source theorems, "
            f"including {self.new_count} in this study",
            article,
        )
        self.assertIn(
            f"{self.new_count}定理を含む{modules}モジュール、名前付きの定理{named}件",
            notes,
        )
        for name in (
            "balance_condition",
            "unstable_start",
            "finite_samples",
            "sample_obstruction",
            "quadratic_classification",
            "quadratic_unique",
            "two_shocks",
            "verified_scattering",
            "weak_across",
            "whole_field",
            "placement_bound",
            "certified_trajectory",
            "gas_curl",
            "coupled_release",
            "forced",
            "transmitted_balance",
            "no_collision",
            "minimax_surface",
            "decide_surface",
            "component_uncertainty",
            "coupled_shear",
            "shock_curl",
            "five_balance",
            "closed_heat",
            "grid_separates",
            "coupled_sample",
            "coupled_thermal",
            "thermal_comparison",
            "coupled_piston",
            "coupled_column",
            "capture",
            "specified_mach",
            "rectangle_balance",
            "rectangle_energy",
            "material_law",
            "source_balance",
            "hot",
            "five",
            "advanced_front",
            "onset",
            "terminal_gain",
            "heat_per_advance",
            "surface_gain",
            "dynamic_curl",
            "column_error",
            "motion_time_error",
            "piston_comparison",
            "piston_ambiguity",
            "reversed_observation",
            "surface_reversal",
            "independent_drives",
            "piston_reconstruction",
            "piston_window",
            "reading_radius",
            "cycle_residual",
            "pressure_work",
            "pressure_motion",
            "spatial_curl_drop",
            "contact_uncertainty",
            "piston_work_step",
            "reconstruction",
            "contact_laws",
            "thermal_curl",
            "measured_curl",
            "stronger_curl",
            "feedback_gap",
            "clock_step",
            "all_positive",
        ):
            self.assertIn(f'"{name}"', article)
        figures = re.findall(r"#caption\[Figure (\d+)\.\]", article)
        self.assertEqual(
            figures,
            ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13"],
        )

    def test_continuum_sample(self):
        root = Path(__file__).resolve().parent
        cae = root.parent / "kasumi-cae"
        names = ("h", "ux0", "ux_y", "uy0", "uy_x", "epsilon", "Kx", "Ky")
        inputs = json.loads((cae / "examples/traction/start.json").read_text())
        self.assertEqual(inputs["y0"], "0")
        lean = (root / "examples/traction_sample.lean").read_text()
        values = re.search(r"def sample : Reading := ⟨([^⟩]+)⟩", lean)
        self.assertIsNotNone(values)
        self.assertEqual(
            [Fraction(inputs[key]) for key in names],
            [Fraction(x.strip()) for x in values[1].split(",")],
        )
        output = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.traction_check",
                "examples/traction/start.json",
            ],
            cwd=cae,
        )
        report = json.loads(output)
        self.assertEqual(
            report, json.loads((self.records / "traction.json").read_text())
        )
        self.assertEqual(report["input"], inputs)
        self.assertEqual(report["status"], "incompatible")
        self.assertEqual(report["signed_interval"], ["31/32", "41/32"])
        self.assertEqual(
            report["signed_interval"], [report["lower_bound"], report["upper_bound"]]
        )

    def test_same_experiment(self):
        doc = json.loads((self.records / "summary.json").read_text())
        case = (
            Path(__file__).resolve().parents[1]
            / "kasumi-cae/examples/receiver/case.json"
        )
        self.assertEqual(doc["parameters"], json.loads(case.read_text())["parameters"])
        self.assertEqual((doc["periods"], doc["gain"]), (3, 8))
        with gzip.open(self.records / "trajectory.gz") as stream:
            digest = sha256()
            for block in iter(lambda: stream.read(65536), b""):
                digest.update(block)
        self.assertEqual(digest.hexdigest(), doc["trajectory_sha256"])
        self.assertEqual(
            digest.hexdigest(),
            "c9efa825dafe9a6c8d7580b7cd280d23f85ccffb37220fa97ce0d2da86e9b55c",
        )
        run = doc["primary"]
        history = json.loads((self.records / "history.json").read_text())
        self.assertEqual(len(history), run["steps"])
        self.assertEqual(
            (len(history), run["cells"], run["faces"], run["ports"]),
            (36, 3456, 9720, 72),
        )
        self.assertEqual(run["final"], history[-1]["energy"])
        self.assertEqual(
            run["min"]["volume_min"], min(r["volume_min"] for r in history)
        )
        self.assertLess(run["max_balance_discrepancy"], 1e-15)
        bounds = run["restart_bounds"]
        self.assertEqual(
            max(r["radius"] for r in history), bounds["midpoint_l2_max_upper"]
        )
        self.assertLess(bounds["midpoint_l2_max_upper"], 5e-10)
        budget = run["budget"]
        self.assertLess(budget["recorded_energy"][1], budget["energy_upper"])
        self.assertLess(budget["energy_upper"], 0.018522)
        self.assertEqual(doc["common_start"]["step_index"], 24)
        pair = doc["common_start"]["comparison"]
        self.assertGreater(pair["faces"]["surface"]["displacement"], 1.1767e-5)
        self.assertGreater(pair["faces"]["port"]["pressure_jump"], 1.3054e-8)
        self.assertGreater(pair["gas_curl"]["lower"], 7.28e-4)
        self.assertTrue(pair["rotation"]["gas"])
        self.assertLess(pair["rotation"]["elastic"][1], pair["rotation"]["zero_mu"][0])
        self.assertLess(pair["rotation"]["zero_mu"][1], 0)
        for key in ("shock", "drag", "fluid", "solid", "slip"):
            self.assertGreater(bounds["heat"][key][0], 0)
            self.assertGreater(pair["heat_rate"][key], 0)
        self.assertEqual(
            set(doc["comparisons"]), {"no_swirl", "no_feedback", "zero_mu", "half_dt"}
        )

    def test_duration_controls(self):
        doc = json.loads((self.records / "summary.json").read_text())
        saved = []
        for file, bits, mode in (
            ("refinement-base.json", 40, "mu"),
            ("refinement.json", 96, "mu"),
            ("refinement-edges.json", 96, "off_diagonal_elasticity"),
        ):
            series = json.loads((self.records / file).read_text())
            self.assertEqual(series["start_time"], 1)
            self.assertEqual(series["trajectory_sha256"], doc["trajectory_sha256"])
            self.assertEqual((series["bits"], series["removed"]), (bits, mode))
            self.assertEqual([s["tick"] for s in series["levels"]], [24, 48, 96, 192])
            saved.append(series["levels"])
            for s in saved[-1]:
                self.assertEqual(s["tick"], s["factor"] * 24)
                self.assertEqual(s["h"], 1 / s["tick"])
                lo, hi = s["pressure_jump_max"]
                self.assertTrue(0 <= lo <= hi)
                if bits == 40:
                    continue
                self.assertGreater(lo, 0.0)
                c = s["comparison"]
                self.assertGreater(min(c["heat_rate"].values()), 0.0)
                self.assertGreater(c["gas_curl"]["lower"], 0.0)
                self.assertGreater(c["faces"]["surface"]["displacement"], 0.0)
                self.assertLess(max(c["radius_upper"]), 6e-27)
                rotation = c["rotation"]
                self.assertTrue(rotation["gas"])
                self.assertGreater(rotation["lower"], 0)
                self.assertLess(rotation["elastic"][1], 0)
                self.assertLess(
                    rotation["zero_mu" if mode == "mu" else "zero_edges"][1], 0
                )
        base, fine, edges = saved
        self.assertEqual(base[0]["comparison"], doc["common_start"]["comparison"])
        for coarse, polished in zip(base, fine, strict=True):
            self.assertLessEqual(
                coarse["pressure_jump_max"][0], polished["pressure_jump_max"][0]
            )
            self.assertGreaterEqual(
                coarse["pressure_jump_max"][1], polished["pressure_jump_max"][1]
            )
        self.assertGreater(fine[-1]["pressure_jump_max"][0], 1.7980e-17)
        self.assertLess(fine[-1]["pressure_jump_max"][1], 1.7981e-17)
        self.assertGreater(edges[-1]["pressure_jump_max"][0], 2.0105e-18)
        self.assertLess(edges[-1]["pressure_jump_max"][1], 2.0106e-18)
        first = edges[0]["comparison"]
        self.assertGreater(first["faces"]["surface"]["displacement"], 1.557e-6)
        for key, lower in zip(
            ("shock", "drag", "fluid", "solid", "slip"),
            (1.555e-13, 9.530e-9, 7.046e-8, 1.614e-7, 8.587e-7),
            strict=True,
        ):
            self.assertGreater(first["heat_rate"][key], lower)

    def run_record(self, module, name, *args):
        cae = Path(__file__).resolve().parents[1] / "kasumi-cae"
        result = subprocess.check_output(
            [sys.executable, "-B", "-W", "error", "-m", f"solvers.{module}", *args],
            cwd=cae,
        )
        self.assertEqual((self.records / name).read_bytes(), result)
        return json.loads(result)

    def test_elastic_return(self):
        data = self.run_record("elastic_echo", "echo.json", "--cells", "400")
        on, off = data["active"], data["passive"]
        cert = data["shockCertificate"]
        self.assertEqual(cert["checkedNodes"], 401)
        self.assertEqual(cert["onset"], "121/200")
        self.assertEqual(cert["labelAtOnset"], "81/200")
        self.assertEqual(cert["terminalHeat"], data["change"]["heat"]["shock"])

        def check(pair, left, right):
            lo, hi = map(Fraction, pair)
            self.assertLessEqual(Fraction(left), lo)
            self.assertLessEqual(lo, hi)
            self.assertLessEqual(hi, Fraction(right))

        def delta(a, b):
            return Fraction(a[0]) - Fraction(b[1]), Fraction(a[1]) - Fraction(b[0])

        for name, left, right in (
            ("shock", "20", "24.33"),
            ("fluid", "-110.30", "-98.85"),
            ("solid", "-80.60", "-74.31"),
            ("drag", "6.20", "12.13"),
            ("slip", "7.16", "13.12"),
        ):
            check(
                [Fraction(x) * 10**9 for x in data["change"]["heat"][name]],
                str(left),
                str(right),
            )
        check(data["change"]["thermal"], "-.00041306", "-.00040398")
        check(delta(on["impact"], off["impact"]), "-4.43e-8", "-3.65e-8")
        for name, left, right in (
            ("front", ".744e-6", ".844e-6"),
            ("contact", "614e-6", "631e-6"),
            ("surface", "6.76e-6", "7.37e-6"),
        ):
            check(delta(on["frames"][-1][name], off["frames"][-1][name]), left, right)
        check(on["curl"]["ahead"], "3.4511", "3.4513")
        check(on["curl"]["behind"], "4.4548", "4.4551")
        check(on["normalResidual"], "-1.18e-5", "1.18e-5")
        check(on["energyResidual"], "-7.86e-4", "7.86e-4")
        for key, radius in (
            ("axial", "1.647e-5"),
            ("thermal", "5.270e-4"),
            ("ray", "0.008082"),
        ):
            self.assertLess(Fraction(on["reconstruction"][key]), Fraction(radius))
        viewer = subprocess.check_output(
            [sys.executable, "-B", "-W", "error", str(self.records / "echo_view.py")]
        )
        self.assertEqual(viewer, (self.records / "echo.html").read_bytes())
        vtk = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.elastic_vtk",
                "--cells",
                "400",
                "--step",
                "400",
            ],
            cwd=Path(__file__).resolve().parents[1] / "kasumi-cae",
        )
        self.assertEqual(vtk, (self.records / "echo.vtk").read_bytes())
        self.assertIn(b"CELLS 1201 10809\n", vtk)
        self.assertIn(b"POINTS 4816 double\n", vtk)

    def test_thermal_case(self):
        report = self.run_record(
            "thermal_rays",
            "thermal.json",
            "--cells",
            "400",
            "--point",
            "1/2",
            "1/3",
            "--profile",
            "1/16",
        )
        release = json.loads((self.records / "release.json").read_text())["direct"]
        curl = report["curl"]
        self.assertEqual(report["pressure"], release["pressure"])
        self.assertEqual(report["impact_time"], release["thin_layer"]["impact_time"])
        self.assertEqual(curl["stretch"], release["water_stretch"])
        self.assertEqual(curl["time"], report["profile"]["time"])
        self.assertEqual(
            report["profile"]["x"][348:365:4],
            [str(Fraction(i, 100)) for i in range(87, 92)],
        )

        def contains(box, value):
            lo, hi = map(Fraction, box)
            self.assertLessEqual(lo, value)
            self.assertGreaterEqual(hi, value)

        for mode in ("hot", "frozen"):
            case = report[mode]
            self.assertEqual(case["heat"]["shock"], release["thin_layer"]["total_loss"])
            self.assertTrue(all(Fraction(v[0]) > 0 for v in case["heat"].values()))
            contains(case["balance"], 0)
            contains(case["mass"], Fraction(8, 15))
            self.assertLess(Fraction(case["max_node_width"]), Fraction("2.9e-4"))
            self.assertLess(Fraction(case["max_slab_width"]), Fraction("8.66e-3"))
            self.assertLess(
                Fraction(curl[mode]["downstream"][1]),
                Fraction(curl[mode]["upstream"][0]),
            )
            self.assertLess(Fraction(curl[mode]["upstream"][1]), -1)
        contains(report["balance_change"], 0)
        contains(curl["stencil"]["hot_minus_frozen"], 0)
        self.assertLess(Fraction(curl["memory"]["hot_minus_frozen"][1]), 0)
        for side, lo, hi in (
            ("upstream", "-3.955e-7", "-3.360e-7"),
            ("downstream", "-4.322e-7", "-3.672e-7"),
        ):
            left, right = map(Fraction, curl["hot_minus_frozen"][side])
            self.assertLessEqual(Fraction(lo), left)
            self.assertLessEqual(left, right)
            self.assertLessEqual(right, Fraction(hi))
        for name, lo, hi in (
            ("shock", 0, 0),
            ("drag", "-12.86", "-11.57"),
            ("fluid", "53.88", "58.53"),
            ("solid", "27.47", "29.05"),
            ("slip", "-13.73", "-12.42"),
        ):
            left, right = map(Fraction, report["heat_change"][name])
            self.assertLessEqual(Fraction(lo), left * 10**6)
            self.assertLessEqual(left, right)
            self.assertLessEqual(right * 10**6, Fraction(hi))
        self.assertGreater(
            Fraction(report["hot_minus_frozen"]["1"]["solid_at_water"][0]),
            Fraction("1.5498e-4"),
        )
        viewer = subprocess.check_output(
            [sys.executable, "-B", "-W", "error", str(self.records / "thermal_view.py")]
        )
        self.assertEqual(viewer, (self.records / "thermal.html").read_bytes())
        vtk = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_vtk",
                "--cells",
                "400",
            ],
            cwd=Path(__file__).resolve().parents[1] / "kasumi-cae",
        )
        self.assertEqual(vtk, (self.records / "thermal.vtk").read_bytes())
        self.assertIn(b"CELLS 1202 10818\n", vtk)
        self.assertIn(b"POINTS 4820 double\n", vtk)

    def test_independent_gains_and_surface_order(self):
        report = self.run_record("thermal_order", "piston_order.json", "--cells", "400")
        self.assertTrue(report["reversal_certified"])
        self.assertEqual(report["gain"], ["0", "1"])
        self.assertEqual(report["intermediate"], ["0.6", "0.601"])
        before, after = report["without_work"], report["with_work"]
        for row, key, lo, hi in (
            (before, "direct_minus_split", "0.00001451", "0.00002127"),
            (after, "split_minus_direct", "0.00019254", "0.00027463"),
        ):
            a, b = map(Fraction, row[key])
            self.assertLess(Fraction(lo), a)
            self.assertLessEqual(a, b)
            self.assertLess(b, Fraction(hi))
        margin = Fraction(after["half_gap_lower"])
        self.assertGreater(margin, Fraction("0.000096273"))
        self.assertLessEqual(
            2 * margin, Fraction(after["split"][0]) - Fraction(after["direct"][1])
        )

    def test_surface_order_resolution(self):
        cae = Path(__file__).resolve().parents[1] / "kasumi-cae"
        for n, expected, lo, hi in (
            (32, False, "-135.19", "605.44"),
            (64, True, "45.99", "422.18"),
        ):
            with self.subTest(cells=n):
                sample = json.loads(
                    subprocess.check_output(
                        [
                            sys.executable,
                            "-B",
                            "-W",
                            "error",
                            "-m",
                            "solvers.thermal_order",
                            "--cells",
                            str(n),
                        ],
                        cwd=cae,
                    )
                )
                self.assertEqual(sample["reversal_certified"], expected)
                a, b = map(Fraction, sample["with_work"]["split_minus_direct"])
                self.assertLess(Fraction(lo), 10**6 * a)
                self.assertLess(10**6 * b, Fraction(hi))
                self.assertEqual(a > 0, expected)
                self.assertGreater(b, 0)

    def test_pressure_work_and_observations(self):
        report = self.run_record(
            "thermal_piston",
            "piston.json",
            "--cells",
            "400",
            "--point",
            "1/2",
            "1/3",
            "--profile",
            "1/16",
        )
        baseline = json.loads((self.records / "thermal.json").read_text())
        curve = report["history"]
        end = curve[-1]
        turn = report["curl"]
        self.assertEqual(len(curve), 401)
        self.assertEqual(report["pressure"], baseline["pressure"])
        self.assertEqual(report["impact_time"], baseline["impact_time"])
        self.assertEqual(end["heat"]["shock"], baseline["hot"]["heat"]["shock"])
        self.assertEqual(turn["origin"], baseline["curl"]["X"])
        self.assertEqual(turn["shift"], curve[25]["shift"])
        self.assertEqual(turn["time"], report["profile"]["time"])
        self.assertEqual(report["profile"]["x"], baseline["profile"]["x"])
        self.assertEqual(report["point"]["time"], "1/2")
        self.assertEqual(report["point"]["x"], "1/3")
        self.assertEqual(set(end["heat"]), {"shock", "drag", "fluid", "solid", "slip"})
        for j, row in enumerate(curve):
            self.assertEqual(Fraction(row["time"]), Fraction(j, 400))
            for k in ("theta", "kinetic", "speed", "shift", "pressure_increment"):
                self.assertEqual(Fraction(row[k][0]) > 0, j > 0)
            gross = tuple(map(Fraction, row["gross"]))
            loss = tuple(
                sum(Fraction(pair[i]) for pair in row["heat"].values()) for i in (0, 1)
            )
            remaining = tuple(
                Fraction(row["theta"][i]) + Fraction(row["kinetic"][i]) for i in (0, 1)
            )
            self.assertLessEqual(
                max(loss[0], gross[0], remaining[0]),
                min(loss[1], gross[1], remaining[1]),
            )

        # Rounded-out enclosures in Table 13 and Sections 41–44.
        def covers(pair, minimum, maximum):
            a, b = map(Fraction, pair)
            self.assertLessEqual(Fraction(minimum), a)
            self.assertLessEqual(a, b)
            self.assertLessEqual(b, Fraction(maximum))

        for key, lo, hi in (
            ("shock", ".02937", ".02938"),
            ("fluid", ".00182", ".00194"),
            ("drag", ".02470", ".02506"),
            ("solid", ".00047", ".00050"),
            ("slip", ".02448", ".02484"),
        ):
            covers(end["heat"][key], lo, hi)
        covers(end["pressure_increment"], ".00505", ".00511")
        covers(end["theta"], ".08086", ".08165")
        covers(end["shift"], ".00149256", ".00152111")
        covers(report["rate_drop"], "9.948e-8", "7.1796e-7")
        for key, maximum in (("work_balance", "4.44e-7"), ("balance", "8.03e-4")):
            covers(report[key], "-" + maximum, maximum)
            self.assertLessEqual(Fraction(report[key][0]), 0)
            self.assertGreaterEqual(Fraction(report[key][1]), 0)
        radii = report["time_radius"]
        self.assertEqual(report["point"]["time_interval"], ["199/400", "1/2"])
        self.assertEqual(report["profile"]["time_interval"], ["3/50", "1/16"])
        for key, bound in (
            ("shock", "36.77"),
            ("drag", "174.00"),
            ("fluid", "57.11"),
            ("solid", "10.93"),
            ("slip", "172.73"),
            ("surface", "127.41"),
            ("contact", "100.72"),
            ("theta", "441.87"),
            ("shift", "20.56"),
            ("kinetic", "0.261"),
            ("speed", "51.34"),
            ("pressure_increment", "27.62"),
        ):
            self.assertLess(10**6 * Fraction(radii[key]), Fraction(bound))
        for key in (
            "surface",
            "speed",
            "shift",
            "kinetic",
            "gross",
            "shock",
            "drag",
            "fluid",
            "solid",
            "slip",
        ):
            # Positions and all cumulative channels are monotone on every
            # complete time strip. Check the worst printed box independently.
            pairs = [row["heat"].get(key, row.get(key)) for row in curve]
            if key == "surface":
                pairs.reverse()
            full = max(
                Fraction(pairs[i + 1][1]) - Fraction(pairs[i][0]) for i in range(400)
            )
            self.assertLessEqual(full, 2 * Fraction(radii[key]))
            self.assertLessEqual(2 * Fraction(radii[key]) - full, Fraction("1e-25"))
        self.assertLess(Fraction(report["ray_radius"]), Fraction(".004326"))
        self.assertLess(Fraction(report["traction_radius"]), Fraction(".008652"))
        for side, other, bound in (
            ("left", "upstream", "1.1278e-6"),
            ("right", "downstream", "1.3465e-6"),
        ):
            # Separate trace intervals overlap. Subtracting them would
            # lose the strict sign proved by the joint comparison.
            a, b = map(Fraction, turn[side])
            c, d = map(Fraction, baseline["curl"]["hot"][other])
            self.assertLess(max(a, c), min(b, d))
            self.assertGreater(Fraction(turn["reduction_lower"][side]), Fraction(bound))
        vtk = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.thermal_vtk",
                "--piston",
                "--cells",
                "400",
            ],
            cwd=Path(__file__).resolve().parents[1] / "kasumi-cae",
        )
        self.assertEqual(vtk, (self.records / "piston.vtk").read_bytes())
        self.assertIn(b"CELLS 1202 10818\n", vtk)
        self.assertIn(b"POINTS 4820 double\n", vtk)
        self.assertIn(b"pressure_increment 1 1 double", vtk)

    def test_sampled_shear(self):
        report = self.run_record(
            "antiplane", "antiplane.json", "--cells", "128", "--point", "1/2", "-1/15"
        )
        release = json.loads((self.records / "release.json").read_text())
        self.assertEqual(report["point"], ["1/2", "-1/15"])
        for branch, axial in zip(
            (report["direct"], *report["split"], report["split_family"]),
            (release["direct"], *release["split"], release["split_family"]),
            strict=True,
        ):
            self.assertEqual(branch["pressure"], axial["pressure"])
            self.assertEqual(branch["heat"]["shock"], axial["thin_layer"]["total_loss"])
            self.assertLess(Fraction("0.427"), Fraction(branch["T"][0]))
            self.assertLess(Fraction(branch["T"][1]), Fraction("0.429"))
            for balance in (
                branch["axial_balance"],
                branch["balance"],
                branch["grid"]["balance"],
            ):
                lo, hi = map(Fraction, balance)
                self.assertLessEqual(lo, 0)
                self.assertGreaterEqual(hi, 0)
                if branch is not report["split_family"]:
                    self.assertLess(max(-lo, hi), Fraction("2e-22"))
            for name, heat in branch["heat"].items():
                lo, hi = map(Fraction, branch["grid"]["heat_enclosure"][name])
                self.assertGreater(lo, 0)
                self.assertLessEqual(lo, Fraction(heat[0]))
                self.assertLessEqual(Fraction(heat[1]), hi)
        proof = (self.records.parents[1] / "examples/shear_separation.lean").read_text()
        self.assertIn("theorem grid_separates {N : ℕ} (hn : 128 ≤ N)", proof)
        for n, bounds in report["error_bounds"].items():
            for key, factor in (
                ("drag", 20),
                ("fluid", 16),
                ("solid", 4),
                ("slip", 12),
            ):
                self.assertIn(f"radius N {factor}", proof)
                self.assertEqual(Fraction(bounds[key]), Fraction(factor, int(n) ** 4))
            self.assertEqual(Fraction(bounds["shock"]), 0)
        diffs = report["direct_minus_split"]
        self.assertEqual(
            {k for k, (a, b) in diffs["64"].items() if Fraction(a) <= 0 <= Fraction(b)},
            {"drag", "fluid"},
        )
        for name, minimum in {
            "shock": "0.01163",
            "drag": "2.50e-7",
            "fluid": "-7.11e-7",
            "solid": "-1.29e-6",
            "slip": "3.04e-6",
        }.items():
            a, b = map(Fraction, diffs["128"][name])
            if Fraction(minimum) > 0:
                self.assertGreater(a, Fraction(minimum))
            else:
                self.assertLess(b, Fraction(minimum))
        state = report["direct"]
        for key in ("velocity", "stress", "velocity_X", "acceleration"):
            a = Fraction(state["grid"]["point_states"][0][key][0])
            b = Fraction(state["point_states"][0][key][0])
            self.assertNotEqual(a, b)
            self.assertLessEqual(
                abs(a - b), Fraction(report["error_bounds"]["128"]["fluid_" + key])
            )

    def test_offline_shear_view(self):
        page = subprocess.check_output(
            [sys.executable, "-B", "-W", "error", str(self.records / "shear_view.py")]
        )
        self.assertEqual((self.records / "antiplane.html").read_bytes(), page)
        data = json.loads(page.split(b"const data = ", 1)[1].split(b";", 1)[0])
        self.assertEqual(len(data["faces"]), 162)
        self.assertEqual(len(data["fields"]["vorticity_z"]), 162)
        self.assertEqual(
            data["diff"],
            json.loads((self.records / "antiplane.json").read_text())[
                "direct_minus_split"
            ],
        )
        self.assertNotIn(b"__RECORDS__", page)

    def test_shear_snapshot(self):
        cae = Path(__file__).resolve().parents[1] / "kasumi-cae"
        data = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-W",
                "error",
                "-m",
                "solvers.antiplane_vtk",
                "--cells",
                "128",
                "--time",
                "1/16",
            ],
            cwd=cae,
        )
        self.assertEqual(data, (self.records / "antiplane.vtk").read_bytes())
        lines = data.decode("ascii").splitlines()
        count = int(
            next(row for row in lines if row.startswith("CELL_DATA ")).split()[1]
        )

        def scalar(name):
            start = lines.index(f"SCALARS {name} double 1") + 2
            return list(map(float, lines[start : start + count]))

        def field(name):
            return float(lines[lines.index(f"{name} 1 1 double") + 1])

        self.assertEqual(count, 162)
        front = field("water_shock_x")
        self.assertGreater(field("water_shock_rate"), 0)
        self.assertEqual(field("time"), 1 / 16)
        k = next(i for i, x in enumerate(scalar("label_X")) if x > front)
        curl = scalar("vorticity_z")
        self.assertLess(curl[k], curl[k - 1])
        self.assertLess(curl[k - 1], 0)
        saved = json.loads((self.records / "antiplane.json").read_text())
        for key, (lo, hi) in saved["direct"]["grid"]["heat"].items():
            self.assertLessEqual(float(lo), field("t1_" + key))
            self.assertLessEqual(field("t1_" + key), float(hi))
            self.assertGreaterEqual(
                Fraction(field("t1_" + key + "_interp_upper")),
                Fraction(saved["error_bounds"]["128"][key]),
            )

    def test_release_case(self):
        report = self.run_record("release", "release.json", "--point", "2.05")
        root = self.records.parents[1]
        intervals = (root / "examples/release_decimal.lean").read_text()
        decision = (root / "examples/release_decision.lean").read_text()
        guarantee = (root / "examples/release_guarantee.lean").read_text()
        self.assertEqual(report["T"], "1")
        self.assertEqual(Fraction(report["point"]), Fraction("2.05"))
        branches = [report["direct"], *report["split"]]
        self.assertEqual(
            [Fraction(v["y"]) for v in branches],
            [Fraction(s) for s in ("0.68", "0.6", "0.601")],
        )
        for key, branch in zip(("direct", "first", "last"), branches, strict=True):
            proof = intervals.split(f"theorem {key}_decimal", 1)[1].split(":= by", 1)[0]
            self.assertIn("Icc " + " ".join(branch["z"]), proof)
            self.assertLess(Fraction(branch["residuals"]["upper"][1]), 0)
            self.assertGreater(Fraction(branch["residuals"]["lower"][0]), 0)
            self.assertEqual(branch["waves"]["release"]["strict_lax"], key == "direct")
            self.assertTrue(branch["waves"]["water"]["strict_lax"])
            self.assertTrue(
                all(Fraction(q["loss_rate"][0]) > 0 for q in branch["waves"].values())
            )
            self.assertEqual(len(branch["point_states"]), 1)
            self.assertEqual(
                Fraction(branch["point_states"][0]["J"][0]), Fraction(branch["y"])
            )
            thin = branch["thin_layer"]
            self.assertLess(Fraction(thin["residuals"]["lower"][1]), 0)
            self.assertGreater(Fraction(thin["residuals"]["upper"][0]), 0)
            self.assertLess(Fraction(thin["rarefaction"]["right_X"][1]), 0)
            self.assertGreater(Fraction(thin["gas_shock"]["loss_rate"][0]), 0)
        surface = report["thin_surface"]
        self.assertIn(surface["prediction"], guarantee)
        self.assertIn("0.0000090746", guarantee)
        self.assertIn("0.0000090744", guarantee)
        self.assertLessEqual(
            Fraction(surface["worst_error_upper"]), Fraction("0.0000090746")
        )
        self.assertGreaterEqual(
            Fraction(surface["minimax_radius"][0]), Fraction("0.0000090744")
        )
        self.assertIn("ε ≤ 0.0000085", decision)
        self.assertIn("-0.5289585 < u", decision)
        self.assertLessEqual(
            Fraction(surface["split_enclosure"][1]), Fraction("-0.5289670634")
        )
        self.assertGreaterEqual(
            Fraction(surface["direct_enclosure"][0]), Fraction("-0.5289499103")
        )
        self.assertGreater(
            Fraction(report["direct"]["thin_layer"]["total_loss"][0])
            - Fraction(report["split_family"]["thin_layer"]["total_loss"][1]),
            Fraction("0.006"),
        )

    def test_transmission_case(self):
        report = self.run_record("transmission", "transmission.json")
        self.assertEqual(report["p"], "4")
        for file in ("transmission_example", "reaction_result"):
            lean = (self.records.parents[1] / "examples" / f"{file}.lean").read_text()
            for key in ("q", "r"):
                endpoints = " ".join(report[key])
                self.assertIn(f"u.{key} ∈ Icc {endpoints}", lean)
                signs = report["residuals"][key]
                self.assertLess(Fraction(signs["lower"][1]), 0)
                self.assertGreater(Fraction(signs["upper"][0]), 0)
        self.assertLess(Fraction(report["tau"][1]), Fraction(report["T"][0]))
        self.assertGreater(Fraction(report["total_loss"][0]), 0)
        for wave in report["waves"].values():
            self.assertGreater(Fraction(wave["loss_rate"][0]), 0)

    def test_continuum_reconstruction(self):
        fields = self.run_record("transmission_fields", "transmission-fields.json")
        inputs = json.loads((self.records / "transmission.json").read_text())
        self.assertEqual(fields["domain"], [-1, 2])
        self.assertEqual(fields["phases"][0]["time"][1], inputs["tau"])
        self.assertEqual(fields["phases"][1]["time"], [inputs["tau"], inputs["T"]])
        self.assertEqual(
            fields["states"]["water_q"]["pressure"][0],
            fields["states"]["gas_q"]["pressure"][0],
        )
        for key, limit in {
            "pressure": "1.07e-18",
            "velocity": "2.66e-19",
            "stretch": "1.14e-19",
            "momentum": "4.53e-19",
            "energy": "4.43e-19",
        }.items():
            self.assertTrue(0 < Fraction(fields["l1_upper"][key]) < Fraction(limit))
        self.assertTrue(0 < Fraction(fields["placement_upper"]) < Fraction("2.07e-19"))

    def test_bound_from_initial_state(self):
        report = self.run_record(
            "reaction_orbit",
            "orbit.json",
            str(self.records),
            "--case",
            "examples/receiver",
        )
        doc = json.loads((self.records / "summary.json").read_text())
        self.assertEqual(report["trajectory_sha256"], doc["trajectory_sha256"])
        self.assertEqual((report["steps"], report["gain"], report["tick"]), (36, 8, 24))
        history = json.loads((self.records / "history.json").read_text())
        for i, (trial, check) in enumerate(
            zip(history, report["history"], strict=True), 1
        ):
            self.assertEqual(check["step"], i)
            self.assertGreaterEqual(check["midpoint_velocity_upper"], trial["radius"])
            for key in ("surface", "jump", "gas_curl", "volume_min"):
                lo, hi = check["fields"][key]
                self.assertLessEqual(lo, trial[key])
                self.assertLessEqual(trial[key], hi)
            for key, val in zip(
                ("shock", "drag", "fluid", "solid", "slip"), trial["heat"], strict=True
            ):
                lo, hi = check["heat"][key]
                self.assertTrue(0 < lo <= val <= hi)
        self.assertEqual(report["heat"], report["history"][-1]["heat"])
        self.assertLess(report["maxima"]["endpoint_velocity_upper"], 6.75e-8)
        self.assertLess(report["maxima"]["cell_heat_error_upper"], 1.03e-8)
        for key, bound in {
            "surface": 1.13e-8,
            "fluid_pressure": 2.87e-7,
            "gas_curl": 5.61e-6,
            "jump": 7.13e-8,
            "volume_min": 4.77e-8,
        }.items():
            self.assertLess(report["field_errors"][key], bound)
            self.assertGreater(report["fields"][key][0], 0)
