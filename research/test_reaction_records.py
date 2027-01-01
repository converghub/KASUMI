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
    new_count = 334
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
        "reaction_result": (
            "reaction_modulus",
            "reaction_local",
            "reaction_map",
            "reaction_feedback",
            "reaction_contrast",
            "traction_perturb",
            "traction_range",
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
        ):
            self.assertIn(f'"{name}"', article)
        figures = re.findall(r"#caption\[Figure (\d+)\.\]", article)
        self.assertEqual(figures, ["1", "2", "3"])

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
