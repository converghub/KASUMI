"""Tie the acceleration and grid results to the replayed sources and evidence."""

import gzip
import json
import unittest
from hashlib import sha256
from pathlib import Path
from typing import ClassVar

from test_general_records import GraphArticle


class ReactionRecords(GraphArticle, unittest.TestCase):
    entry = "reaction_result"
    new_count = 196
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
        "reaction_result": (
            "reaction_modulus",
            "reaction_local",
            "reaction_map",
            "reaction_feedback",
            "reaction_contrast",
        ),
    }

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
