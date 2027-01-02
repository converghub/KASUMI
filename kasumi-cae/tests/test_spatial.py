"""Check the interval replay, resolution study and conditional Lean witnesses."""

import json
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, pairwise
from pathlib import Path

from flint import ctx

from solvers.material_box import SCALE, TICKS
from solvers.spatial import matrices, solve
from solvers.spatial_enclosure import certify
from solvers.spatial_run import STUDY, replay
from solvers.spatial_view import render

RECORD = Path(__file__).resolve().parents[2] / "research/records/spatial_result"


class Spatial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((RECORD / "spatial.json").read_bytes())
        cls.cases = cls.data["cases"]

    def test_recheck_from_cubics(self):
        before = ctx.prec
        self.assertEqual(replay(self.data), self.data)
        self.assertEqual(before, ctx.prec)
        self.assertEqual(render(self.data), (RECORD / "spatial.html").read_text())
        self.assertEqual(
            [(c["degree"], c["steps"], Q(c["mach"]), Q(c["end"])) for c in self.cases],
            list(STUDY),
        )

    def test_resolution_crossover(self):
        a, b, c, d, e, sonic, *_ = self.cases
        for x, y in pairwise((a, b, c)):
            self.assertLess(y["spatial"], x["spatial"] // 100)
        self.assertGreater(c["temporal"], c["spatial"])
        self.assertLess(d["temporal"], d["spatial"])
        self.assertLess(e["state"], d["state"] // 20)
        self.assertGreater(sonic["direct_slabs"], 0)
        for case in self.cases:
            self.assertGreater(case["curl"][0], 0)
            self.assertGreater(case["jacobian_lower"], 0)
            self.assertEqual(case["labels"], 3 * case["state"])
            self.assertGreaterEqual(
                case["epsilon"], max(case["temporal"], case["spatial"])
            )
            self.assertTrue(all(0 <= x <= case["state"] for x in case["heat_errors"]))
        self.assertGreaterEqual(a["bend"][1], 0)
        self.assertLess(e["bend"][1], 0)

    def test_heat_intervals(self):
        c = self.cases[4]
        measured = [Q(x, SCALE) for x in c["heats"]]
        bounds = [Q(x, TICKS) for x in c["heat_errors"]]
        for i, j in combinations((3, 2, 1, 0, 4), 2):
            self.assertLess(measured[i] + bounds[i], measured[j] - bounds[j])
            self.assertGreater(measured[i] - bounds[i], 0)
        self.assertEqual(c["heats"], c["knots"][-1][0][-7:-2])

    def test_no_shared_mutable_state(self):
        with self.assertRaises(TypeError):
            matrices(6)[0][0][0] = 1
        original = deepcopy(self.cases[0]["knots"])
        rebuilt = certify(original, *STUDY[0])
        original[-1][0][0] += SCALE
        self.assertEqual(rebuilt, self.cases[0])

    def test_altered_record(self):
        for key in (
            "knots",
            "spatial",
            "heats",
            "balance",
            "jacobian_lower",
            "state",
            "bend",
        ):
            data = deepcopy(self.data)
            data["cases"] = data["cases"][:1]
            case = data["cases"][0]
            if key == "knots":
                case[key][3][0][1] += SCALE // 8
            elif isinstance(case[key], list):
                case[key][0] += 1
            else:
                case[key] -= 1
            with self.subTest(key=key), self.assertRaises(ValueError):
                replay(data)
        with self.assertRaises(ValueError):
            replay({"cases": []})

    def test_invalid_slabs(self):
        for i in (0, 1):
            a = deepcopy(self.cases[0]["knots"])
            a[2][i][0] = True
            with self.assertRaises(ValueError):
                certify(a, *STUDY[0])
        a = deepcopy(self.cases[0]["knots"])
        a[0][0][2] += 1
        with self.assertRaisesRegex(ValueError, "initial"):
            certify(a, *STUDY[0])
        a = deepcopy(self.cases[0]["knots"])
        a[2][0][0] = -SCALE
        with self.assertRaisesRegex(ValueError, "zero volume"):
            certify(a, *STUDY[0])
        for args in ((2, 8, 2, 1), (3, False, 2, 1), (4, 1, Q(9, 10), 1), (4, 1, 2, 0)):
            with self.assertRaises(ValueError):
                solve(*args)
