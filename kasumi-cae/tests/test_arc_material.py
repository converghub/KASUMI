"""Material switches, exact limits and executable evidence for the arc case."""

import math
import unittest
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import project
from solvers.arc import validate
from solvers.arc_fields import frames, samples
from solvers.arc_material import certificate
from solvers.arc_report import results

FORMAL = Path(__file__).resolve().parents[2] / "research" / "proofs" / "formal"


def params(**overrides):
    return project.checked("arc", project.select("arc", 4) | overrides)


class ArcMaterial(unittest.TestCase):
    def point(self, key, result, expected, section="state"):
        report, exact = result
        self.assertEqual([Q(v) for v in exact[section][key]], [expected, expected], key)
        a, b = report["arc"][section][key]
        self.assertGreater(a, 0)
        self.assertLessEqual(max(Q(a), Q(str(a))), expected)
        self.assertGreaterEqual(min(Q(b), Q(str(b))), expected)

    def test_presets_and_full_window(self):
        for i in range(4):
            self.assertEqual(project.select("arc", i)["reinforcement"], "unit")
        p = params()
        self.assertEqual(p["reinforcement"], "certified")
        self.assertEqual(p["duration"], 0.8)
        r = results(p)
        report, _ = r
        self.assertEqual(
            project.summary(report), {"missed": [], "count": 13, "passed": True}
        )
        self.assertTrue(report["arc"]["within_horizon"])
        self.assertEqual(report["arc"]["reinforcement"], "certified")
        self.point("unit_horizon", r, Q(1, 20))
        self.point("viscous_limit", r, Q(4, 5))
        self.point("horizon", r, Q(4, 5))
        self.point("weight", r, Q(107, 50))
        self.point("transverse_stiffness", r, Q(107, 50))
        self.point("certified_weight", r, Q(107, 50))
        self.point("certified_margin", r, Q(25, 1112))
        self.point("certified_mixed_margin", r, Q(25, 36696))
        self.point("exposure", r, Q(8, 5), "budget")
        metrics = {k: v for k, _, _, v in report["metrics"]}
        state = report["arc"]["state"]
        for key in (
            "unit_horizon",
            "horizon",
            "certified_margin",
            "certified_mixed_margin",
        ):
            self.assertEqual(metrics[key], state[key][0])
        self.assertEqual(metrics["certified_weight"], state["certified_weight"][1])
        with self.assertRaisesRegex(ValueError, "ν/k"):
            params(duration=math.nextafter(p["duration"], math.inf))
        for choice in ("", "1", "CERTIFIED", True, 1):
            with self.subTest(choice=choice):
                with self.assertRaisesRegex(ValueError, "補強設計"):
                    params(reinforcement=choice)
                with self.assertRaisesRegex(ValueError, "補強設計"):
                    validate(p | {"reinforcement": choice})

    def test_coefficients_when_stiffness_exceeds_bulk(self):
        # P/ρ=1/2 < k, reciprocal squared stretch 4. At angle 2 the
        # two strain bounds coincide. At 3 the stretch bound is active.
        for alpha, weight, denominator, norm in (
            (1.0, Q(111, 4), 228, 6),
            (1.5, Q(131, 4), 858, 11),
        ):
            with self.subTest(alpha=alpha):
                r = results(
                    params(
                        gamma=2,
                        offset=0,
                        density=1,
                        capacity=2,
                        nu=1,
                        stiffness=1,
                        alpha=alpha,
                        duration=1,
                        length=0.125,
                        radius=0.7,
                    )
                )
                self.point("weight", r, weight)
                self.point("transverse_stiffness", r, 2 * weight)
                self.point("certified_margin", r, Q(1, denominator))
                self.point(
                    "certified_mixed_margin", r, Q(1, denominator * (1 + 32 * norm))
                )
                self.point("exposure", r, Q(7, 5), "budget")
                self.assertTrue(project.summary(r[0])["passed"])

    def test_same_realized_fields_different_probe(self):
        # A binary product rounds up at this exact decimal time endpoint.
        self.assertGreater(0.1 * 0.2, 0.02)
        a = params(duration=0.1, stiffness=0.2, nu=0.02)
        b = a | {"reinforcement": "unit"}
        full, short = results(a), results(b)
        self.assertEqual(len(project.summary(short[0])["missed"]), 1)
        self.assertFalse(short[0]["arc"]["within_horizon"])
        self.assertTrue(full[0]["arc"]["within_horizon"])
        self.assertEqual(full[1]["budget"], short[1]["budget"])
        self.assertEqual(full[1]["printed"], short[1]["printed"])
        self.assertEqual(full[0]["curves"], short[0]["curves"])
        self.assertNotEqual(
            full[1]["state"]["transverse_stiffness"],
            short[1]["state"]["transverse_stiffness"],
        )
        for _, t in frames(a):
            f, g = samples(a, t, False), samples(b, t, False)
            for key in f:
                np.testing.assert_array_equal(f[key], g[key])
            self.assertGreaterEqual(f["solid"].min(), 0)
        self.assertTrue((samples(a, 0.1, True)["solid"] == 0).all())

    def test_design_is_uniform_in_jump_and_fraction(self):
        outputs = []
        for n, f, length in ((1.000001, 0.001, 100), (2, 0.2, 1), (1000, 0.999, 0.01)):
            r = results(params(shock_mach=n, fraction=f, length=length))
            outputs.append(
                {k: v for k, v in r[1]["state"].items() if k.startswith("certified_")}
            )
            self.point("exposure", r, Q(8, 5), "budget")
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[1], outputs[2])

    def test_lean_examples_and_receipt(self):
        for name, state in (("Limited", "unit"), ("Certified", "certified")):
            p = params(reinforcement=state)
            r, e = results(p)
            expected = (FORMAL / f"ImpactAppMaterial{name}.lean").read_bytes()
            self.assertEqual(certificate(r["arc"], e), expected)
            self.assertIn(b"theorem matches_output", expected)
            self.assertIn(b"by decide +kernel", expected)
            self.assertIn(b"theorem report : Certification legal output", expected)

        root = Path(self.enterContext(TemporaryDirectory())) / "arc"
        project.create(root, "arc", params(resolution=16))
        project.execute(root, lambda *_: None)
        self.assertTrue(project.verify(root)["passed"])
        proof = root / "arc-material.lean"
        text = proof.read_bytes()
        self.assertEqual(
            text, (FORMAL / "ImpactAppMaterialCertified.lean").read_bytes()
        )
        altered = text.replace(b"107/50", b"106/50")
        self.assertNotEqual(text, altered)
        proof.write_bytes(altered)
        with self.assertRaisesRegex(ValueError, "結果ファイル"):
            project.verify(root)
        receipt = project.load(root / "receipt.json")
        receipt["files"][proof.name] = project.digest(proof)
        project.store(root / "receipt.json", receipt)
        with self.assertRaisesRegex(ValueError, "再計算"):
            project.verify(root)
