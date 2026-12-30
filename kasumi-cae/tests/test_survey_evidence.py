"""Case generation, evidence replay and input domains for survey proofs."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import project
from solvers.arc_report import results
from solvers.arc_survey_lean import survey_certificate
from solvers.impact_interval import I
from solvers.survey_grid import paired_power, power

FORMAL = Path(__file__).resolve().parents[2] / "research" / "proofs" / "formal"


class Evidence(unittest.TestCase):
    def test_power_domain(self):
        for n in (-1, -2, 0.5, True):
            with self.assertRaises(ValueError):
                power(I(1), n)
            with self.assertRaises(ValueError):
                paired_power(I(1), I(1), n)

    def test_decoders(self):
        for i, label in ((5, "Cancellation"), (6, "Long")):
            p = project.checked("arc", project.select("arc", i))
            public, exact = results(p)
            emitted = survey_certificate(public["arc"], exact)
            self.assertEqual(
                emitted, (FORMAL / f"ImpactSurvey{label}.lean").read_bytes()
            )
            self.assertIn(b"theorem report : Certification legal archive", emitted)
            self.assertIn(b"Faithful", emitted)
            # The data serializer parses the exact bytes on the CSV path.
            tables = public["arc"]["survey"]["tables"]
            rows = tables["mixed"].splitlines()
            fields = rows[3].split(",")
            fields[4] = str(int(fields[4]) + 1)
            rows[3] = ",".join(fields)
            tables["mixed"] = "\n".join(rows) + "\n"
            with self.assertRaisesRegex(ValueError, "反復回数"):
                survey_certificate(public["arc"], exact)

    def test_recompute(self):
        root = Path(self.enterContext(TemporaryDirectory())) / "run"
        project.create(root, "arc", project.select("arc", 5) | {"resolution": 16})
        project.execute(root, lambda *_: None)
        project.verify(root)
        proof = root / "arc-survey.lean"
        data = proof.read_bytes()
        self.assertEqual(data, (FORMAL / "ImpactSurveyCancellation.lean").read_bytes())
        changed = data.replace(b"retained := true", b"retained := false")
        self.assertNotEqual(data, changed)
        proof.write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "結果ファイル"):
            project.verify(root)
        receipt = project.load(root / "receipt.json")
        receipt["files"][proof.name] = project.digest(proof)
        project.store(root / "receipt.json", receipt)
        with self.assertRaisesRegex(ValueError, "再計算"):
            project.verify(root)
