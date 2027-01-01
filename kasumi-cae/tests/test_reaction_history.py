"""Receiver recording, exact certificate replay and malformed input guards."""

import gzip
import json
import shutil
import struct
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

from solvers.reaction_history import Recorder, verify
from solvers.receiver import Stepper, study


class ReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._temp = TemporaryDirectory()
        cls.addClassCleanup(cls._temp.cleanup)
        cls.sample = Path(cls._temp.name)
        params = Path(__file__).resolve().parents[1] / "examples/receiver/case.json"
        cls.case = json.loads(params.read_text(encoding="utf-8"))
        cls.case["parameters"].update(grid=8, steps=8)
        witness = {}
        with Recorder(cls.sample / "trajectory.gz") as stream:
            doc, _, _ = study(cls.case["parameters"], 1, 8, True, witness, stream)
        doc["trajectory_sha256"] = stream.hexdigest()
        cls.witness = witness
        (cls.sample / "summary.json").write_text(json.dumps(doc), encoding="utf-8")
        np.savez_compressed(cls.sample / "witness.npz", **witness)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.result = self.root / "result"
        shutil.copytree(self.sample, self.result)
        self.log = self.result / "trajectory.gz"
        self.summary = self.result / "summary.json"
        self.doc = json.loads(self.summary.read_text(encoding="utf-8"))

    def save(self):
        self.summary.write_text(json.dumps(self.doc), encoding="utf-8")

    def test_without_solver(self):
        with patch.object(Stepper, "solve", side_effect=AssertionError):
            report = verify(self.result)
        self.assertEqual(report["steps"], 8)
        self.assertEqual(report["common_start"], self.doc["common_start"])
        for key in ("budget", "restart_bounds"):
            self.assertEqual(report[key], self.doc["primary"][key])
        self.assertEqual(
            report["trajectory_sha256"],
            sha256(gzip.decompress(self.log.read_bytes())).hexdigest(),
        )

    def test_without_comparison(self):
        for key in ("comparisons", "common_start"):
            del self.doc[key]
        self.save()
        with self.assertRaisesRegex(ValueError, "comparison records"):
            verify(self.result)
        (self.result / "witness.npz").unlink()
        self.assertNotIn("common_start", verify(self.result))

    def test_stream_shape_and_bytes(self):
        a = np.array([-3, 7], dtype=np.int64)
        b = np.array([0.25], dtype=np.float64)
        paths = [self.root / name for name in ("a.gz", "b.gz")]
        for path in paths:
            with Recorder(path) as rec:
                rec(a, b)
                with self.assertRaises(ValueError):
                    rec(a[:1], b)
        self.assertEqual(paths[0].read_bytes(), paths[1].read_bytes())
        self.assertEqual(
            gzip.decompress(paths[0].read_bytes()),
            struct.pack("<8sIIqqd", b"KSMIRX01", 2, 1, -3, 7, 0.25),
        )

    def test_invalid_records(self):
        raw = gzip.decompress(self.log.read_bytes())
        pos = 16 + 8 * self.doc["primary"]["faces"]
        for label, value in (
            ("header", b"?" + raw[1:]),
            ("truncated", raw[:-8]),
            ("extra", raw + b"0"),
            ("fixed-point", raw[:16] + struct.pack("<q", -(1 << 63)) + raw[24:]),
            ("heating", raw[:pos] + struct.pack("<d", float("nan")) + raw[pos + 8 :]),
            ("heating", raw[:pos] + struct.pack("<d", -1.0) + raw[pos + 8 :]),
        ):
            with self.subTest(label=label):
                self.log.write_bytes(gzip.compress(value))
                with self.assertRaisesRegex(ValueError, label):
                    verify(self.result)

    def test_single_bit_with_updated_digest(self):
        raw = bytearray(gzip.decompress(self.log.read_bytes()))
        stride = 8 * (self.doc["primary"]["faces"] + self.doc["primary"]["cells"])
        raw[16 + 7 * stride] ^= 1
        self.log.write_bytes(gzip.compress(raw))
        with self.assertRaisesRegex(ValueError, "trajectory digest"):
            verify(self.result)
        self.doc["trajectory_sha256"] = sha256(raw).hexdigest()
        self.save()
        with self.assertRaisesRegex(ValueError, "restart_bounds"):
            verify(self.result)

    def test_decimal(self):
        bound = str(self.doc["primary"]["budget"]["energy_upper"])
        narrower = bound[:-1] + str(int(bound[-1]) - 1) + "999999999999999"
        self.assertEqual(float(narrower), float(bound))
        self.summary.write_text(
            json.dumps(self.doc).replace(bound, narrower), encoding="utf-8"
        )
        with self.assertRaisesRegex(ValueError, "summary decimal"):
            verify(self.result)

    def test_summary(self):
        self.doc["primary"]["budget"]["energy_upper"] += 1e-16
        self.save()
        with self.assertRaisesRegex(ValueError, "budget"):
            verify(self.result)
        self.doc["primary"]["steps"] = 9
        self.save()
        with self.assertRaisesRegex(ValueError, "grid and time"):
            verify(self.result)
        self.doc["parameters"]["grid"] = 10**6
        self.save()
        with self.assertRaises(ValueError):
            verify(self.result)

    def test_witness(self):
        for key in ("x", "v", "thermal", "w", "w0"):
            with self.subTest(key=key):
                changed = self.witness[key].copy()
                changed[0] += 1
                np.savez_compressed(
                    self.result / "witness.npz", **(self.witness | {key: changed})
                )
                with self.assertRaisesRegex(ValueError, "mismatch"):
                    verify(self.result)
        np.savez_compressed(
            self.result / "witness.npz", **(self.witness | {"x": np.zeros(1)})
        )
        with self.assertRaisesRegex(ValueError, "witness dimensions"):
            verify(self.result)

    def test_case(self):
        path = self.root / "case.json"
        path.write_text(json.dumps(self.case), encoding="utf-8")
        self.assertEqual(verify(self.result, self.root), verify(self.result))
        source = self.case | {"parameters": self.case["parameters"] | {"steps": 12}}
        path.write_text(json.dumps(source), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "case parameters"):
            verify(self.result, self.root)
        self.doc["parameters"]["shape"] = "solid"
        self.save()
        with self.assertRaisesRegex(ValueError, "CAD"):
            verify(self.result)
