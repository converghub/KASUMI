"""Archive and command-line regression cases for the normal-shock estimator."""

import io
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener
from zipfile import ZipFile

import local_server
from solvers import cubic_archive as ca

CONFIG = {
    "gamma": "1.4",
    "rho": "1",
    "drop": "1",
    "mach": None,
    "heat": "0.3",
    "terms": 32,
}
ROOT = Path(__file__).resolve().parents[1]


class CubicRecords(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_roundtrip(self):
        for i, case in enumerate(
            [
                CONFIG,
                CONFIG | {"heat": None},
                CONFIG | {"mach": "2"},
                CONFIG | {"gamma": "2", "mach": "4", "heat": "2/3"},
                CONFIG | {"gamma": "2", "mach": "4", "heat": "0." + "6" * 36},
                CONFIG | {"gamma": "3", "mach": "2", "heat": "52/75"},
                CONFIG | {"gamma": "3", "heat": "1"},
            ]
        ):
            result, files = ca.analyze(case)
            self.assertEqual(json.loads(files["result.json"]), result)
            self.assertIn(b"theorem verified", files["Proof.lean"])
            self.assertIn(b"by decide +kernel", files["Proof.lean"])
            folder = self.root / str(i)
            ca.save(folder, files)
            self.assertEqual(result, ca.verify(folder))
            self.assertEqual(files, ca.analyze(result["input"])[1])
            with self.assertRaises(FileExistsError):
                ca.save(folder, files)

    def test_edits(self):
        _, files = ca.analyze(CONFIG)
        folder = self.root / "trial"
        ca.save(folder, files)
        for filename, data in files.items():
            target = folder / filename
            target.write_bytes(data + b" ")
            with self.assertRaises(ValueError):
                ca.verify(folder)
            target.unlink()
            copy = self.root / filename
            copy.write_bytes(data)
            target.symlink_to(copy)
            with self.assertRaises(ValueError):
                ca.verify(folder)
            target.unlink()
            target.write_bytes(data)
        (folder / "extra").touch()
        with self.assertRaises(ValueError):
            ca.verify(folder)

    def test_invalid_fields(self):
        for fields in [
            {"extra": 0},
            {"heat": "1/0"},
            {"gamma": 1.4},
            {"mach": False},
            {"terms": True},
            {"terms": 257},
            {"rho": "1/7\nend"},
            {"drop": "1e700"},
        ]:
            with self.assertRaises(ValueError):
                ca.analyze(CONFIG | fields)
        with self.assertRaises(ValueError):
            ca.analyze({})

    def test_cli(self):
        def run(code, *args):
            p = subprocess.run(
                [sys.executable, "-B", "-W", "error", "cae.py", *args],
                cwd=ROOT,
                check=False,
                env=os.environ | {"PYTHONINTMAXSTRDIGITS": "640"},
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(p.returncode, code, p.stderr)
            return p.stdout

        folder = str(self.root / "demo")
        args = [
            "flux",
            "--out",
            folder,
            "--gamma",
            "3",
            "--rho",
            "1",
            "--drop",
            "1",
            "--heat",
            "1",
        ]
        first = run(1, *args)
        self.assertEqual(json.loads(first)["compatibility"], "excluded")
        self.assertEqual(run(0, "verify-flux", folder), first)
        run(2, *args)
        run(2, *args, "--mach", "1")
        self.assertEqual(run(0, "verify-flux", folder), first)

    def test_loopback(self):
        s = local_server.application(self.root)
        self.addCleanup(s.server_close)
        self.addCleanup(s.jobs.close)
        t = Thread(target=s.serve_forever, kwargs={"poll_interval": 0.02})
        t.start()
        self.addCleanup(t.join, 10)
        self.addCleanup(s.shutdown)
        base = "http://" + s.address + s.prefix
        opener = build_opener(ProxyHandler({}))

        def read(path, body=None):
            req = Request(base + path, data=body, headers={"X-Kasumi": "1"})
            with opener.open(req, timeout=20) as r:
                return r.read()

        raw = json.dumps(CONFIG).encode()
        record = json.loads(read("flux", raw))
        self.assertEqual(record["result"], ca.analyze(CONFIG)[0])
        with ZipFile(io.BytesIO(read(record["download"]))) as z:
            self.assertEqual(
                {name: z.read(name) for name in z.namelist()}, ca.analyze(CONFIG)[1]
            )
        for path, body, code in [
            ("flux", raw[:-1] + b',"heat":"1"}', 400),
            ("flux", b"x" * (ca.CASE_BYTES + 1), 400),
            (record["download"].replace("flux/", "thermo/"), None, 404),
        ]:
            with self.assertRaises(HTTPError) as h:
                read(path, body)
            self.assertEqual(h.exception.code, code)
            h.exception.close()
        for _ in range(8):
            read("flux", raw)
        with self.assertRaises(HTTPError) as h:
            read(record["download"])
        self.assertEqual(h.exception.code, 404)
        h.exception.close()
