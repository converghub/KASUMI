"""Check the caloric archive from solver input through saved proof text."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from io import BytesIO
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from threading import Thread
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener
from zipfile import ZipFile

import local_server
from solvers import thermo_archive as ta
from solvers.thermo_case import COLUMNS, parse, strict_json
from solvers.thermo_report import quantize
from solvers.thermo_surd import Surd, rate_bracket

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
SENSOR = (EXAMPLES / "thermo-sensor.csv").read_text()
KNOWN = (EXAMPLES / "thermo-known.csv").read_text()


def request(name="sensor", t="1", temperature="0", **kwargs):
    return {
        "table": (EXAMPLES / f"thermo-{name}.csv").read_text(),
        "t": t,
        "temperature": temperature,
        **kwargs,
    }


def pretty(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


class CaseTests(unittest.TestCase):
    def test_canonical_inputs(self):
        c = parse(request())
        self.assertEqual(c.query, (1, 0))
        self.assertEqual(c.mass_squared, Q(3, 8))
        source = (
            "\ufeff"
            + ",".join(COLUMNS)
            + '\r\n"1.7e1",0,0,10/10,1\r\n1.0,9.,64,7,7\r\n'
        )
        self.assertEqual(c, parse(request(table=source)))
        self.assertEqual(parse({"table": c.csv(), **c.options()}), c)
        self.assertEqual(parse(request(table=KNOWN)).measured, 2)
        rotated = KNOWN.splitlines()
        rotated = "\n".join([rotated[0], rotated[3], rotated[1], rotated[2]])
        r, _ = ta.analyze(request(table=rotated, left=2, right=3))
        self.assertEqual(r["measured"], 1)
        self.assertEqual(r["heat"]["low"]["exact"], "32")

    def test_no_coercion_or_extra_fields(self):
        for k, values in [
            ("t", [None, 0, False, "0", "-1", "2", "1/0", "1e999999"]),
            (
                "pressure",
                [Q(1), "-1", "nan", "5⁄2", "+--2", "١", "1_000", "0x1", "1e25"],
            ),
            ("digits", [True, None, "1", 1.0, {}, -1, 25]),
            ("left", [True, 1.0, "1", [], 0, 3, 2]),
            ("right", ["2", 1, -2, 0]),
            (
                "table",
                [
                    None,
                    False,
                    123,
                    "a\ud800",
                    SENSOR + "\n",
                    "",
                    SENSOR.strip()[:6],
                    SENSOR + "1,2,3,4",
                    SENSOR + "1,0,32,4,1,3",
                    SENSOR + "4,0,12,0,1",
                    SENSOR + '\n"1,2,3,4,5',
                    SENSOR + "1,9,64,7,7",
                    SENSOR.replace("64", "63"),
                    SENSOR.replace("64", "6+4"),
                    SENSOR + "8,3,#eval,2,3",
                    SENSOR + "0" * ta.CASE_BYTES,
                    SENSOR + "2,0,1,1,1\n" * 255,
                ],
            ),
        ]:
            for v in values:
                with (
                    self.subTest(field=k, value=str(v)[:35]),
                    self.assertRaises(ValueError),
                ):
                    parse(request() | {k: v})
        for o in (
            None,
            {},
            [request()],
            request(test=1),
            request(filename="input.csv"),
        ):
            with self.assertRaises(ValueError):
                parse(o)
        for raw in (
            b'{"t":"1","t":"2"}',
            b"NaN",
            b"Infinity",
            b"\x80",
            b"1.5",
            b"1e1999",
            b"[" * 2000,
        ):
            with self.assertRaises(ValueError):
                strict_json(raw)

    def test_denominator_limit(self):
        table = SENSOR + "".join(f"{i},0,1/{i},3,2\n" for i in range(2, 242))
        with self.assertRaisesRegex(ValueError, "256ビット"):
            parse(request(table=table))

    def test_nearly_equal_is_not_an_exact_hugoniot(self):
        table = SENSOR.replace("64", "64.000000000000000001")
        with self.assertRaisesRegex(ValueError, "エネルギー保存式"):
            parse(request(table=table))

    def test_exact_strings(self):
        r, files = ta.analyze(request("double", temperature="3"))
        self.assertEqual(r["heat"]["low"]["exact"], "81/2 − 3 · √2")
        self.assertEqual(r["heat"]["high"]["exact"], "781/20 + 1/4 · √185")
        self.assertEqual(r["heat"]["low"]["down"], "36.25735931288")
        self.assertEqual(r["heat"]["high"]["up"], "42.450367627184")
        self.assertIn(b"by decide +kernel", files["Proof.lean"])
        self.assertIn(b"theorem gridRate", files["Proof.lean"])
        self.assertEqual(
            ta.archive(files),
            ta.archive(ta.analyze(request("double", temperature="3"))[1]),
        )
        with ZipFile(BytesIO(ta.archive(files))) as f:
            self.assertEqual({n: f.read(n) for n in f.namelist()}, files)

    def test_rate_brackets(self):
        rng = Random(120)
        for k in range(320):
            x = Surd(
                Q(rng.randrange(-999, 998), 7),
                Q(rng.randrange(-28, 30), 11),
                rng.randrange(101),
            )
            z = Q(rng.randrange(320), rng.randrange(1, 125))
            n = rng.randrange(27)
            a, b = rate_bracket(x, z, n)
            self.assertIn((b - a) * 10**n, [0, 1])
            if x < 0:
                x, a, b = -x, -b, -a
            self.assertGreaterEqual(a, 0)
            if a == b:
                self.assertEqual(a * a, x * x * z)
            else:
                self.assertLess(a * a, x * x * z)
                self.assertGreater(b * b, x * x * z)
        for k in (0, 2, 12, 24):
            self.assertEqual(rate_bracket(Surd(0, -4, 2), Q(2), k), (-8, -8))

    def test_all_grid_optima(self):
        for x in range(-7, 10):
            for y in range(x, 11):
                limits = {"low": {"down": str(x)}, "high": {"up": str(y)}}
                z = quantize(limits, 0)
                r, i, j = int(z["radius"]), int(z["first"]), int(z["last"])
                risk = {t: max(y - t, t - x) for t in range(-8, 12)}
                self.assertEqual(r, min(risk.values()))
                self.assertEqual(
                    set(range(i, j + 1)), {t for t, d in risk.items() if d == r}
                )


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = Path(self.enterContext(TemporaryDirectory()))

    def cli(self, code, *args):
        process = subprocess.run(
            [sys.executable, "-B", "-W", "error", "cae.py", *args],
            cwd=ROOT,
            check=False,
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(process.returncode, code, process.stderr)
        self.assertNotIn("Traceback", process.stderr)
        if code != 2:
            return json.loads(process.stdout)

    def test_cli(self):
        d = self.temp / "example"
        spec = ("thermo", "--table", EXAMPLES / "thermo-lens.csv", "--out", d)
        r = self.cli(0, *spec, "--t", "1")
        self.assertEqual(r["heat"]["gridMid"], "31.5")
        self.cli(2, *spec)
        self.assertEqual(self.cli(0, "verify-thermo", d), r)
        invalid = self.temp / "impossible"
        r = self.cli(
            1,
            "thermo",
            "--table",
            EXAMPLES / "thermo-sensor.csv",
            "--out",
            invalid,
            "--t",
            "1",
            "--temperature",
            "4",
        )
        self.assertEqual(r["status"], "inconsistent")
        self.assertIsNone(r["heat"])
        self.assertEqual(self.cli(0, "verify-thermo", invalid), r)
        bad = self.temp / "bad"
        self.cli(
            2,
            "thermo",
            "--table",
            EXAMPLES / "thermo-sensor.csv",
            "--out",
            bad,
            "--t",
            "0",
        )
        self.assertFalse(bad.exists())

    def test_replay_without_optimization(self):
        for i, (req, state) in enumerate(
            [
                (request("sensor", temperature="3"), "open"),
                (request("double", temperature="3"), "open"),
                (request("known", temperature="1"), "inconsistent"),
                (request("known", t=""), "measured"),
                (request("planes", t=""), "open"),
                (request(t="", temperature="16/3"), "inconsistent"),
                (request("lens"), "open"),
                (request(temperature="4"), "inconsistent"),
            ]
        ):
            folder = self.temp / str(i)
            r, files = ta.analyze(req)
            self.assertEqual(r["status"], state)
            ta.save(folder, files)
            with (
                patch("solvers.thermo_bounds._upper", side_effect=AssertionError),
                patch("solvers.thermo_capped._pivot", side_effect=AssertionError),
            ):
                self.assertEqual(ta.verify(folder), r)
            for name, raw in files.items():
                (folder / name).write_bytes(raw + b"\n")
                with self.assertRaises(ValueError):
                    ta.verify(folder)
                (folder / name).write_bytes(raw)
            (folder / "junk").write_bytes(b"")
            with self.assertRaises(ValueError):
                ta.verify(folder)

    def test_tampering(self):
        _, files = ta.analyze(request("double", temperature="3"))
        d = self.temp / "data"
        ta.save(d, files)
        for key, value in [
            ("energy", ["0", "0", "0"]),
            ("pressure", ["1", "1", "1"]),
            ("weights", []),
            ("weights", [[True, ["1", "0", "0"]]]),
            ("temperature", ["1e999999", "0", "0"]),
        ]:
            proof = json.loads(files["certificate.json"])
            proof["lower"][key] = value
            (d / "certificate.json").write_bytes(pretty(proof))
            with self.assertRaises(ValueError):
                ta.verify(d)
        (d / "certificate.json").write_bytes(files["certificate.json"])
        source = d / "Proof.lean"
        source.write_bytes(source.read_bytes() + b"\n#eval IO.println 4\n")
        with self.assertRaisesRegex(ValueError, "Proof"):
            ta.verify(d)
        source.unlink()
        copy = self.temp / "copy"
        copy.write_bytes(files["Proof.lean"])
        source.symlink_to(copy)
        with self.assertRaises(ValueError):
            ta.verify(d)

    def test_loopback(self):
        s = local_server.application(self.temp)
        self.addCleanup(s.server_close)
        self.addCleanup(s.jobs.close)
        th = Thread(target=s.serve_forever, kwargs={"poll_interval": 0.025})
        th.start()
        self.addCleanup(th.join, 10)
        self.addCleanup(s.shutdown)
        url = "http://" + s.address + s.prefix
        opener = build_opener(ProxyHandler({}))

        def read(path, raw=None, headers=None):
            h = {"X-Kasumi": "1"} if headers is None else headers
            with opener.open(
                Request(url + path, data=raw, headers=h), timeout=30
            ) as response:
                return response.read()

        self.assertEqual(json.loads(read("thermo/examples"))["sensor"], SENSOR)
        body = pretty(request(temperature="3"))
        for raw, headers, status in [
            (body, {}, 403),
            (body, {"X-Kasumi": "1", "Origin": "http://example.invalid"}, 403),
            (b'{"t":"1","t":0}', None, 400),
            (b" ", None, 400),
            (b"x" * 200000, None, 400),
        ]:
            with self.assertRaises(HTTPError) as e:
                read("thermo", raw, headers)
            self.assertEqual(e.exception.code, status)
            e.exception.close()
        record = json.loads(read("thermo", body))
        self.assertEqual(record["result"]["status"], "open")
        with ZipFile(BytesIO(read(record["download"]))) as z:
            self.assertEqual(json.loads(z.read("result.json")), record["result"])
            self.assertIn(b"gridHeat", z.read("Proof.lean"))
        for _ in range(8):
            read("thermo", body)
        with self.assertRaises(HTTPError) as e:
            read(record["download"])
        self.assertEqual(e.exception.code, 404)
        e.exception.close()
