"""Exercise real saved calculations through the CLI and the desktop HTTP protocol."""

import csv
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from hashlib import sha256
from http.client import HTTPConnection
from io import BytesIO
from math import inf, nextafter
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener
from zipfile import ZipFile

import numpy as np

import local_server
import project as pr

PROFILE = b"x,y\n-2,0\n0,-1\n3,0\n0,1\n-2,0\n"


def unpack(packet):
    line, values = packet.split(b"\n", 1)
    return json.loads(line), np.frombuffer(values, dtype="<f4")


class Project(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))

    def cli(self, status, *args):
        proc = subprocess.run(
            [sys.executable, "-W", "error", "cae.py", *args],
            cwd=pr.ROOT,
            check=False,
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, status, proc.stderr)
        if status == 2:
            self.assertNotIn("Traceback", proc.stderr)
            return
        return json.loads(proc.stdout)

    def test_models(self):
        models = self.cli(0, "models")
        self.assertEqual(
            set(models),
            {"aero", "pipe", "thermal", "water", "shock", "impact", "arc", "coupled"},
        )
        for key, spec in models.items():
            for i, preset in enumerate(spec["presets"]):
                with self.subTest(model=key, preset=i):
                    params = pr.select(key, i)
                    defaults = {row[0]: row[3] for row in spec["parameters"]}
                    self.assertEqual(
                        pr.checked(key, params), defaults | preset["values"]
                    )
            with self.assertRaises(ValueError):
                pr.select(key, len(spec["presets"]))
            grid = spec["refine"]
            params = pr.select(key)
            variant = dict(params)
            del variant[grid]
            for bad in [variant, params | {"other": 0}] + [
                params | {grid: v}
                for v in (True, 0.25 + params[grid], "5", float("nan"), float("inf"))
            ]:
                with (
                    self.subTest(model=key, bad=bad.get(grid)),
                    self.assertRaises(ValueError),
                ):
                    pr.checked(key, bad)
        for model, overrides in [
            ("pipe", {"shape": "round", "linear": "direct"}),
            ("aero", {"shape": "channel"}),
            ("thermal", {"shape": "duct", "heating": "body"}),
            ("shock", {"case": "vortex", "nx": 321}),
            ("water", {"px": 5, "length": 4}),
        ]:
            with self.subTest(model=model), self.assertRaises(ValueError):
                pr.checked(model, pr.select(model) | overrides)

    def test_invalid_settings_do_not_create_cases(self):
        dest = self.root / "unused"
        for flags in [
            ("--set", "levels=1.25"),
            ("--set", "speed=nan"),
            ("--set", "speed=0"),
            ("--set", "unavailable=1"),
            ("--set", "shape=profile"),
            ("--label", "line\nbreak"),
            ("--preset", "-1"),
        ]:
            with self.subTest(args=flags):
                self.cli(2, "run", "aero", *flags, "--out", dest)
                self.assertFalse(dest.exists())

    def test_geometry_identity(self):
        p = pr.select("aero", 4)
        folder = self.root / "shape"
        doc = pr.create(folder, "aero", p, suffix=".CSV", payload=PROFILE)
        self.assertEqual(doc["geometry"], "model.csv")
        self.assertEqual(pr.read_geometry(folder, doc), (".csv", PROFILE))
        builtin = self.root / "builtin"
        self.cli(
            0,
            "run",
            "--case",
            folder,
            "--set",
            "shape=circle",
            "--set",
            "resolution=5",
            "--out",
            builtin,
        )
        self.assertIsNone(pr.load(builtin / "case.json")["geometry"])
        self.assertFalse((builtin / "model.csv").exists())
        (folder / "model.csv").write_bytes(PROFILE.replace(b"3,", b"4,"))
        with self.assertRaises(ValueError):
            pr.read_geometry(folder, doc)
        other = self.root / "new"
        self.cli(2, "run", "--case", folder, "--out", other)
        self.assertFalse(other.exists())
        for suffix, content in [
            (".stl", PROFILE),
            (".csv", b""),
            (".csv", b"0" * (128 * 1024 + 1)),
        ]:
            with self.assertRaises(ValueError):
                pr.geometry(p, suffix, content)

    def test_other_workspaces(self):
        for key, number, flags, graph in [
            ("pipe", 1, ["resolution=4"], True),
            ("thermal", 3, ["resolution=8"], True),
            ("shock", 0, ["nx=128"], False),
            ("water", 1, ["mesh=1", "frames=3"], False),
        ]:
            with self.subTest(model=key):
                path = self.root / key
                args = [arg for flag in flags for arg in ("--set", flag)]
                result = self.cli(
                    0, "run", key, "--preset", str(number), *args, "--out", path
                )
                self.assertEqual(result["primary"][0], pr.SPECS[key]["primary"])
                status = self.cli(0, "verify", path)
                self.assertEqual(status["graph"], graph)
                self.assertTrue(status["passed"])
                if key == "water":
                    report = pr.load(path / "report.json")
                    self.assertEqual(len(report["frames"]), 3)
                    files = pr.load(path / "receipt.json")["files"]
                    for frame, _ in report["frames"]:
                        self.assertIn(frame, files)

    def test_receipt_and_replay(self):
        path = self.root / "円柱 01"
        result = self.cli(
            0,
            "run",
            "aero",
            "--label",
            "円柱",
            "--set",
            "resolution=5",
            "--set",
            "levels=1",
            "--out",
            path,
        )
        report = pr.load(path / "report.json")
        self.assertEqual(result["primary"], report["primary"])
        self.assertEqual(result["primary"][0], "cd")
        self.check_cylinder_readings(path, report)
        self.assertTrue(result["passed"])
        receipt = pr.load(path / "receipt.json")
        self.assertTrue(
            {
                "case.json",
                "checks.csv",
                "projection.npz",
                "projection.json",
                "moments.json",
                "fields.npz",
                "flow.vtu",
                "report.json",
            }.issubset(receipt["files"])
        )
        self.assertNotIn("progress.json", receipt["files"])
        for name, digest in receipt["files"].items():
            self.assertEqual(digest, sha256((path / name).read_bytes()).hexdigest())
        status = self.cli(0, "verify", path)
        self.assertTrue(status["passed"] and status["graph"] and status["same_sources"])
        self.assertEqual(status["files"], len(receipt["files"]))
        self.cli(2, "run", "aero", "--out", path)
        self.assertEqual(pr.load(path / "receipt.json"), receipt)
        metrics = path / "metrics.csv"
        old = metrics.read_bytes()
        metrics.unlink()
        self.cli(2, "verify", path)
        metrics.write_bytes(old + b"changed")
        self.cli(2, "verify", path)
        metrics.write_bytes(old)

        # Removing one refinement level misses the DFG lift criterion.
        # Exit 1 is still a saved simulation with a verifiable discrete result.
        coarse = self.root / "coarse"
        run = self.cli(1, "run", "--case", path, "--set", "levels=0", "--out", coarse)
        self.assertFalse(run["passed"])
        self.assertEqual(pr.load(coarse / "case.json")["label"], "円柱")
        self.assertEqual(pr.load(coarse / "progress.json")["state"], "done")
        saved = self.cli(1, "verify", coarse)
        with (coarse / "checks.csv").open(encoding="utf-8-sig", newline="") as f:
            checks = list(csv.DictReader(f))
        misses = [c["name"] for c in checks if c["passed"] == "False"]
        self.assertTrue(any("DFG" in title for title in misses))
        self.assertEqual(misses, run["missed"])
        self.assertEqual(misses, saved["missed"])
        self.assertTrue(saved["graph"])
        self.check_bounds(coarse)

    def check_cylinder_readings(self, folder, report):
        # Check the exported SI and dimensionless numbers independently of the
        # graph verifier. A tighter decimal rendering must not round inward.
        with (folder / "metrics.csv").open(encoding="utf-8-sig", newline="") as f:
            rows = list(csv.DictReader(f))
        values = {m[0]: m[-1] for m in report["metrics"]}
        self.assertEqual(values, {r["id"]: float(r["value"]) for r in rows})
        params = pr.load(folder / "case.json")["parameters"]
        factor = (
            Fraction(params["rho"])
            * Fraction(params["speed"]) ** 2
            * Fraction(params["height"])
        )
        bounds = report["certificate"]
        self.assertEqual(values["p2_input"], bounds["p2_max_input"][1])
        self.assertEqual(values["p2_actual"], bounds["p2_max_cell"][1])
        self.assertGreaterEqual(
            Fraction(values["projection_bound"]) ** 2,
            Fraction(bounds["error_squared"][1]),
        )
        self.assertLessEqual(
            Fraction(values["energy_lo"]) * 2, Fraction(bounds["twice_kinetic"][0])
        )
        self.assertGreaterEqual(
            Fraction(values["energy_hi"]) * 2, Fraction(bounds["twice_kinetic"][1])
        )
        self.assertEqual(set(report["recovered"]), {"x", "y"})
        for axis, item in report["recovered"].items():
            self.assertEqual(values["ideal_rt_" + axis].hex(), item["ideal_hex"])
            for endpoint in item["interval"]:
                self.assertEqual(float(Fraction(endpoint)).hex(), item["ideal_hex"])
            for stage in ("", "lift_", "p2_"):
                key = stage + "force_" + axis
                exact = max(abs(Fraction(v)) for v in bounds[key]) * factor
                self.assertGreaterEqual(Fraction(values[key]), exact)
                self.assertLess(Fraction(nextafter(values[key], -inf)), exact)

    def check_bounds(self, folder):
        # Emulate a bad display conversion in memory. The files match their
        # receipt, so detection here must come from the integer replay.
        load = pr.load
        for key in [
            "force_x",
            "lift_force_x",
            "p2_force_x",
            "p2_max_input",
            "p2_max_cell",
            "ideal_rt_x",
            "recovered",
            "metric.force_x",
            "metric.lift_force_y",
            "metric.p2_force_y",
            "metric.energy_lo",
            "metric.energy_hi",
            "metric.projection_bound",
            "metric.p2_actual",
            "metric.p2_input",
            "nearest",
        ]:

            def wrong_display(path, key=key):
                data = load(path)
                if Path(path).name == "report.json":
                    if key == "nearest":
                        data["recovered"]["x"][key]["count"] += 1
                    elif key == "recovered":
                        data[key]["x"]["ideal_hex"] = None
                    elif key == "ideal_rt_x" or key.startswith("metric."):
                        name = key.removeprefix("metric.")
                        next(row for row in data["metrics"] if row[0] == name)[3] += 1
                    else:
                        data["certificate"][key][1] += 1
                return data

            with (
                self.subTest(key=key),
                patch.object(pr, "load", wrong_display),
                self.assertRaises(ValueError),
            ):
                pr.verify(folder)

    def test_arc_slices_on_either_side_of_jump(self):
        from solvers.arc_fields import FIELDS, frames, samples

        p = pr.select("arc")
        meta = {"arc": {}, "fields": FIELDS, "dim": 3}
        with np.errstate(all="raise"):
            for t in (0, p["duration"]):
                arrays = samples(p, t, True)
                np.savez(self.root / "fields.npz", **arrays)
                for axis, pos, i in [
                    ("x", 0.5, 1),
                    ("x", 0.51, 2),
                    ("x", 0.21, 0),
                    ("x", 0.7, 2),
                    ("y", 0.61, int(np.flatnonzero(arrays["y"] == 0.0625)[0])),
                    ("z", 0.5, len(arrays["z"]) // 2),
                ]:
                    req = {"field": "material", "axis": axis, "position": str(pos)}
                    line, packet = local_server.picture(self.root, meta, req).split(
                        b"\n", 1
                    )
                    info = json.loads(line)
                    self.assertTrue(info["arc"])
                    self.assertEqual(info["dtype"], "float64")
                    self.assertEqual(info["index"], i)
                    pair = "xyz".replace(axis, "")
                    self.assertEqual(info["axes"], pair)
                    expected = [arrays[b] for b in pair] + [
                        np.take(arrays[name], i, axis="zyx".index(axis)).ravel()
                        for name in ("material", "u" + pair[0], "u" + pair[1])
                    ]
                    np.testing.assert_array_equal(
                        np.frombuffer(packet, dtype="<f8"), np.concatenate(expected)
                    )
            for i in range(4):
                case = pr.select("arc", i)
                for _, t in frames(case):
                    for v in samples(case, t, False).values():
                        self.assertTrue(np.isfinite(v).all())

    def test_movie_slice_axes(self):
        # All axes have different sizes and nonconstant values, so transposition
        # and channel order mistakes in slice extraction are observable.
        grid = {"x": np.arange(5.0), "y": 2 * np.arange(4.0), "z": 3 * np.arange(3.0)}
        scalar = np.arange(60.0).reshape(3, 4, 5)
        scalar[1, 1, 1] = np.nan
        grid.update(p=scalar, ux=scalar + 200, uy=scalar + 400, uz=scalar + 600)
        np.savez(self.root / "frame-001.npz", **grid)
        report = {
            "dim": 3,
            "fields": [["p", "Pressure", "Pa"]],
            "frames": [["frame-001.npz", 0.2]],
        }
        for axis in "xyz":
            q = {
                "field": "p",
                "axis": axis,
                "frame": "0",
                "position": str(1 / (len(grid[axis]) - 1)),
            }
            meta, values = unpack(local_server.picture(self.root, report, q))
            pair = "xyz".replace(axis, "")
            self.assertEqual(meta["axes"], pair)
            self.assertEqual(meta["height"], grid[axis][1])
            self.assertEqual(meta["index"], 1)
            expected = [grid[c] for c in pair] + [
                np.take(grid[k], 1, axis="zyx".index(axis)).ravel()
                for k in ["p", "u" + pair[0], "u" + pair[1]]
            ]
            np.testing.assert_array_equal(
                values, np.concatenate(expected).astype("<f4")
            )

    def test_browser_startup_burst(self):
        # Hold the handler until every linked stylesheet and module has
        # connected. This reproduces a cold page racing the accept loop.
        server = self.enterContext(local_server.application(self.root))
        self.addCleanup(server.jobs.close)
        pending = []
        for key, path in server.static.items():
            if path.suffix not in (".js", ".css"):
                continue
            conn = HTTPConnection(*server.server_address, timeout=3)
            self.addCleanup(conn.close)
            conn.request("GET", server.prefix + key)
            pending.append((conn, path))
        self.assertTrue(pending)
        server.timeout = 3
        for _ in pending:
            server.handle_request()
        for conn, path in pending:
            with conn.getresponse() as response:
                self.assertEqual(response.status, 200)
                self.assertEqual(response.read(), path.read_bytes())

    def test_upload_series_and_export(self):
        server = self.enterContext(local_server.application(self.root))
        self.addCleanup(server.jobs.close)
        thread = Thread(target=server.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        self.addCleanup(thread.join)
        self.addCleanup(server.shutdown)
        base = f"http://{server.address}{server.prefix}"
        opener = build_opener(ProxyHandler({}))

        def request(path, body=None):
            with opener.open(
                Request(base + path, data=body, headers={"X-Kasumi": "1"}), timeout=60
            ) as response:
                content = response.read()
                if response.headers.get_content_type() == "application/json":
                    return json.loads(content)
                return content

        self.assertEqual(set(request("models")), set(pr.SPECS))
        self.assertEqual(request("list"), [])
        job = {
            "model": "aero",
            "parameters": pr.select("aero", 4),
            "label": "菱形",
            "suffix": ".csv",
        }

        def series(steps):
            return request(
                "run", json.dumps(job | {"series": steps}).encode() + b"\n" + PROFILE
            )

        with self.assertRaises(HTTPError) as err:
            series([4, 6, 5])
        with err.exception as response:
            self.assertEqual(response.code, 400)
            self.assertIn("error", json.loads(response.read()))
        self.assertEqual(request("list"), [])

        steps = [4, 5, 6]
        first, second, last = series(steps)
        self.assertTrue(request(last + "/cancel", b""))
        self.assertTrue(request(second + "/cancel", b""))
        deadline = time.monotonic() + 90
        while True:
            jobs = {entry["id"]: entry for entry in request("list")}
            result = jobs[first]
            if result["state"] not in ("running", "queued"):
                break
            self.assertTrue(0 <= result["fraction"] <= 1)
            self.assertLess(time.monotonic(), deadline, result)
            time.sleep(0.07)
        self.assertEqual(result["state"], "done", result)
        self.assertEqual(result["fraction"], 1)
        self.assertEqual(jobs[last]["state"], "cancelled")
        self.assertFalse((self.root / last / "receipt.json").exists())
        batch = result["case"]["study"]["id"]
        for n, job_id in enumerate((first, second, last)):
            case = jobs[job_id]["case"]
            self.assertEqual(case["study"], {"id": batch, "index": n, "steps": steps})
            self.assertEqual(case["parameters"]["resolution"], steps[n])

        folder = self.root / first
        report = request(first + "/result")
        self.assertTrue(report["hasSkin"])
        self.assertEqual(result["primary"], report["primary"])
        self.assertEqual(result["quality"], report["quality"])
        status = request(first + "/verify")
        self.assertTrue(status["graph"])
        self.assertEqual(result["quality"]["missed"], status["missed"])
        meta, packet = unpack(request(first + "/plane?field=speed"))
        self.assertEqual(meta["channels"], ["speed", "ux", "uy"])
        with np.load(folder / "fields.npz", allow_pickle=False) as data:
            self.assertEqual(meta["size"], [len(data["x"]), len(data["y"])])
            expected = np.concatenate(
                [data[k].ravel() for k in ("x", "y", "speed", "ux", "uy")]
            )
            np.testing.assert_array_equal(packet, expected.astype("<f4"))
        meta, packet = unpack(request(first + "/skin"))
        with np.load(folder / "skin.npz", allow_pickle=False) as data:
            self.assertEqual(meta, {k: data[k].size for k in ("edges", "border")})
            expected = np.concatenate([data["edges"].ravel(), data["border"].ravel()])
            np.testing.assert_array_equal(packet, expected.astype("<f4"))

        with ZipFile(BytesIO(request(first + "/bundle"))) as bundle:
            files = json.loads(bundle.read("receipt.json"))["files"]
            self.assertEqual(set(bundle.namelist()), set(files) | {"receipt.json"})
            self.assertEqual(bundle.read("model.csv"), PROFILE)
            self.assertNotIn("solver.log", files)
            for name, digest in files.items():
                self.assertEqual(sha256(bundle.read(name)).hexdigest(), digest)

        (again,) = request("run", json.dumps(job | {"reuse": first}).encode())
        request(again + "/cancel", b"")
        self.assertEqual((self.root / again / "model.csv").read_bytes(), PROFILE)
        self.assertEqual(
            pr.load(self.root / again / "case.json")["geometry_sha256"],
            sha256(PROFILE).hexdigest(),
        )
