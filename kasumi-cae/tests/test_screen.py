"""Data made only for the screen: films, whole volumes, previews, choices.

None of it may change a saved record, and a film must end on the saved field.
"""

import json
import posixpath
import re
import time
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener

import numpy as np

import local_server
import project as pr

PICTURE = b"\xff\xd8\xff\xe0" + bytes(200)


class Screen(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.server = self.enterContext(local_server.application(self.root))
        self.addCleanup(self.server.jobs.close)
        thread = Thread(target=self.server.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        self.addCleanup(thread.join)
        self.addCleanup(self.server.shutdown)
        self.open = build_opener(ProxyHandler({})).open

    def request(self, path, body=None):
        url = f"http://{self.server.address}{self.server.prefix}{path}"
        job = Request(url, data=body, headers={"X-Kasumi": "1"})
        with self.open(job, timeout=60) as response:
            content = response.read()
            if response.headers.get_content_type() == "application/json":
                return json.loads(content)
            return content

    def refused(self, path, body=None, status=400):
        with self.assertRaises(HTTPError) as err:
            self.request(path, body)
        with err.exception as response:
            self.assertEqual(response.code, status)
            self.assertIn("error", json.loads(response.read()))

    def calculate(self, model, preset, **values):
        job = {
            "model": model,
            "parameters": pr.select(model, preset) | values,
            "label": "表示の試験",
        }
        (name,) = self.request("run", json.dumps(job).encode())
        end = time.monotonic() + 90
        while (row := self.request("list")[0])["state"] in ("queued", "running"):
            self.assertLess(time.monotonic(), end, row)
            time.sleep(0.05)
        self.assertEqual(row["state"], "done", row)
        return name

    def test_choices(self):
        self.assertEqual(self.request("settings"), {})
        self.request("settings", b'{"theme": "light"}')
        kept = self.request("settings", b'{"depth": "full"}')
        self.assertEqual(kept, {"theme": "light", "depth": "full"})
        self.assertEqual(self.request("settings"), kept)
        for bad in (b'{"theme": "red"}', b'{"other": "full"}', b"[1]", b" " * 300):
            self.refused("settings", bad)
        self.assertEqual(self.request("settings"), kept)
        # A damaged file must not stop the page from opening.
        for text in ("{", "[]", '{"theme": 3, "depth": "easy"}'):
            (self.root / ".settings.json").write_text(text)
            self.assertLessEqual(self.request("settings").items(), {"depth": "easy"}.items())

    def test_page_files(self):
        for name in ("", "icon.svg", "kasumi.css", "lab.js", "thermo.js", "pic-arc-0.jpg"):
            self.assertGreater(len(self.request(name)), 100)
        page = self.request("").decode()
        self.assertNotIn("http://", page.replace("http://www.w3.org", ""))
        self.assertNotIn("https://", page)
        self.refused("project.py", status=404)

    def test_papers(self):
        """The guide, its papers and its sources open. Nothing else does."""
        self.assertIs(self.request("papers"), True)
        guide = "papers/output/guide/"
        front = self.request(guide + "index.html").decode()
        self.assertEqual(front.count('<article id="'), 24)
        seen = set()
        for name in re.findall(r'href="(?!data:)([^"#]+)', front):
            seen.add(name)
            path = posixpath.normpath(guide + name)
            self.assertGreater(len(self.request(path)), 100, name)
        self.assertEqual(sum(name.endswith(".pdf") for name in seen), 24)
        url = f"http://{self.server.address}{self.server.prefix}"
        for path, kind, words in (
            (guide + "index.html", "text/html", "script-src 'self'"),
            ("papers/examples/free.html", "text/html", "default-src 'none'"),
            ("papers/output/pdf/free.pdf", "application/pdf", "default-src 'self'"),
            ("papers/proofs/formal/CoupledProbe.lean", "text/plain", "default-src 'self'"),
        ):
            with self.open(url + path, timeout=60) as response:
                self.assertEqual(response.headers.get_content_type(), kind)
                self.assertIn(words, response.headers["Content-Security-Policy"])
        for path in (
            guide + "files.json",
            guide + "../pdf/free.pdf",
            "papers/guide/build.py",
            "papers/kasumi-cae/project.py",
        ):
            with self.assertRaises(HTTPError) as err:
                self.request(path)
            with err.exception as response:
                self.assertIn(response.code, (400, 404), path)

    def test_missing_papers(self):
        root = self.root / "research"
        guide = root / "output/guide"
        guide.mkdir(parents=True)
        self.assertEqual(local_server.library(root), {})
        (guide / "index.html").write_text("x")
        for text in ("{", "3", "[4]"):
            (guide / "files.json").write_text(text)
            self.assertEqual(local_server.library(root), {})
        # A listed path cannot leave the folder.
        (self.root / "outside.txt").write_text("x")
        (guide / "files.json").write_text('["../outside.txt", "missing.txt"]')
        self.assertEqual(list(local_server.library(root)), ["papers/output/guide/index.html"])

    def test_volume(self):
        name = self.calculate("pipe", 2, resolution=3)
        line, _, body = self.request(name + "/volume?fields=speed,uz").partition(b"\n")
        meta = json.loads(line)
        self.assertEqual(meta["channels"], ["speed", "uz"])
        with np.load(self.root / name / "fields.npz", allow_pickle=False) as data:
            parts = [data[k].ravel() for k in ("x", "y", "z", "speed", "uz")]
            self.assertEqual(meta["size"], [len(data[k]) for k in "xyz"])
        np.testing.assert_array_equal(
            np.frombuffer(body, dtype="<f4"), np.concatenate(parts).astype("<f4")
        )
        self.refused(name + "/volume?fields=secret")
        self.refused(name + "/tracks", status=404)

    def test_curved_volume(self):
        """The volume of a curved case only repeats saved values."""
        name = self.calculate("arc", 0)
        folder = self.root / name
        report = json.loads((folder / "report.json").read_text())
        for frame in (0, len(report["frames"]) - 1):
            raw = self.request(f"{name}/volume?fields=temperature,material&frame={frame}")
            line, _, body = raw.partition(b"\n")
            meta = json.loads(line)
            nx, ny, nz = meta["size"]
            data = np.frombuffer(body, dtype="<f4")
            self.assertEqual(len(data), nx + ny + nz + 2 * nx * ny * nz)
            temperature, material = data[nx + ny + nz :].reshape(2, nz, ny, nx)
            self.assertEqual(set(np.unique(material)), {1, 2, 3})
            with np.load(folder / report["frames"][frame][0], allow_pickle=False) as f:
                saved = f["temperature"].astype("<f4")
            self.assertTrue(np.isin(temperature, saved).all())
        self.refused(f"{name}/volume?fields=temperature&frame=99")
        self.refused(f"{name}/volume?fields=temperature&frame=x")

    def test_film_and_history(self):
        name = self.calculate("water", 0, mesh=1, duration=0.04, frames=0)
        folder = self.root / name
        before = {p.name: pr.digest(p) for p in pr.datafiles(folder)}

        end = time.monotonic() + 60
        while isinstance(film := self.request(name + "/motion"), dict):
            self.assertEqual(film["state"], "preparing", film)
            self.assertLess(time.monotonic(), end)
            time.sleep(0.05)
        line, _, body = film.partition(b"\n")
        meta = json.loads(line)
        frames = np.frombuffer(body, dtype=np.uint8).reshape(meta["size"])
        self.assertEqual(len(frames), len(meta["time"]))
        self.assertEqual(meta["time"][0], 0)
        self.assertAlmostEqual(meta["time"][-1], 0.04)
        with np.load(folder / "fields.npz", allow_pickle=False) as data:
            saved = np.clip(data["liquid"], 0, 1)
        k = saved.shape[0] // frames.shape[1]
        a, b, c = frames.shape[1:]
        saved = saved.reshape(a, k, b, k, c, k).mean(axis=(1, 3, 5))
        self.assertLessEqual(np.abs(frames[-1] / 255.0 - saved).max(), 1.5 / 255)
        # Liquid does not appear or vanish between the frames.
        total = frames.reshape(len(frames), -1).mean(axis=1) / 255.0
        self.assertLess(np.ptp(total), 2 / 255)

        line, _, body = self.request(name + "/tracks").partition(b"\n")
        meta = json.loads(line)
        values = np.frombuffer(body, dtype="<f4")
        self.assertEqual(values.size, meta["steps"] * (1 + 6 * meta["count"]))
        axes = values[meta["steps"] :].reshape(-1, 6)[:, 3:]
        np.testing.assert_allclose(np.linalg.norm(axes, axis=1), 1, atol=1e-5)

        for bad in (b"", b"GIF89a" + bytes(200), PICTURE + bytes(400_000)):
            self.refused(name + "/preview", bad)
        self.assertFalse(self.request("list")[0]["preview"])
        self.request(name + "/preview", PICTURE)
        self.assertTrue(self.request("list")[0]["preview"])
        self.assertEqual(self.request(name + "/preview"), PICTURE)

        self.request(name + "/remove", b"")
        self.assertEqual(self.request("list"), [])
        self.refused(name + "/result")
        self.refused(name + "/remove", b"")
        self.refused("..%2f/restore", b"")
        self.request(name + "/restore", b"")
        self.refused(name + "/restore", b"")
        self.assertEqual(self.request("list")[0]["id"], name)

        # The record is still the one that was calculated.
        self.assertEqual({p.name: pr.digest(p) for p in pr.datafiles(folder)}, before)
        self.request(name + "/verify")


if __name__ == "__main__":
    unittest.main()
