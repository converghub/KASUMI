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
        mine = lambda: next(r for r in self.request("list") if r["id"] == name)
        while (row := mine())["state"] in ("queued", "running"):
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
        for name in ("", "icon.svg", "kasumi.css", "lab.js", "thermo.js", "pic-arc-0.webp"):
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

    def arrays(self, path):
        """The header of a packet and its values as Float32."""
        line, _, body = self.request(path).partition(b"\n")
        return json.loads(line), np.frombuffer(body, dtype="<f4")

    def film(self, name):
        """Ask for the film of a run until it has been prepared."""
        end = time.monotonic() + 60
        while (state := self.request(name + "/motion"))["state"] != "ready":
            self.assertEqual(state["state"], "preparing", state)
            self.assertLess(time.monotonic(), end)
            time.sleep(0.05)
        return state

    def untouched(self, name):
        """The run still is the one that was calculated."""
        folder = self.root / name
        return {p.name: pr.digest(p) for p in pr.datafiles(folder)}

    def saved(self, name, *keys):
        with np.load(self.root / name / "fields.npz", allow_pickle=False) as data:
            return [data[k] for k in keys]

    def test_gas_films(self):
        """A replayed gas flow ends on the saved field."""
        for preset, size in ((1, 96), (2, 64)):
            name = self.calculate("shock", preset, nx=size)
            before = self.untouched(name)
            times = self.film(name)["time"]
            self.assertEqual(times[0], 0)
            self.assertGreater(np.diff(times).min(), 0)
            meta, values = self.arrays(name + "/motion?fields=pressure,ux")
            self.assertEqual(meta["size"][:2], [2, len(times)])
            values = values.reshape(meta["size"])
            for mine, field in zip(values, self.saved(name, "pressure", "ux")):
                self.assertLess(np.abs(mine[-1] - field).max(), 3e-5 * np.ptp(field))
            self.refused(name + "/motion?fields=secret")
            self.assertEqual(self.untouched(name), before)

    def test_impact_film(self):
        """Fronts move in order, and the last picture is the saved state."""
        name = self.calculate("impact", 1)
        meta, values = self.arrays(name + "/motion?fields=pressure,temperature")
        rows, inside = meta["rows"], meta["inside"]
        at, times = 0, [r["time"] for r in rows]
        self.assertEqual(times, sorted(times))
        for row in rows:
            cuts = np.array(row["cuts"])
            self.assertGreaterEqual(np.diff(cuts).min(), 0, row)
            count = (len(cuts) - 1) * 2 * meta["lines"] * inside
            block = values[at : at + count].reshape(len(cuts) - 1, 2, -1, inside)
            at += count
        self.assertEqual(at, len(values))
        x, pressure = self.saved(name, "x", "pressure")
        x, checked = x.ravel(), 0
        for (lo, hi), one in zip(zip(cuts, cuts[1:]), block):
            want = lo + (hi - lo) * (np.arange(inside) + 0.5) / inside
            here = (x > want[0]) & (x < want[-1])
            line = np.interp(x[here], want, one[0, 0])
            field = pressure.reshape(-1, len(x))[0][here]
            self.assertLess(np.abs(line - field).max(initial=0), 1e-4 * np.ptp(pressure))
            checked += here.sum()
        self.assertGreater(checked, len(x) / 2)

    def test_curved_film(self):
        """Profiles over the layers rebuild the saved last state in space."""
        name = self.calculate("arc", 0)
        fields = ("pressure", "temperature", "uz")
        meta, values = self.arrays(f"{name}/motion?fields={','.join(fields)}")
        shape = (len(fields), len(meta["time"]), 4, 2, meta["inside"])
        values = values.reshape(shape)
        x, y, z, kind = self.saved(name, "x", "y", "z", "material")
        self.assertEqual(kind.shape, (len(z), len(y), len(x)))
        behind = (x > meta["front"][-1]).astype(int)
        for profile, field in zip(values[:, -1], self.saved(name, *fields)):
            mine = np.full(kind.shape, np.nan)
            for k, (a, b) in enumerate(meta["layers"]):
                own = {0: (kind == 2) & (y[:, None] <= 0), 1: kind == 1, 3: kind == 3}
                own[2] = (kind == 2) & (y[:, None] > 0)
                line = [np.interp(y, np.linspace(a, b, meta["inside"]), v) for v in profile[k]]
                mine = np.where(own[k], np.stack(line)[behind].T[None], mine)
            self.assertFalse(np.isnan(mine).any())
            self.assertLess(np.abs(mine - field).max(), 2e-3 * np.ptp(field))
        self.refused(name + "/motion?fields=secret")

    def test_air(self):
        """The finer samples near a body agree with the saved ones."""
        name = self.calculate("aero", 0, resolution=3)
        meta, values = self.arrays(name + "/air")
        nx, ny = meta["size"]
        self.assertEqual(len(values), nx + ny + 3 * nx * ny)
        fx, fy = values[:nx], values[nx : nx + ny]
        u, _, fluid = values[nx + ny :].reshape(3, ny, nx)
        self.assertEqual(set(np.unique(fluid)), {0, 1})
        x, y, saved = self.saved(name, "x", "y", "ux")
        i = np.clip(np.searchsorted(fx, x) - 1, 0, nx - 2)
        j = np.clip(np.searchsorted(fy, y) - 1, 0, ny - 2)[:, None]
        s = (x - fx[i]) / (fx[i + 1] - fx[i])
        t = ((y - fy[j[:, 0]]) / (fy[j[:, 0] + 1] - fy[j[:, 0]]))[:, None]
        total, wet = 0, np.isfinite(saved)
        for a, b, w in ((0, 0, (1 - s) * (1 - t)), (1, 0, s * (1 - t)), (0, 1, (1 - s) * t), (1, 1, s * t)):
            total = total + w * u[j + b, i + a]
            wet = wet & (fluid[j + b, i + a] == 1)
        self.assertGreater(wet.mean(), 0.9)
        self.assertLess(np.abs(total - saved)[wet].max(), 0.03 * np.nanmax(saved))
        self.refused(name + "/motion")

    def test_film_and_history(self):
        name = self.calculate("water", 0, mesh=1, duration=0.04, frames=0)
        before = self.untouched(name)

        film = self.film(name)
        count, a, b, c = film["size"]
        self.assertEqual(len(film["time"]), count)
        self.assertEqual(film["time"][0], 0)
        self.assertAlmostEqual(film["time"][-1], 0.04)
        frames = [self.request(f"{name}/motion?frame={k}") for k in range(count)]
        liquid = [np.frombuffer(f, np.uint8, a * b * c) for f in frames]
        speed = [np.frombuffer(f, np.int8, offset=a * b * c) for f in frames]
        (saved,) = self.saved(name, "liquid")
        gap = np.abs(liquid[-1] / 255.0 - np.clip(saved, 0, 1).ravel()).max()
        self.assertLessEqual(gap, 1.5 / 255)
        # Liquid does not appear or vanish between the frames.
        self.assertLess(np.ptp([f.mean() for f in liquid]), 2)
        self.assertEqual({len(v) for v in speed}, {3 * a * b * c // 8})
        self.assertEqual(max(int(np.abs(v.astype(int)).max()) for v in speed), 127)
        for bad in (count, -1, "x"):
            self.refused(f"{name}/motion?frame={bad}")

        meta, values = self.arrays(name + "/tracks")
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
        self.assertEqual(self.untouched(name), before)
        self.request(name + "/verify")


if __name__ == "__main__":
    unittest.main()
