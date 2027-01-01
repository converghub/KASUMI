"""End-to-end regression of coupled CAE receipts and the public readouts."""

import csv
import json
import shutil
import unittest
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

import local_server as server
import project as pr
from solvers import coupled_moments as cm
from solvers.coupled_archive import NAME
from solvers.coupled_bounds import outward


def display(x):
    # The two consumers read the text as a decimal or as a binary double.
    return Q(x), Q.from_float(float(x))


def read_table(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


class CoupledRecord(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name) / "tank"
        p = pr.select("coupled") | {"grid": 6, "steps": 48}
        pr.create(cls.folder, "coupled", p)
        cls.report = pr.execute(cls.folder, lambda *_: None)
        cls.ledger = pr.load(cls.folder / "coupled-ledger.json")["states"]
        cls.record = (cls.folder / NAME).read_text().splitlines()

    def test_time_series(self):
        frame = self.report["coupled"]
        n = len(self.ledger)
        self.assertEqual(n, 49)
        self.assertTrue(pr.verify(self.folder)["coupled"])
        self.assertEqual(self.record[0], "KASUMI-GRID 4")
        self.assertEqual(
            len(self.record), 4 + frame["rows"] + frame["mesh"][0] + n - 1 + 4 + n
        )
        heat = read_table(self.folder / "coupled-heat.csv")
        motion = read_table(self.folder / "coupled-motion.csv")
        self.assertEqual((len(heat), len(motion)), (8 * n, n))
        initial = Q(self.ledger[0]["mechanical"])
        for i, (r, raw, row) in enumerate(
            zip(self.ledger, self.record[-n:], motion, strict=True)
        ):
            x = list(map(Q, raw.split()))
            self.assertEqual(len(x), 42)
            self.assertEqual((r["step"], int(row["step"])), (i, i))
            self.assertEqual(x[:8], list(map(Q, r["values"])))
            self.assertEqual(x[8:16], list(map(Q, r["bars"])))
            self.assertEqual(x[16], sum(x[:5]))
            self.assertEqual(x[18], sum(x[:8]))
            self.assertEqual(x[18], x[31] + x[41] + initial - x[40])
            self.assertEqual(x[19], abs(x[16] - x[18]) + x[17])
            self.assertEqual(x[34:40], list(map(Q, r["envelope"].values())))
            self.assertEqual(x[40], Q(r["mechanical"]))
            self.assertEqual(x[41], Q(r["load_work"]))
            for j, channel in enumerate(heat[8 * i : 8 * (i + 1)]):
                self.assertEqual(int(channel["step"]), i)
                self.assertEqual(channel["key"], frame["channels"][j][0])
                center, radius = x[j], x[j + 8]
                low = (
                    center
                    if j == 0
                    else max(0, center - radius)
                    if j < 5
                    else center - radius
                )
                self.assertLessEqual(max(display(channel["lower"])), low)
                self.assertGreaterEqual(min(display(channel["upper"])), center + radius)
                for printed in display(channel["value"]):
                    self.assertGreaterEqual(
                        min(display(channel["radius"])), radius + abs(printed - center)
                    )
            for printed in display(row["total"]):
                self.assertGreaterEqual(
                    min(display(row["total_radius"])), x[17] + abs(printed - x[16])
                )
            for printed in display(row["stopped"]):
                self.assertGreaterEqual(
                    min(display(row["net_error"])), x[17] + abs(printed - x[16])
                )
            self.assertGreaterEqual(min(display(row["velocity_bound"])), x[34])
            self.assertGreaterEqual(min(display(row["displacement_bound"])), x[35])

    def test_arrival_record(self):
        packet = pr.load(self.folder / "coupled-ledger.json")["encounter"]
        site = self.report["coupled"]["encounter"]
        row = -len(self.ledger) - 4
        self.assertEqual(
            [1, *packet["indices"]], list(map(int, self.record[row].split()))
        )
        self.assertEqual(packet["values"], self.record[row + 1].split())
        obs = list(map(Q, packet["values"]))
        self.assertEqual(len(obs), 36)
        self.assertEqual(obs[0], Q(site["rational"]))
        self.assertEqual(obs[4], Q(site["gas"][0], 6))
        for i, key in enumerate(
            ("elevation", "vertical", "strain", "curl", "velocity")
        ):
            v, b = obs[8 + 2 * i : 10 + 2 * i]
            self.assertLessEqual(max(display(str(site[key]["lo"]))), v - b)
            self.assertGreaterEqual(min(display(str(site[key]["hi"]))), v + b)
        self.assertGreater(obs[19] - obs[20], 0)
        self.assertEqual(obs[19], obs[16] * obs[18])
        for k in range(5):
            left, right = obs[23 + 2 * k : 25 + 2 * k]
            lo, hi = site["heat"][k]
            self.assertGreater(lo, 0)
            self.assertLessEqual(max(display(str(lo))), left)
            self.assertGreaterEqual(min(display(str(hi))), right)
        with np.load(self.folder / "coupled-contact.npz") as f:
            self.assertEqual(f["front"][2, 3], float(obs[4]))
            for i, key in enumerate(("face_d", "face_v")):
                self.assertEqual(
                    f[key].tolist(), list(map(int, self.record[row + 2 + i].split()))
                )
        self.assertFalse(np.isclose(float(obs[0]) * 96, round(float(obs[0]) * 96)))
        header, raw = server.contact_volume(self.folder, self.report).split(b"\n", 1)
        self.assertEqual(
            json.loads(header),
            {"n": 6, "time": float(obs[0]), "field": "overview", "dtype": "float64"},
        )
        with np.load(self.folder / "coupled-contact.npz") as f:
            self.assertEqual(
                raw,
                b"".join(
                    f[k].astype("<f8").tobytes()
                    for k in (
                        "material",
                        "ux",
                        "uy",
                        "uz",
                        "dx",
                        "dy",
                        "dz",
                        "front",
                        "overview",
                    )
                ),
            )

    def test_arrival_replay_after_rehash(self):
        with TemporaryDirectory() as d:
            p = Path(d) / "tank"
            shutil.copytree(self.folder, p)
            receipt = pr.load(p / "receipt.json")

            def reject(file, replace):
                source = p / file
                replace(source)
                receipt["files"][file] = pr.digest(source)
                pr.store(p / "receipt.json", receipt)
                with self.assertRaises(ValueError, msg=file):
                    pr.verify(p)
                shutil.copyfile(self.folder / file, source)
                receipt["files"][file] = pr.digest(source)

            def change_scene(file):
                with np.load(file) as z:
                    arrays = dict(z)
                arrays["face_d"][0] += 1
                np.savez_compressed(file, **arrays)

            def change_time(file):
                report = pr.load(file)
                report["coupled"]["encounter"]["time"] = self.report["frames"][1][1]
                pr.store(file, report)

            def change_dyadic(file):
                lines = self.record.copy()
                j = -len(self.ledger) - 1
                fields = lines[j].split()
                self.assertEqual(len(fields), self.report["coupled"]["dof"])
                fields[-1] = str(int(fields[-1]) + 1)
                lines[j] = " ".join(fields)
                file.write_text("\n".join(lines) + "\n")

            reject("coupled-contact.npz", change_scene)
            reject("report.json", change_time)
            reject(NAME, change_dyadic)
            pr.store(p / "receipt.json", receipt)
            self.assertTrue(pr.verify(p)["coupled"])

    def test_rounding_near_decimal_boundaries(self):
        for q in [
            Q(1, 10),
            Q(1, 7),
            Q(231551693590245761, 10**21),
            Q(1, 2**1111),
            Q(0),
        ]:
            for x in (q, -q):
                self.assertGreaterEqual(min(display(str(outward(x)))), x)
                self.assertLessEqual(max(display(str(outward(x, False)))), x)

    def test_volume(self):
        for i in (-1, 0, 17):
            q = {"field": "velocity_bound", "frame": str(i)}
            block = server.picture(self.folder, self.report, q, volume=True)
            header, raw = block.split(b"\n", 1)
            frame, time = self.report["frames"][i]
            self.assertEqual(
                json.loads(header),
                {"n": 6, "time": time, "field": "velocity_bound", "dtype": "float64"},
            )
            with np.load(self.folder / frame) as f:
                self.assertEqual(
                    raw,
                    b"".join(
                        f[k].astype("<f8").tobytes()
                        for k in (
                            "material",
                            "ux",
                            "uy",
                            "uz",
                            "dx",
                            "dy",
                            "dz",
                            "front",
                            "velocity_bound",
                        )
                    ),
                )
                sample = self.report["coupled"]["samples"][i]
                for (key, _), view in zip(
                    self.report["coupled"]["channels"], sample["channels"], strict=True
                ):
                    # Maps sum the floating, equal per-cell allocations.
                    # The exact coverage is for the integral, not the map.
                    self.assertAlmostEqual(
                        float(f[key].sum()), view["value"], delta=2e-18
                    )
        for query in [
            {"field": "x"},
            {"field": "pressure", "frame": -2},
            {"field": "dx"},
            {"field": "ux", "frame": len(self.report["frames"])},
        ]:
            with self.assertRaises(ValueError):
                server.picture(self.folder, self.report, query, volume=True)
        with self.assertRaises(ValueError):
            server.picture(
                self.folder,
                {k: v for k, v in self.report.items() if k != "coupled"},
                {"field": "ux"},
                volume=True,
            )

    def test_replay_after_consistent_rehash(self):
        # Hashing a corrupted result cannot make it agree with a replay.
        with TemporaryDirectory() as d:
            p = Path(d) / "tiny"
            pr.create(p, "coupled", pr.select("coupled") | {"grid": 6, "steps": 8})
            rep = pr.execute(p, lambda *_: None)
            self.assertFalse(pr.verify(p)["passed"])
            receipt = pr.load(p / "receipt.json")

            def reject(file, replace):
                source = p / file
                before = source.read_bytes() if source.exists() else None
                replace(source)
                receipt["files"][file] = pr.digest(source)
                pr.store(p / "receipt.json", receipt)
                with self.assertRaises(ValueError, msg=file):
                    pr.verify(p)
                if before is None:
                    source.unlink()
                    del receipt["files"][file]
                else:
                    source.write_bytes(before)
                    receipt["files"][file] = pr.digest(source)

            def change_midpoint(path):
                lines = path.read_text().splitlines()
                header = list(map(int, lines[1].split()))
                i = 3 + header[3] + header[4] + header[1]
                fields = lines[i].split()
                self.assertEqual(len(fields), header[2])
                fields[0] = str(int(fields[0]) + 1)
                lines[i] = " ".join(fields)
                path.write_text("\n".join(lines) + "\n")

            def change_map(path):
                with np.load(path) as z:
                    arrays = dict(z)
                arrays["velocity_bound"] *= 0
                np.savez_compressed(path, **arrays)

            def change_report(path):
                values = pr.load(path)
                values["coupled"]["samples"][1]["total"]["radius"] = 0.0
                pr.store(path, values)

            reject("report.json", change_report)
            reject("report.json", lambda file: pr.store(file, rep | {"elapsed": -1}))
            reject("coupled-extra.json", lambda file: pr.store(file, {}))
            reject(NAME, change_midpoint)
            reject(NAME, lambda file: file.write_bytes(file.read_bytes() + b"0\n"))
            reject("fields.npz", change_map)
            reject("frame-004.npz", change_map)
            for name in [
                "coupled-heat.csv",
                "coupled-motion.csv",
                "coupled-ledger.json",
                "coupled.vtk",
                "metrics.csv",
                "checks.csv",
            ]:
                reject(name, lambda file: file.write_bytes(file.read_bytes() + b"\n"))
            pr.store(p / "receipt.json", receipt)
            self.assertFalse(pr.verify(p)["passed"])

    def test_quadratic_moments(self):
        rng = np.random.default_rng(213)
        for order in (2, 10, 14, 18):
            r = np.arange(1, 21, dtype=np.int64)
            channels = np.arange(len(r), dtype=np.int64) % 4
            z = rng.integers(-(1 << 33), 1 << 33, size=(order, len(r)), dtype=np.int64)
            # Independent integral of the squared row velocities on [0,1].
            expected = []
            for k in range(4):
                rows = np.flatnonzero(channels == k)
                weighted = sum(
                    Q(
                        sum(int(r[c]) * int(z[i, c]) * int(z[j, c]) for c in rows),
                        i + j + 1,
                    )
                    for i in range(order)
                    for j in range(order)
                )
                expected.append(weighted * cm.denominator(order))
            self.assertEqual(cm.moments(z, r, channels), expected)
            with patch.object(cm, "_accelerator", return_value=None):
                self.assertEqual(cm.moments(z, r, channels), expected)
        z = np.full((2, 8), 1 << 62, dtype=np.int64)
        for weight in (1, 8):
            # One case overflows the wide accumulator, the other a product.
            r = np.full(8, weight, dtype=np.int64)
            got = cm.moments(z, r, np.zeros_like(r))
            self.assertEqual(got, [8 * weight * (1 << 124) * 14, 0, 0, 0])


if __name__ == "__main__":
    unittest.main()
