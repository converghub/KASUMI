"""The studio and analysis pages share one local job API."""

import json
import unittest
from http.client import HTTPConnection
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

import jobs
import local_server
import project as pr


class SharedVolume(unittest.TestCase):
    def test_two_packet_formats(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        # Minimal saved results exercise the router independently of the solvers.
        n = 6
        for model in ("coupled", "pipe"):
            folder = root / jobs.fresh_id()
            folder.mkdir()
            pr.store(folder / "case.json", {"model": model})
            jobs.change(folder, "done", "")
            data = {k: np.arange(n) for k in "xyz"}
            report = {
                "fields": [["ux", "velocity"]],
                "dim": 3,
                "elapsed": 1,
                "quality": {},
                "primary": [],
                "metrics": [],
            }
            if model == "coupled":
                coupled = folder.name
                report["coupled"] = {"n": n}
                report["frames"] = [["last.npz", 0.5]]
                for k in ("material", "ux", "uy", "uz"):
                    data[k] = np.ones((n, n, 2 * n))
                for k in ("dx", "dy", "dz"):
                    data[k] = np.zeros((n + 1, n + 1, 2 * n + 1))
                data["front"] = np.ones((n, n))
                np.savez(folder / "last.npz", **data)
            else:
                pipe = folder.name
                data["ux"] = np.ones((n, n, n))
            np.savez(folder / "fields.npz", **data)
            pr.store(folder / "report.json", report)

        server = self.enterContext(local_server.application(root))
        self.addCleanup(server.jobs.close)
        server.timeout = 2

        def request(name, query, status=200):
            conn = HTTPConnection(*server.server_address, timeout=3)
            self.addCleanup(conn.close)
            conn.request("GET", server.prefix + name + "/volume?" + query)
            server.handle_request()
            with conn.getresponse() as response:
                self.assertEqual(response.status, status, query)
                return json.loads(response.read().partition(b"\n")[0])

        meta = request(coupled, "field=ux&frame=0&axis=z&position=0.5")
        self.assertEqual(meta, {"n": n, "field": "ux", "dtype": "float64", "time": 0.5})
        self.assertEqual(
            request(pipe, "fields=ux"), {"size": [n] * 3, "channels": ["ux"]}
        )
        for name in (pipe, coupled):
            request(name, "fields=ux&field=ux", 400)
        request(coupled, "fields=ux", 400)
        request(pipe, "field=ux", 400)
