"""The tetrahedral viewer must preserve the run exactly in a single HTML file."""

import json
import math
import unittest
from html.parser import HTMLParser

from solvers.sweep_view import page


class Document(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.scripts = []
        self.urls = []
        self.ids = set()
        self.active = False
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        info = dict(attrs)
        if tag == "script":
            self.active = True
            self.scripts.append("")
        if "id" in info:
            self.ids.add(info["id"])
        self.urls.extend(val for key, val in attrs if key in ("src", "href"))

    def handle_data(self, data):
        if self.active:
            self.scripts[-1] += data

    def handle_endtag(self, tag):
        if tag == "script":
            self.active = False


def record():
    nodes = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]]
    heat = [0.001, 0.002, 0.003, 0.004, 0.005]
    return {
        "n": 1,
        "nodes": nodes,
        "tets": [[0, 1, 2, 3]],
        "phase": [1],
        "ports": [0],
        "surface": [1, 2],
        "frames": [
            {
                "t": 0.05,
                "x": nodes,
                "v": [[0, 0, 0]] * 4,
                "J": [1.0],
                "curl": [0.2],
                "heat": [[q] for q in heat],
                "mach": [1.2, 0, 0, 0],
                "summary": {
                    "energy": 2,
                    "input": 0.025,
                    "rev": 0.01,
                    "defect": 1e-12,
                    "error": 1.2e-11,
                    "heat": heat,
                },
            }
        ],
    }


class TestSweepView(unittest.TestCase):
    def test_embeds_all_channels_and_bounds_without_external_resources(self):
        data = record()
        html = page(data)
        self.assertEqual(html, page(dict(reversed(list(data.items())))))
        doc = Document(html)
        self.assertEqual(len(doc.scripts), 2)
        self.assertEqual(json.loads(doc.scripts[0]), data)
        self.assertEqual(doc.urls, [])
        self.assertTrue(
            {
                "scene",
                "channels",
                "field",
                "slice",
                "points",
                "gain",
                "time",
                "error",
                "defect",
                "vortex",
                "surface",
                "mach",
                "volume",
            }
            <= doc.ids
        )
        self.assertIn("空間・時間の離散化誤差は含みません", html)

    def test_record_cannot_end_its_script_or_modify_the_renderer(self):
        data = record()
        data["note"] = (
            '</script><img src="injected"><script>alert("三相 & 水面")</script>'
        )
        doc = Document(page(data))
        self.assertEqual(len(doc.scripts), 2)
        self.assertEqual(json.loads(doc.scripts[0]), data)
        self.assertEqual(doc.urls, [])
        self.assertEqual(doc.scripts[1], Document(page(record())).scripts[1])
        self.assertNotIn("innerHTML", doc.scripts[1])

    def test_non_finite_bounds_rejected(self):
        data = record()
        for x in (math.nan, math.inf, -math.inf):
            with self.subTest(x=x):
                data["frames"][0]["summary"]["error"] = x
                with self.assertRaises(ValueError):
                    page(data)
