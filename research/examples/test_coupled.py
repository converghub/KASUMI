"""Regression and independent small polytope checks for WP 24."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest.mock import patch

if __package__:
    from . import coupled, coupled_certificate
else:
    import coupled
    import coupled_certificate

SCRIPT = Path(coupled.__file__).resolve()
FIXTURE = SCRIPT.with_suffix(".json")


def fixture():
    return coupled.parse(FIXTURE.read_text(encoding="utf-8"))


def radii(proof):
    return tuple(Q(proof[mode]["radius"]) for mode in coupled.MODES)


def vertices(bounds, total):
    # At most one coordinate can be strictly between its two bounds at a vertex.
    for free, (a, b) in enumerate(bounds):
        for pinned in product(*(bounds[:free] + bounds[free + 1:])):
            value = total - sum(pinned)
            if a <= value <= b:
                yield pinned[:free] + (value,) + pinned[free:]


class Recovery(unittest.TestCase):
    def test_simplex_five(self):
        data = {"bounds": {str(i): [0, 1] for i in range(5)}, "total": 1}
        proof = coupled.solve(data)
        self.assertEqual(radii(proof), (Q(1, 2), Q(4, 5), Q(4, 5)))
        self.assertEqual(set(proof["feasible"]["center"].values()), {"1/5"})
        data["bounds"]["0"] = [0, 0]
        proof = coupled.solve(data)
        self.assertEqual(radii(proof), (Q(1, 2), Q(3, 5), Q(3, 4)))
        self.assertEqual(proof["sum"]["center"]["0"], "-3/5")
        self.assertEqual(proof["feasible"]["center"]["0"], "0")
        data["total"] = 3
        proof = coupled.solve(data)
        self.assertEqual(radii(proof), (Q(1, 2), Q(3, 5), Q(3, 4)))
        self.assertEqual(proof["sum"]["lower_bound"], {"kind": "sum_lower"})

    def test_eight(self):
        data = fixture()
        proof = coupled.solve(data)
        self.assertEqual(radii(proof), (Q(1, 2), Q(9, 16), Q(4, 5)))
        self.assertEqual(proof["intervals"]["shock"], ["1", "2"])
        self.assertEqual(proof["feasible"]["center"], {
            "shock": "6/5", "drag": "7/10", "fluid_viscosity": "9/20",
            "solid_viscosity": "13/40", "slip": "13/40", "space": "-1/8",
            "time": "-1/16", "iteration": "-1/16",
        })
        data["bounds"] = dict(reversed(list(data["bounds"].items())))
        self.assertEqual(proof, coupled.solve(data))

    def test_singletons(self):
        for total, bounds in ((2, [[2, 2]]), ("-3/4", [[-4, 9]]), (1, [[2, 2], [-1, -1]]),
                              (-2, [[-2, 4], [0, 3]]), (7, [[-2, 4], [0, 3]])):
            data = {"total": total, "bounds": {str(i): v for i, v in enumerate(bounds)}}
            proof = coupled.solve(data)
            self.assertEqual(radii(proof), (0, 0, 0))
            for mode in coupled.MODES:
                self.assertEqual(proof[mode]["center"], proof[mode]["witness"])

    def test_exact_json(self):
        data = coupled.parse('{"total":0.30000000000000000001,'
                             '"bounds":{"熱":[0.1,"1/10"],"誤差":[0,1]}}')
        proof = coupled.solve(data)
        self.assertEqual(proof["feasible"]["center"]["誤差"],
                         "20000000000000000001/100000000000000000000")
        self.assertEqual(radii(proof), (0, 0, 0))

    def test_random_vertices_and_subsets(self):
        rng = Random(2401)
        for n in range(1, 7):
            for _ in range(24):
                bounds, total = [], Q(0)
                for i in range(n):
                    a = Q(rng.randint(-9, 6), rng.randint(1, 5))
                    width = Q(rng.randint(0, 5), rng.randint(1, 5))
                    bounds.append([a, a + width])
                    total += a + width * Q(rng.randint(0, 4), 4)
                names = [f"c{i}" for i in range(n)]
                data = {"total": total, "bounds": dict(zip(names, bounds))}
                proof = coupled.solve(data)
                xs = set(vertices(bounds, total))
                self.assertTrue(xs)
                lo = [min(v) for v in zip(*xs)]
                hi = [max(v) for v in zip(*xs)]
                intervals = {i: [str(a), str(b)] for i, a, b in zip(names, lo, hi)}
                self.assertEqual(proof["intervals"], intervals)
                widths = [b - a for a, b in zip(lo, hi)]
                half = max(widths) / 2
                down, up = total - sum(lo), sum(hi) - total
                subset = max((sum(s) - min(down, up)) / k for k in range(1, n + 1)
                             for s in combinations(widths, k))
                self.assertEqual(radii(proof),
                                 (half, max(half, up/n, down/n), max(half, subset)))
                for mode, r in zip(coupled.MODES, radii(proof)):
                    y = [Q(proof[mode]["center"][i]) for i in names]
                    self.assertEqual(max(abs(a-b) for x in xs for a, b in zip(y, x)), r)
                    if mode != "independent":
                        self.assertEqual(sum(y), total)
                    if mode == "feasible":
                        self.assertTrue(all(a <= v <= b for (a, b), v in zip(bounds, y)))

    def test_large_tie(self):
        n = 1024
        data = {"total": 1, "bounds": {str(i): [0, 1] for i in range(n)}}
        self.assertEqual(radii(coupled.solve(data)), (Q(1, 2), Q(n-1, n), Q(n-1, n)))

    def test_bad_inputs(self):
        for text in ('{"total":0,"total":1,"bounds":{"a":[0,1]}}',
                     '{"total":0,"bounds":{"a":[0,1],"a":[0,1]}}',
                     '{"x":NaN}', '{"x":Infinity}', '{"x":1e999999}', '[] x'):
            with self.assertRaises(ValueError, msg=text):
                coupled.parse(text)
        data = {"total": 0, "bounds": {"a": [0, 1]}}
        for item in (None, [], {}, {**data, "extra": 2}, {"total": 0}, {"bounds": {}}):
            with self.assertRaises(ValueError):
                coupled.solve(item)
        for bad in ([], {}, None, {" ": [0, 1]}, {"x": [1, 0]}, {"x": [1, 2]},
                    {"x": [0]}, {"x": [0, 0, 0]}, {"x": "12"}, {"a": [False, 1]}):
            with self.assertRaises(ValueError):
                coupled.solve({**data, "bounds": bad})
        for bad in (True, -1, 2, 0.5, "1/0", "1e0", "", "1 ", "nan", {}, None):
            with self.assertRaises(ValueError):
                coupled.solve({**data, "total": bad})

    def test_certificate_rejection(self):
        data = fixture()
        proof = coupled.solve(data)
        with patch.object(coupled, "solve", side_effect=AssertionError), \
                patch.object(coupled, "fill", side_effect=AssertionError):
            coupled.verify(data, proof)
        for path, value in (
            ("total", "0"), ("independent.radius", "2/4"), ("intervals.slip", None),
            ("sum.lower_bound.kind", "sum_lower"), ("sum.center.drag", "0"),
            ("feasible.lower_bound.channel", "space"), ("feasible.radius", "0"),
            ("feasible.center.time", False), ("feasible.witness", proof["feasible"]["center"]),
            ("feasible.witness.shock", "9"), ("feasible", proof["sum"]),
            ("independent", proof["feasible"]), ("independent.lower_bound.channel", []),
            ("independent.center.extra", "0"), ("scope", ""), ("unknown", "0"),
        ):
            forged = deepcopy(proof)
            obj = forged
            *steps, field = path.split(".")
            for step in steps:
                obj = obj[step]
            obj[field] = value
            with self.assertRaises(ValueError, msg=path):
                coupled.verify(data, forged)
        with self.assertRaises(ValueError):
            coupled.verify({**data, "total": 3}, proof)

    def test_generated_lean(self):
        data = fixture()
        report = coupled.solve(data)
        expected = SCRIPT.with_name("coupled_certificate.lean").read_text(encoding="utf-8")
        self.assertEqual(coupled_certificate.render(data, report), expected)
        report["feasible"]["radius"] = "7999/10000"
        with self.assertRaises(ValueError):
            coupled_certificate.render(data, report)
        for total, pairs in [(1, [[0, 1]]), (0, [[-1, 1]]*4), (-2, [[-1, 0]]*3),
                             (1, [[0, 1]]*5), (4, [[0, 1]]*5), (3, [[0, 0]]+[[0, 1]]*4)]:
            data = {"total": total, "bounds": {f"名前 #{k} -/": p for k, p in enumerate(pairs)}}
            source = coupled_certificate.render(data, coupled.solve(data))
            self.assertNotIn("名前", source)
            self.assertEqual(source.count("#print axioms Kasumi.HeatReport."), 6)
            self.assertNotIn("sorry", source)
            self.assertIn("theorem estimate_optimal", source)

    def test_cli(self):
        cmd = [sys.executable, "-B", "-W", "error", str(SCRIPT), str(FIXTURE)]
        output = subprocess.check_output(cmd, text=True)
        self.assertEqual(json.loads(output), coupled.solve(fixture()))
        with TemporaryDirectory() as temp:
            path = Path(temp) / "report.json"
            check = cmd + ["--verify", str(path)]
            path.write_text(output, encoding="utf-8")
            self.assertIs(json.loads(subprocess.check_output(check, text=True))["verified"], True)
            emit = [sys.executable, "-B", "-W", "error", str(SCRIPT.with_name("coupled_certificate.py")),
                    str(FIXTURE), str(path)]
            source = subprocess.check_output(emit, text=True)
            self.assertEqual(source, SCRIPT.with_name("coupled_certificate.lean").read_text(encoding="utf-8"))
            path.write_text(output.replace('"4/5"', '"1/5"'), encoding="utf-8")
            bad = subprocess.run(check, check=False, capture_output=True)
            self.assertEqual((bad.returncode, bad.stdout), (2, b""))
            self.assertNotIn(b"Traceback", bad.stderr)
            rejected = subprocess.run(emit, check=False, capture_output=True)
            self.assertEqual((rejected.returncode, rejected.stdout), (2, b""))


if __name__ == "__main__":
    unittest.main()
