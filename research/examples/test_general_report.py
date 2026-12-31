"""End-to-end checks for measurement-only recovery and emitted Lean arithmetic."""
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess
import sys
import unittest

if __package__:
    from . import general, general_report
    from .general_certificate import render
else:
    import general
    import general_report
    from general_certificate import render

HERE = Path(__file__).resolve().parent
MIXED = HERE.parent / "records/general/arc-mixed.csv"
CAE = HERE.parents[1] / "kasumi-cae/examples"


class SurveyTests(unittest.TestCase):
    def check_box(self, record):
        box, solution = record["report"], record["result"]
        self.assertTrue(solution["feasible"])
        self.assertEqual(sum(solution["center"]), box["total"])
        self.assertEqual(max(solution["worst"]), solution["sharp"])
        for i, value in enumerate(solution["center"]):
            endpoints = [general.endpoint(**box, index=i, side=s) for s in ("low", "high")]
            for v in endpoints:
                self.assertLessEqual(abs(sum(v) - box["total"]), box["delta"])
                self.assertTrue(all(l <= x <= h for l, x, h in zip(box["lo"], v, box["hi"])))
            self.assertEqual(max(abs(value - x[i]) for x in endpoints), solution["worst"][i])

    def test_saved_mixed(self):
        result = general_report.from_survey(MIXED, (4, 8, 2))
        self.check_box(result)
        report = result["report"]
        self.assertEqual(report["guard"], [True] * 5 + [False] * 3)
        self.assertEqual(result["independent_sum"] - report["total"], Q("1.281e-17"))
        self.assertEqual(report["delta"], Q("1.0006871704767992e-08"))
        self.assertEqual(result["result"]["sharp"], Q("1.66666669e-08"))
        self.assertEqual(render(result) + "\n", (HERE / "general_arc.lean").read_text())

    def test_three_signed_only(self):
        result = general_report.from_survey(CAE / "arc-noisy.csv")
        self.check_box(result)
        self.assertEqual(result["report"]["guard"], [False] * 3)
        self.assertEqual(result["report"]["total"], Q("1.0780554914768496e-21"))
        self.assertEqual(result["report"]["delta"], Q("0.001"))

    def test_reject_incompatible_or_unbound_grid(self):
        with self.assertRaises(ValueError):
            general_report.from_survey(CAE / "arc-reject.csv")
        with self.assertRaises(ValueError):
            general_report.from_survey(MIXED)

    def run_request(self, payload):
        return subprocess.run([sys.executable, "-B", str(HERE / "general_report.py"), "--lean"],
                              input=payload, text=True, capture_output=True)

    def test_lower_bound_branches(self):
        for mode, request, anchor in [
            ("upper", dict(lo=[0, 0], hi=[0, 0], total=2, delta=2, guard=[False] * 2),
             "cost.2.1"),
            ("subset", dict(lo=[0] * 8, hi=[0] * 5 + [2] * 3, total=2,
                            guard=[True] * 5 + [False] * 3), "cost.2.2"),
            ("coordinate", dict(lo=[0], hi=[2], total=1, guard=[False]), "cost.1"),
        ]:
            with self.subTest(mode=mode):
                res = self.run_request(json.dumps(request))
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertIn(anchor, res.stdout)
                self.assertIn("#print axioms Kasumi.General.Report.optimal", res.stdout)

    def test_only_heats(self):
        for total, name in [(1, "optimal"), (-1, "impossible")]:
            r = self.run_request(json.dumps(dict(lo=[0], hi=[2], total=total,
                                                 guard=[True], delta=1)))
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("#print axioms Kasumi.General.Report." + name, r.stdout)
            self.assertNotIn("sorry", r.stdout)

    def test_reject_bad_inputs(self):
        for data in [
            '{"lo":[0],"hi":[2],"total":1,"total":2,"guard":[false]}',
            '{"lo":[0],"hi":[2],"total":1.0,"guard":[false]}',
            '{"lo":["0 --"],"hi":[2],"total":1,"guard":[false]}',
            '{"lo":[0],"hi":[2],"total":4,"guard":[false]}',
            '{"lo":[0],"hi":[2],"total":1,"guard":[false],"b":[0]}',
        ]:
            res = self.run_request(data)
            self.assertNotEqual(res.returncode, 0)
            self.assertEqual(res.stdout, "")


class LayeredDemo(unittest.TestCase):
    def test_witnesses(self):
        # Intersect the actual reported intervals using rational arithmetic.
        # This also covers zero time, no sensors and noiseless measurements.
        source = (HERE / "general.html").read_text(encoding="utf-8")
        src = source.split('<script id="calculation">')[1].split("</script>")[0]
        cases = list(product(range(3), [0, .05, .25, 1, 2, 3.9, 4], [0, .5, 1, 1.5],
                             [0, .05, .5, 1, 2, 3], [.25, .6, 1, 2, 3]))
        src += ("const cases=JSON.parse(require('node:fs').readFileSync(0,'utf8'));"
                "console.log(JSON.stringify(cases.map(p=>experiment(...p))));")
        values = json.loads(subprocess.check_output(["node", "-e", src],
                                                     input=json.dumps(cases), text=True))
        self.assertEqual(len(values), len(cases))
        for (count, *parameters), state in zip(cases, values):
            t, y, eps, k = (Q(str(x)) for x in parameters)
            W = 1 + k
            sensors = [("extra", t, y, eps), ("fixed", Q(1), Q(0), Q(1))]
            lo, hi = Q(0), Q(6)
            for name, time, layer, noise in sensors[:count]:
                g = time * (1 + 3 * k * layer ** 2) / W
                center = 2 + 9 * g
                self.assertAlmostEqual(state["midpoint"][name], float(center))
                if g:
                    lo = max(lo, (center - noise - 2) / g - 6)
                    hi = min(hi, (center + noise - 2) / g - 6)
                for side in ("a", "b"):
                    self.assertLessEqual(abs(state[side][name] - float(center)), float(noise) + 1e-10)
            self.assertAlmostEqual(state["radius"], float((hi - lo) / 2))
            for key, u in [("a", lo), ("b", hi)]:
                b2, c2 = (6 + u) / (2 * W), (12 - u) / (2 * W)
                self.assertAlmostEqual(state[key]["fluid"], float(2 + 2 * W * b2))
                self.assertAlmostEqual(state[key]["solid"], float((2 * b2 + 4 * c2) * W))
                self.assertAlmostEqual(state[key]["edge"], float(k * b2))
                self.assertAlmostEqual(state["power"], float(8 * (b2 + c2) * k))


if __name__ == "__main__":
    unittest.main()
