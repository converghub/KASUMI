"""Independent tests of the posterior bounds, not the optimization tableau."""

import csv
import io
import json
import unittest
from fractions import Fraction as Q
from itertools import product
from unittest.mock import patch
from zipfile import ZipFile

from solvers.survey_archive import archive, bundle
from solvers.survey_exchange import parse
from solvers.survey_grid import Grid
from solvers.survey_hull import solve
from solvers.survey_inverse import THERMAL, Sample
from solvers.survey_linear import optimize
from tests.encode_hull import cases

# Raw physical coordinates in the order H,D,F,S,L.
MASKS = (
    (1, 1, 1, 1, 1),
    (1, 4, 4, 4, 4),
    (1, Q(121, 40), Q(2269, 1000), Q(85031, 35000), 1),
    (1, Q(73, 40), Q(11537, 5000), Q(87581, 35000), 1),
    (1, Q(97, 40), Q(8941, 2500), 1, 1),
)


def forward(x):
    return tuple(sum(a * b for a, b in zip(row, x, strict=True)) for row in MASKS)


def invert(y):
    table = [list(map(Q, (*a, b))) for a, b in zip(MASKS, y, strict=True)]
    for j in range(5):
        inverse = 1 / table[j][j]
        table[j] = [q * inverse for q in table[j]]
        for i, row in enumerate(table):
            if i != j:
                table[i] = [a - row[j] * b for a, b in zip(row, table[j], strict=True)]
    return [row[-1] for row in table]


def thermal(x, radius):
    q = forward(tuple(map(Q, x)))
    return {k: Sample(v, Q(radius)) for k, v in zip(THERMAL, q, strict=True)}


class Hull(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = {k: (b, d) for k, b, d in cases()}

    def test_all_vertices_without_active_faces(self):
        center = (1, 2, 1, 5, 1)
        r = Q(1, 10**4)
        data = thermal(center, r)
        public, proof = solve(Q(1), Grid(3, 8, 2), "thermal", data)
        feasible = []
        for signs in product((-1, 1), repeat=5):
            point = invert(
                [a.value + r * s for a, s in zip(data.values(), signs, strict=True)]
            )
            _, _, f, g, _ = point
            self.assertTrue(min(point) > 0 and 7 * f <= 2 * g < 14 * f)
            feasible.append((*point, -(f / 4 + g / 28) / 9))
        for raw, k in zip(
            zip(*feasible, strict=True),
            ("shock", "drag", "viscous", "solid", "slip", "space"),
            strict=True,
        ):
            v = proof["rates"][k]
            self.assertEqual((min(raw), max(raw)), (v["low"], v["high"]))
            self.assertEqual((max(raw) - min(raw)) / 2, v["floor"])
            self.assertTrue(public["estimates"][k]["optimal"])

    def test_open_and_closed_faces(self):
        for s, kind in [
            (Q(7, 2), "compatible"),
            (Q(7), "excluded"),
            (Q(7) - Q(1, 10**37), "compatible"),
        ]:
            info, proof = solve(
                Q(1), Grid(1, 1, 1), "thermal", thermal([1, 1, 1, s, 1], 0)
            )
            self.assertEqual(info["kind"], kind)
            if kind == "compatible":
                self.assertEqual(proof["rates"]["solid"]["low"], s)
                self.assertEqual(proof["rates"]["solid"]["high"], s)
                self.assertEqual(proof["rates"]["solid"]["floor"], 0)
            else:
                self.assertEqual(
                    sum(
                        a * b
                        for a, b in zip(
                            proof["weights"], forward([1, 1, 1, s, 1]), strict=True
                        )
                    ),
                    0,
                )

    def test_impact_of_feasibility(self):
        report, files = bundle(*self.data["Noisy"])
        old = report["estimates"]["time"]["radius"][1]
        new = report["joint"]["estimates"]["time"]
        self.assertLess(114 * new["radius"], old)
        self.assertGreater(new["lower"], 0.000034906)
        self.assertLess(new["radius"] - new["lower"], 5e-20)
        self.assertFalse(new["optimal"])
        self.assertIn(b"theorem saved_time", files["Proof.lean"])

    def test_flat_limits_shock_at_an_unattained_face(self):
        # H+D+F+S+L is the sole active measurement. All other readings
        # have enough slack for every point with total at most five.
        data = {k: Sample(Q(4), Q(1 if k == "flat" else 20)) for k in THERMAL}
        _, proof = solve(Q(1), Grid(1, 1, 1), "thermal", data)
        h = proof["rates"]["shock"]
        self.assertEqual((h["low"], h["high"], h["floor"]), (0, 5, Q(5, 2)))
        self.assertEqual(proof["rates"]["viscous"]["high"], Q(10, 9))

    def test_proof_kinds(self):
        for name, kind in (
            ("Reject", "excluded"),
            ("Uncertain", "undetermined"),
            ("Short", "compatible"),
        ):
            report, files = bundle(*self.data[name])
            g = report["joint"]
            self.assertEqual(g["kind"], kind)
            if name == "Reject":
                self.assertEqual(g["estimates"], {})
                self.assertIn(b"theorem excluded", files["Proof.lean"])
                self.assertNotIn(b"theorem saved_", files["Proof.lean"])
                self.assertEqual(len(files["joint.csv"].splitlines()), 1)
            elif name == "Uncertain":
                self.assertTrue(
                    all(r["lower"] is None for r in g["estimates"].values())
                )
                self.assertNotIn(b"theorem exact_", files["Proof.lean"])
                self.assertIn(b"certify_upper", files["Proof.lean"])
            else:
                self.assertLess(
                    Q(json.loads(files["joint.json"])["rates"]["iteration"]["high"]), 0
                )
                self.assertEqual(g["estimates"]["iteration"]["lower"], 0)
                self.assertGreater(g["estimates"]["iteration"]["radius"], 0)

    def test_saved_envelopes(self):
        def readings(v):
            return Q(v), Q(float(v))

        for name, args in self.data.items():
            with self.subTest(name=name):
                report, files = bundle(*args)
                common = report["joint"]
                self.assertEqual(common["duration"], str(parse(*args)[1]))
                data = archive(files)
                self.assertEqual(data, archive(bundle(*args)[1]))
                with ZipFile(io.BytesIO(data)) as z:
                    self.assertEqual(len(z.namelist()), 8)
                    self.assertEqual({k: z.read(k) for k in z.namelist()}, files)
                serialized = json.loads(files["joint.json"])
                rows = list(
                    csv.DictReader(io.StringIO(files["joint.csv"].decode("utf-8-sig")))
                )
                self.assertEqual(
                    [row["component"] for row in rows], list(common["estimates"])
                )
                for row in rows:
                    k = row["component"]
                    v = common["estimates"][k]
                    rate = serialized["rates"][k]
                    L, U = Q(rate["low"]), Q(rate["high"])
                    self.assertEqual(row["estimate"], v["decimal"])
                    self.assertLessEqual(max(readings(row["lower"])), L)
                    self.assertLessEqual(U, min(readings(row["upper"])))
                    cap = min(readings(row["abs_error"]))
                    for center in readings(row["estimate"]):
                        self.assertLessEqual(max(U - center, center - L), cap)
                    if "floor" in rate:
                        floor = Q(rate["floor"])
                        self.assertLessEqual(max(readings(row["minimax_lower"])), floor)
                        self.assertLessEqual(floor, (U - L) / 2)
                        self.assertEqual(v["optimal"], floor == (U - L) / 2)
                    else:
                        self.assertEqual(row["minimax_lower"], "")
                        self.assertFalse(v["optimal"])

    def test_bad_optimizers(self):
        for which in ("dual", "outer", "inner", "missing"):
            seen = 0

            def faulty(*args, which=which):
                nonlocal seen
                seen += 1
                result = optimize(*args)
                x, w = result[1]
                if which == "missing":
                    return result[:-1]
                if seen == 1 and which == "dual":
                    result[1] = x, (Q(0),) * len(w)
                if (seen, which) in ((1, "outer"), (2, "inner")):
                    # Preserves the shock objective, invalidates feasibility.
                    result[1] = (*x[:-1], Q(-1)), w
                return result

            with (
                self.subTest(which=which),
                patch("solvers.survey_hull.optimize", side_effect=faulty),
                self.assertRaisesRegex(ArithmeticError, "重み|端点"),
            ):
                bundle(*self.data["Thermal"])
