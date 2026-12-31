"""Joint compatibility, strict signs, and replay of signed certificates."""

import csv
import io
import unittest
from fractions import Fraction as Q
from itertools import product

from solvers.impact_interval import precision
from solvers.survey_archive import bundle
from solvers.survey_cone import check, observation_rows, separation
from solvers.survey_exchange import HEADER, analyze, table
from solvers.survey_grid import Grid
from solvers.survey_inverse import Sample
from solvers.survey_linear import excludes, feasible, permits


class Joint(unittest.TestCase):
    def test_open_end(self):
        # Exactly zero is allowed for the residual solid viscosity.
        for strict in ((True,), (False,)):
            x, w = feasible([(1,)], [0], strict)
            if strict[0]:
                self.assertIsNone(x)
                self.assertTrue(excludes(w, [(1,)], [0], strict))
            else:
                self.assertEqual(x, (0,))

    def test_max_margin_is_tiny(self):
        # No fixed positive floor can replace x>0.
        upper = Q(1, 10**400)
        x, w = feasible([(1,)], [upper], (True,))
        self.assertIsNone(w)
        self.assertLessEqual(x[0], upper)
        self.assertGreater(x[0], 0)

    def test_scalar_alternative(self):
        # Includes zero rows, opposite or parallel rows, ties and unbounded sets.
        for a, b, c, d, e in product(
            range(-2, 3), range(-2, 3), range(-2, 3), range(-2, 3), (False, True)
        ):
            A = ((a,), (b,))
            rhs = (c, d)
            x, w = feasible(A, rhs, (e,))
            r = tuple(zip((a, b), rhs, strict=True))
            left = max([Q(0), *(Q(v, k) for k, v in r if k < 0)])
            right = min([left + 1, *(Q(v, k) for k, v in r if k > 0)])
            ok = (
                all(k or v >= 0 for k, v in r)
                and right >= left
                and (not e or right > 0)
            )
            self.assertEqual(x is not None, ok)
            if ok:
                self.assertTrue(permits(x, A, rhs, (e,)))
            else:
                self.assertTrue(excludes(w, A, rhs, (e,)))

    def test_thermal_cone_faces(self):
        # The first and last vertices of the shear wedge satisfy different
        # inequalities. Include closure at 2S=7F, exclude closure at S=7F.
        d = Grid(1, 1, 1)
        for u, v, ok in ((0, 1, True), (1, 0, False), (1, 1, True), (-1, 2, False)):
            rows = observation_rows(Q(1), d, "thermal")
            samples = []
            for row in rows:
                y = sum(c.lo * x for c, x in zip(row, (1, 1, u, v, 1), strict=True))
                samples.append(Sample(y, Q(0)))
            out = check(Q(1), d, "thermal", samples)
            self.assertEqual(out["kind"], "compatible" if ok else "excluded")
            if ok:
                point = tuple(map(Q, out["coordinates"].values()))
                self.assertEqual(point, (1, 1, u, v, 1))
            else:
                weights = tuple(map(Q, out["weights"]))
                self.assertTrue(separation(rows, samples, (1, 1, 0, 1, 1), weights))

    def test_defect_signs_do_not_suffice(self):
        d = Grid(1, 1, 1)
        raw = table(
            HEADER,
            [
                ("target", 1, 1, 1, 1, 2, 0),
                ("frozen", 1, 1, 1, 0, 1, 0),
                ("half", 1, 1, 2, 0, -2, 0),
            ],
        )
        report, payload = bundle(raw, d)
        self.assertEqual(report["status"], "inconsistent")
        self.assertEqual(report["inconsistent"], ["測定区間と加熱条件の同時成立"])
        self.assertNotIn("compatible", report["compatibility"]["kind"])
        self.assertEqual(
            report["compatibility"]["channels"], ["target", "frozen", "half"]
        )
        rows = raw.splitlines(keepends=True)
        reverse, _ = analyze(rows[0] + b"".join(rows[:0:-1]), d)
        self.assertEqual(reverse["compatibility"], report["compatibility"])
        w = tuple(map(Q, report["compatibility"]["weights"]))
        samples = [Sample(Q(v), Q(0)) for v in (2, 1, -2)]
        with precision(224):
            rows = observation_rows(Q(1), d, "stops")
            self.assertTrue(separation(rows, samples, (1, 0, 1), w))
            self.assertFalse(separation(rows, samples, (1, 0, 1), (0, 0, 0)))
        records = list(
            csv.DictReader(io.StringIO(payload["recovery.csv"].decode("utf-8-sig")))
        )
        self.assertEqual(len(records), 3)
        for row in records:
            self.assertEqual(row["status"], "inconsistent")
            self.assertEqual(row["compatibility"], "excluded")
            self.assertEqual(row["abs_error"], "")
            self.assertEqual(row["upper"], "")
        # Enlarging each interval leaves room for an admissible triple.
        relaxed = raw.replace(b",0\n", b",4\n")
        x, _ = analyze(relaxed, d)
        self.assertEqual(x["status"], "conditional")
        self.assertEqual(x["compatibility"]["kind"], "compatible")
