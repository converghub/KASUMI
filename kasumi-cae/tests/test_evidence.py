"""Rejected mutations of the published CAE tables, held in memory."""

import io
import math
import unittest

import check_evidence as ev


class PublishedTables(unittest.TestCase):
    def test_omitted_duplicate_and_ragged_columns(self):
        with self.assertRaises(ValueError):
            ev.table(io.StringIO("case,status\ndfg-5-0,miss\n"), ev.STEADY)
        for s in (
            "case,status,status\ndfg-5-0,miss,ok\n",
            "case,status\ndfg-5-0\n",
            "case,status\ndfg-5-0,miss,0\n",
        ):
            with self.subTest(s=s), self.assertRaises(ValueError):
                ev.table(io.StringIO(s), ["case", "status"])

    def test_si_projection_claims(self):
        case = ev.read(ev.DATA / "steady/dfg-5-1.json")
        values = {row[0]: row[-1] for row in case["metrics"]}
        self.assertEqual(ev.check_words(case, values), 2)
        edits = (
            {"ideal_rt_x": math.nextafter(values["ideal_rt_x"], math.inf)},
            {"p2_force_x": 0.0},
        )
        for edit in edits:
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                ev.check_words(case, values | edit)
