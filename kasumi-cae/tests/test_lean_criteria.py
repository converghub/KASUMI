"""Check the trusted CSV and number encoding independently of Lean replay."""

import unittest

from tests.lean_criteria import encode, ratio

HEADER = "group,case,attempt,check,unit,observed,relation,limit\r\n"
ROW = "shock,tube,0,圧力,Pa,0.1,<=,1\r\n"


class CriteriaEncodingTests(unittest.TestCase):
    def test_ratios_and_grouping(self):
        # Retain a failing reading verbatim so that Lean must decide it.
        data = (
            HEADER
            + ROW
            + 'water,tube,2,"体積, 比",,-0.5,>=,0\r\n'
            + ("shock,tube,0,件数,,9007199254740993,>=,9007199254740992\r\n")
        )
        code = encode(data.encode())
        self.assertEqual(code.count('⟨"shock", "tube", 0,'), 1)
        self.assertIn('⟨"water", "tube", 2,', code)
        self.assertIn(
            '⟨"圧力", "Pa", 3602879701896397, 36028797018963968, .le, 1, 1⟩', code
        )
        self.assertIn('⟨"体積, 比", "", -1, 2, .ge, 0, 1⟩', code)
        self.assertIn(
            '⟨"件数", "", 9007199254740993, 1, .ge, 9007199254740992, 1⟩', code
        )
        self.assertEqual(ratio("5e-324"), (1, 2**1074))

    def test_malformed(self):
        for token in ("nan", "inf", "-inf", "1e500", "1e-500", "0.10000000000000001"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                ratio(token)
        for rows in (
            ROW + ROW,
            ROW + "shock,tube,1,密度,,2,>=,1\r\n",
            ROW.replace(",0,", ",-1,"),
            ROW.replace("圧力", ""),
            ROW.replace("<=", "<"),
            ROW.replace(",Pa,", ","),
        ):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                encode((HEADER + rows).encode())
