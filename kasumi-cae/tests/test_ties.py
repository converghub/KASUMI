"""Check the minimum number of independent midpoint flips against enumeration."""

from __future__ import annotations

import json
import math
import random
import unittest
from fractions import Fraction as Q
from pathlib import Path

from solvers.certify import replay
from solvers.recovery import cell, recover
from solvers.ties import alternatives, sensitivity

RECORDS = Path(__file__).resolve().parents[2] / "research" / "records" / "force-write"


class TieSensitivity(unittest.TestCase):
    def check_all(self, decision, start, moves, ideal):
        self.assertEqual(decision["state"], "nearest")
        self.assertEqual(decision["count"], len(moves))
        initial = float(start).hex()
        lo, hi = ideal
        values = [(start, 0)]
        for change in moves.values():
            values += [(x + change, size + 1) for x, size in values]
        self.assertEqual(
            tuple(map(Q, decision["range"])), (min(values)[0], max(values)[0])
        )
        for name in ["word", "reversal"]:
            result = decision[name]

            def changed(x, name=name):
                if name == "word":
                    return float(x).hex() != initial
                return start < lo <= hi < x or x < lo <= hi < start

            best = min((size for x, size in values if changed(x)), default=None)
            if result["state"] == "unknown" and name == "reversal":
                self.assertNotEqual(lo, hi)
                if not lo <= start <= hi:
                    possible = min(
                        (
                            size
                            for x, size in values
                            if (x < hi < start or start < lo < x)
                        ),
                        default=None,
                    )
                    self.assertIsNotNone(possible)
                    self.assertNotEqual(best, possible)
                continue
            if best is None:
                self.assertEqual(result, {"state": "stable"})
            else:
                self.assertEqual(result["state"], "changes")
                self.assertEqual(result["minimum"], best)
                self.assertEqual(len(set(result["faces"])), best)
                self.assertEqual(len(result["faces"]), best)
                value = start + sum(moves[i] for i in result["faces"])
                self.assertEqual(Q(result["endpoint"]), value)
                self.assertTrue(changed(value))
                if name == "word":
                    self.assertEqual(result["hex"], float(value).hex())

    def test_exhaustive_records(self):
        for tag in ("drag", "cylinder", "cube-x", "cube-z"):
            case = RECORDS / tag
            r = replay(case, moments=True)
            n = len(r["written_rt"])
            for direction in [
                *[tuple(int(i == j) for j in range(n)) for i in range(n)],
                tuple(range(-1, n - 1)),
                (0,) * n,
            ]:
                for factor in (Q(1), Q(253, 179)):
                    read = recover(r, direction, factor)
                    moves = {
                        row[0]: sum(
                            v * int(d) for v, d in zip(direction, row[1:], strict=True)
                        )
                        * factor
                        / int(r["scale"])
                        for row in r["midpoints"]["rows"]
                    }
                    self.check_all(
                        read["nearest"],
                        Q(read["written"]),
                        moves,
                        tuple(map(Q, read["interval"])),
                    )
            if tag == "cube-x":
                x = json.loads((case / "report.json").read_text())["recovered"]["x"][
                    "nearest"
                ]
                self.assertEqual(x["count"], 7)
                self.assertEqual(x["word"]["faces"], [223])
                self.assertEqual(x["reversal"]["faces"], [223, 118])

    def test_face_alternatives(self):
        # Asymmetric binary64 spacing around one, either orientation and
        # either choice of nearest neighbor. All operands are exact.
        for y in (1.0, -1.0, 0.75, -0.75):
            for neighbor in (math.nextafter(y, math.inf), math.nextafter(y, -math.inf)):
                for chosen in (y, neighbor):
                    for numerator in (1, 2, 3):
                        delta = (Q(neighbor) - Q(y)) * numerator / 4
                        d = delta.denominator
                        t = alternatives(
                            [19],
                            [-delta.numerator],
                            [int(y * d)],
                            [int(chosen * d)],
                            [chosen],
                            d,
                            [[7], [-4]],
                            9,
                        )
                        if numerator == 2:
                            step = (Q(neighbor) + Q(y) - 2 * Q(chosen)) * d
                            self.assertEqual(
                                t,
                                {
                                    "state": "nearest",
                                    "rows": [
                                        [19, str(7 * step * 512), str(-4 * step * 512)]
                                    ],
                                },
                            )
                        elif (numerator == 1) == (chosen == y):
                            self.assertEqual(t, {"state": "nearest", "rows": []})
                        else:
                            self.assertEqual(t, {"state": "non_nearest"})

    def test_rounding_and_zero_edges(self):
        rng = random.Random(9026)
        for exponent in (0, 54, 1077):
            d = 2**exponent
            for _ in range(96):
                base = rng.choice([0, 1, -1]) * (
                    d if exponent < 100 else 17
                ) + rng.randint(-10, 10)
                deltas = [rng.randint(-16, 16) for _ in range(rng.randrange(10))]
                rows = [[i, str(x)] for i, x in enumerate(deltas)]
                r = {"scale": str(d), "midpoints": {"state": "nearest", "rows": rows}}
                u = Q(base, d)
                ideal = tuple(
                    sorted(
                        (u + Q(rng.randint(-20, 20), d), u + Q(rng.randint(-20, 20), d))
                    )
                )
                s = sensitivity(r, [1], Q(1), base, ideal, cell(u, u))
                self.check_all(s, u, {i: Q(x, d) for i, x in enumerate(deltas)}, ideal)

    def test_many_ties_no_enumeration(self):
        d = 2**68
        rows = [[i, "1"] for i in range(65536)]
        r = {"scale": str(d), "midpoints": {"state": "nearest", "rows": rows}}
        ideal = Q(1) + Q(200, d)
        s = sensitivity(r, [1], Q(1), d, (ideal, ideal), 1.0)
        # The exact midpoint at 2^-53 still selects 1.0 (even).
        self.assertEqual(s["word"]["minimum"], 2**15 + 1)
        self.assertEqual(s["reversal"]["minimum"], 201)
        self.assertEqual(s["word"]["hex"], math.nextafter(1.0, math.inf).hex())
