"""Replay the exact rational query on both sides of all saved times."""

import json
import sys
from fractions import Fraction
from pathlib import Path

from solvers.feedback_verified import FIELDS, TICKS, query


def check(root):
    report = json.loads((root / "feedback_verified.json").read_bytes())
    curves = json.loads((root / "feedback_polynomials.json").read_bytes())
    for c, blocks in zip(report["cases"], curves, strict=True):
        assert len(blocks) == 512 and c["polynomialMax"]["p"] <= 5
        assert c["polynomialMax"]["heatL1"] <= 15
        for j, r in enumerate(c["rows"]):
            answer = query(c, blocks, Fraction(j, 16))
            for k, v in answer.items():
                target = r["interval"][k]
                for (lo, hi), (a, b) in (
                    zip(v, target, strict=True) if k in FIELDS else [(v, target)]
                ):
                    assert max(a, lo) <= min(b, hi)
                    assert hi - lo <= 2 * c["polynomialMax"][k] + 1
        # Also check the two one-sided values at every join.
        for j, block in enumerate(blocks[1:]):
            for k, v in block.items():
                prev = blocks[j][k]
                for left, right in (
                    zip(prev, v, strict=True) if k in FIELDS else [(prev, v)]
                ):
                    assert abs(sum(left) - right[0]) <= 2 * c["polynomialMax"][k]
        # Independent query between saved times, near an isolated bias zero.
        [event] = c["postPulseZeros"]
        for t in event["time"]:
            row = query(c, blocks, Fraction(t, TICKS))
            assert row["radius"][0] > 0 and all(p[0] > 0 for p in row["p"])
    print(
        "Verified time queries at 66 saved times, all 1022 joins and four bracket endpoints"
    )


if __name__ == "__main__":
    check(Path(sys.argv[1]))
