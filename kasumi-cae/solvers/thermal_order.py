"""Free-surface order at t=1 in the reduced two-mass release experiment.

The two runs allow independent thermal gains in [0,1] and include the
whole split family. These are numerical interval enclosures. A reading
can exclude a bracket, but overlap alone does not prove attainability.
"""

import argparse
import json
import sys

from . import release, thermal_piston
from .cubic_flux import rational
from .impact_interval import I, precision
from .thermal_rays import _interval
from .transmission import _text


def _measurement(value, error, direct, split):
    # Closed intervals. Test both even when the predicted order is clear:
    # an exact reading in the gap is incompatible with both branches.
    possible = [
        key
        for key, box in (("direct", direct), ("split", split))
        if value + error >= box.lo and value - error <= box.hi
    ]
    result = {"value": str(value), "error": str(error), "not_excluded": possible}
    if len(possible) == 1:
        result["pattern_if_model_holds"] = possible[0]
    return result


def solve(cells=400, reading=None):
    """Compare both branches with and without incremental pressure work.

    reading is an optional pair of strings (observed position, absolute
    error bound) for the moving, work-producing system. Errors strictly
    below half_gap_lower cannot bridge both of its terminal brackets.
    A zero bound leaves the order undecided at this resolution.
    """
    if reading is not None:
        if not isinstance(reading, (list, tuple)) or len(reading) != 2:
            raise ValueError("水面の読みと絶対誤差上限を指定してください。")
        value, error = map(rational, reading)
        if error < 0:
            raise ValueError("水面の絶対誤差上限は非負にしてください。")

    with precision(256):
        direct = thermal_piston.solve(cells, gain="all")
        split = thermal_piston.solve(cells, gain="all", intermediate="all")
        base = release.solve()
        d0 = _interval(base["direct"]["thin_layer"]["surface_position"])
        s0 = _interval(base["split_family"]["thin_layer"]["surface_position"])
        d1 = _interval(direct["history"][-1]["surface"])
        s1 = _interval(split["history"][-1]["surface"])
        before, after = d0 - s0, s1 - d1
        report = {
            "cells": cells,
            "T": base["T"],
            "gain": direct["gain"],
            "intermediate": split["intermediate"],
            "without_work": {
                "direct": _text(d0),
                "split": _text(s0),
                "direct_minus_split": _text(before),
            },
            "with_work": {
                "direct": _text(d1),
                "split": _text(s1),
                "split_minus_direct": _text(after),
                "half_gap_lower": _text(I(max(0, after.lo)) / 2)[0],
            },
            "reversal_certified": before.lo > 0 and after.lo > 0,
        }
        if reading is not None:
            report["measurement"] = _measurement(value, error, d1, s1)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cells", type=int, default=400, help="各特性座標と時刻の分割数"
    )
    parser.add_argument(
        "--surface-reading",
        nargs=2,
        metavar=("POSITION", "ERROR"),
        help="圧力仕事を含む時刻1の水面位置の読みと絶対誤差上限",
    )
    # Keep negative fractions such as -1/2 from being parsed as options.
    args = parser.parse_args(
        [
            " " + token
            if token.startswith("-")
            and (token[1:2].isdigit() or token.startswith("-."))
            else token
            for token in sys.argv[1:]
        ]
    )
    try:
        report = solve(args.cells, args.surface_reading)
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, separators=(",", ":")))


if __name__ == "__main__":
    main()
