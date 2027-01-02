"""Invert one heat reversal in the matched cylindrical solution.

Arguments are exact time readings in the units of sections 95–99. Arb
evaluates signs, the search and the outward interval endpoints are rational.
The measured time must refer to the noninitial zero of excess minus gas heat.
"""

import argparse
import sys
from fractions import Fraction as Q
from functools import lru_cache

from flint import arb, ctx, fmpq

from .driven import encode

TICKS = 2**64  # The fractional volume reduction lies in the open unit interval.


def _ball(x):
    return arb(fmpq(x.numerator, x.denominator))


def _upper(u):
    return 3 - 5 * u**2 - 2 * u**5


def _sign(u, tick, scale):
    """Sign of gap for c = tick / (scale - tick). Never use a midpoint sign."""
    bits = max(256, 4 * (scale.bit_length() - 1))
    for precision in (bits, 2 * bits, 4 * bits):
        with ctx.workprec(precision):
            x = _ball(u)
            c = arb(tick) / (scale - tick)
            h = c.sqrt()
            gap = (
                (1 + x**3) / (3 * (1 + c * x**2))
                - (1 + x) / c
                + (h.atan() + (x * h).atan()) / (c * h)
            )
            if gap > 0:
                return 1
            if gap < 0:
                return -1
    raise ArithmeticError("反転判定の符号を確定できません")


@lru_cache(maxsize=1024)
def _bracket(u):
    """Closed outer endpoints, extended by the two limiting compressions."""
    if u <= Q(1, 2):
        return Q(1), Q(1)
    if _upper(u) <= 0:
        return Q(0), Q(0)
    lo, hi, scale = 0, 1, 1
    # Do not report a spuriously infinite pressure bound for a finite
    # coefficient closer to either endpoint than one ordinary table tick.
    for _ in range(8):
        lo, hi, scale = lo * TICKS, hi * TICKS, scale * TICKS
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if _sign(u, mid, scale) > 0:
                lo = mid
            else:
                hi = mid
        if lo > 0 and hi < scale:
            return Q(lo, scale), Q(hi, scale)
    raise ArithmeticError(
        "時刻が実現可能域の端に近すぎて係数の有限範囲を確定できません"
    )


def estimate(time, error=0, cells=8):
    """Report rational bounds as strings. A null upper bound means +infinity."""
    if any(type(x) not in (str, int, Q) for x in (time, error)):
        raise TypeError("時刻と許容誤差は十進文字列または有理数で指定してください")
    time, error = Q(time), Q(error)
    if error < 0 or type(cells) is not int or cells <= 0:
        raise ValueError("許容誤差には非負の値、格子には正の整数が必要です")
    left, right = time - error - 1, time + error - 1
    if right <= Q(1, 2) or (left > Q(1, 2) and _upper(left) <= 0):
        raise ValueError("測定範囲にモデルで実現できる反転時刻がありません")
    # The inverse is decreasing. Intersect with the open admissible interval.
    lo, hi = _bracket(right)[0], _bracket(left)[1]
    lower = lo / (1 - lo)
    upper = hi / (1 - hi) if hi < 1 else None
    return {
        "time": str(time),
        "error": str(error),
        "cells": cells,
        "compression": [str(lo), str(hi)],
        "c": [str(lower), str(upper) if upper is not None else None],
        "maxPressureError": [
            str(lower / (2 * cells)),
            str(upper / (2 * cells)) if upper is not None else None,
        ],
        "clipped": left <= Q(1, 2) or _upper(right) <= 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", required=True, help="観測時刻")
    parser.add_argument("--error", default="0", help="時刻の絶対誤差")
    parser.add_argument("--cells", type=int, default=8, help="気体セル数")
    args = parser.parse_args()
    try:
        result = estimate(args.time, args.error, args.cells)
    except (ValueError, ZeroDivisionError, ArithmeticError) as exc:
        parser.error(str(exc))
    sys.stdout.write(encode(result))
