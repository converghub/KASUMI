"""Sensitivity to independent midpoint choices in the stored subtraction.

The graph, the quadratic field and force test stay fixed. Use one exact
accumulation and a single final conversion to binary64. No enumeration.
"""

from __future__ import annotations

import math
from itertools import accumulate

from .recovery import cell


def alternatives(ids, predictor, stored, lifted, words, denominator, goals, shift):
    """Return exact integer dot-product changes for the other nearest words.

    Flux integers in predictor/stored/lifted have a common denominator.
    words contains the applied binary64 corrections, in the same free order.
    Report the face numbers in the full archive.
    """
    rows = []
    for i, (face, x, y, w, word) in enumerate(
        zip(ids, predictor, stored, lifted, words, strict=True)
    ):
        gap = y - x - w
        if not gap:
            continue
        neighbor = math.nextafter(float(word), math.inf if gap > 0 else -math.inf)
        if not math.isfinite(neighbor):
            return {"state": "overflow"}
        a, b = neighbor.as_integer_ratio()
        step = abs(a * denominator - w * b)
        twice = abs(2 * gap * b)
        if twice > step:
            # A trial record may have a deliberately non-nearest correction.
            return {"state": "non_nearest"}
        if twice == step:
            delta = 2 * gap
            rows.append([int(face), *[str(delta * load[i] << shift) for load in goals]])
    return {"state": "nearest", "rows": rows}


def _first(n, predicate):
    """Least true index for a monotone test on [1,n], else n+1."""
    low, high = 0, n + 1
    while high - low > 1:
        mid = (low + high) // 2
        if predicate(mid):
            high = mid
        else:
            low = mid
    return high


def sensitivity(record, direction, factor, total, ideal, before):
    """Sharp extrema and minimum flips to leave a word or reverse the error.

    For a fixed budget the largest increase takes that many positive effects
    (or all of them), largest first. Reverse signs for the smallest sum.
    Each endpoint has an attaining mask.
    """
    choices = record.get("midpoints")
    if not choices or choices["state"] != "nearest":
        return {"state": choices["state"] if choices else "unavailable"}
    rows = choices["rows"]
    unit = factor / int(record["scale"])
    changes = [
        (sum(c * int(x) for c, x in zip(direction, row[1:], strict=True)), row[0])
        for row in rows
    ]
    groups = [[(sign * v, i) for v, i in changes if sign * v > 0] for sign in (-1, 1)]
    for group in groups:
        group.sort(key=lambda x: (-x[0], x[1]))
    sums = [list(accumulate((v for v, _ in group), initial=0)) for group in groups]
    n = max(map(len, groups))

    def point(side, k):
        a = sums[side]
        return (total + (2 * side - 1) * a[min(k, len(a) - 1)]) * unit

    def witness(side, k):
        return {
            "state": "changes",
            "minimum": k,
            "faces": [i for _, i in groups[side][:k]],
        }

    def word_change():
        if before is None:
            return {"state": "unknown"}
        k = _first(n, lambda t: cell(point(0, t), point(1, t)) is None)
        if k > n:
            return {"state": "stable"}
        for side in (0, 1):
            if k > len(groups[side]):
                continue
            x = point(side, k)
            y = cell(x, x)
            if y is not None and y.hex() != before.hex():
                return witness(side, k) | {"endpoint": str(x), "hex": y.hex()}
        return {"state": "unknown"}

    def reversal():
        low, high = ideal
        start = total * unit
        if not n or low == high == start:
            return {"state": "stable"}
        if start > high:
            side = 0
            possible = _first(n, lambda k: point(side, k) < high)
            certain = _first(n, lambda k: point(side, k) < low)
        elif start < low:
            side = 1
            possible = _first(n, lambda k: point(side, k) > low)
            certain = _first(n, lambda k: point(side, k) > high)
        else:
            return {"state": "unknown"}
        if possible > n:
            return {"state": "stable"}
        if certain != possible:
            return {"state": "unknown"}
        return witness(side, certain) | {"endpoint": str(point(side, certain))}

    return {
        "state": "nearest",
        "count": len(rows),
        "range": [str(point(0, n)), str(point(1, n))],
        "word": word_change(),
        "reversal": reversal(),
    }
