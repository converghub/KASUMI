"""A posteriori rounding of the *ideal linear RT contribution*, not the total load.

All decisions on a rounding cell use rational arithmetic. A failed test
retains both endpoints. It never guesses a last bit by rounding the centre.
"""

import math
import struct
from fractions import Fraction


def scale(p, d):
    return (
        Fraction(p["rho"])
        * Fraction(p["speed"]) ** 2
        * Fraction(p["height"]) ** (d - 1)
    )


def cell(lo, hi):
    """Unique round-to-nearest, ties-to-even binary64 word, or None.

    The approximate conversion nominates a word. Test that the whole
    closed interval fits between the two *exact* midpoints, including
    asymmetric spacings at powers of two. Abstain at the overflow edge.
    """
    if lo > hi:
        raise ValueError("Reversed endpoints")
    if lo < 0 <= hi:
        return None  # even an underflow could produce two signed zeros
    try:
        y = float((lo + hi) / 2)
    except OverflowError:
        return None
    left, right = (math.nextafter(y, w) for w in (-math.inf, math.inf))
    if not all(math.isfinite(x) for x in (y, left, right)):
        return None
    mid = Fraction(y)
    lower = (Fraction(left) + mid) / 2
    upper = (Fraction(right) + mid) / 2
    odd = struct.pack(">d", y)[-1] & 1
    if lo < lower or hi > upper or (odd and (lo == lower or hi == upper)):
        return None
    return y


def recover(record, coefficients, factor=Fraction(1)):
    from .certify import contrast
    from .ties import sensitivity

    if record.get(
        "fixed_input"
    ) != "integrated_p2_with_stored_change" or not record.get("written_rt"):
        raise ValueError("A body and integrated P2 graph are required")
    if len(coefficients) != len(record["written_rt"]) or any(
        type(c) != int for c in coefficients
    ):
        raise ValueError("Expected one integer per force component")
    if not isinstance(factor, Fraction) or factor <= 0:
        raise ValueError("The load scale must be positive and rational")
    labels = record["labels"][2:]
    elo, ehi = contrast(record, dict(zip(labels, coefficients, strict=True)))
    # The same integer graph that enclosed the error supplies its installed
    # term. No second graph or set of loads can enter the readout.
    total = sum(
        c * int(a) for c, a in zip(coefficients, record["written_rt"], strict=True)
    )
    written = Fraction(total, int(record["scale"]))
    lo, hi = (written - ehi) * factor, (written - elo) * factor
    result = cell(lo, hi)
    before = cell(written * factor, written * factor)
    return {
        "interval": [str(lo), str(hi)],
        "written": str(written * factor),
        "written_hex": before.hex() if before is not None else None,
        "ideal_hex": result.hex() if result is not None else None,
        "value": result,
        "nearest": sensitivity(record, coefficients, factor, total, (lo, hi), before),
    }


def axes(record, p):
    if not record.get("written_rt"):
        return {}
    d = len(record["written_rt"])
    factor = scale(p, d)
    return {
        axis: recover(record, [int(i == j) for j in range(d)], factor)
        for i, axis in enumerate("xyz"[:d])
    }
