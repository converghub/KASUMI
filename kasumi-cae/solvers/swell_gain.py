"""Bound the normal Mach number and heat rates from two vorticity intervals.

This inverse uses medium_gain.lean (gamma two, a single shear front).
It requires a common nonzero upstream component and a strictly compressive
gain interval. Decimal strings and fractions are parsed exactly.
"""

import argparse
import json
from fractions import Fraction as Q
from math import isqrt

_SCALE = 10000


def _root_range(low, high):
    def floor(square):
        return isqrt((square.numerator * _SCALE**2) // square.denominator)

    a, b = floor(low), floor(high)
    if Q(b * b, _SCALE**2) < high:
        b += 1
    return [f"{n // _SCALE}.{n % _SCALE:04d}" for n in (a, b)]


def identify(upstream, downstream):
    """Bounds for the whole measurement box, without conditioning on a sub-box."""
    a, b = map(Q, upstream)
    c, d = map(Q, downstream)
    if a > b or c > d:
        raise ValueError("測定区間の上下が逆です")
    if a <= 0 <= b:
        raise ValueError("上流の渦度区間がゼロを含むため、比を特定できません")
    ratios = [w / u for w in (c, d) for u in (a, b)]
    lo, hi = min(ratios), max(ratios)
    if lo <= 1 or hi >= 3:
        raise ValueError("圧縮比の区間全体が 1 超 3 未満に収まりません")

    def squares(k):
        mach2 = 2 * k / (3 - k)
        return mach2, (k - 1) ** 6 / (2 * k * (3 - k) ** 3), mach2 * (k - 1) ** 2 / 4

    mach, shock, rev = [
        _root_range(x, y) for x, y in zip(squares(lo), squares(hi), strict=True)
    ]
    return {"gain": [str(lo), str(hi)], "mach": mach, "shock": shock, "rev": rev}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for where in ("upstream", "downstream"):
        parser.add_argument(
            "--" + where, nargs=2, metavar=("LOW", "HIGH"), required=True
        )
    args = parser.parse_args()
    try:
        answer = identify(args.upstream, args.downstream)
    except (ValueError, ZeroDivisionError) as err:
        parser.error(str(err))
    print(json.dumps(answer, sort_keys=True))


if __name__ == "__main__":
    main()
