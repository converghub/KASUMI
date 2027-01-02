"""Count distinct positive zeros of the section 102 parcel signal exactly.

The input contains one positive rational turnaround time per equal-mass
parcel. The heat rate is one and volume is 1+(t-s)^2. Polynomial arithmetic
is over Q, including all subdivision and termination comparisons.
"""

import argparse
import sys
from fractions import Fraction as Q

from flint import fmpq, fmpq_poly

from .driven import encode


def _number(value):
    if type(value) not in (int, str, Q):
        raise TypeError("有理数または十進文字列で指定してください")
    x = Q(value)
    if x <= 0:
        raise ValueError("時刻と区間幅は正である必要があります")
    return fmpq(x.numerator, x.denominator)


def _numerator(turns):
    """Clear positive denominators after removing the initial t² / 3."""
    x = fmpq_poly([0, 1])
    p, q = fmpq_poly(), fmpq_poly([1])
    for s in turns:
        d = 1 + (x - s) ** 2
        p, q = p * d + (3 * s - 2 * x) * q, q * d
    return p


def _chain(p):
    # Use the square-free part to count each distinct time once.
    d = p.gcd(p.derivative())
    r = p // d
    chain = [r, r.derivative()]
    while chain[-1].degree() > 0:
        rem = -(chain[-2] % chain[-1])
        if not rem:
            raise ArithmeticError("平方因子を除いた多項式の剰余列が異常です")
        chain.append(rem)
    return chain


def _changes(chain, t):
    prev = changes = 0
    for p in chain:
        v = p(t)
        if v:
            sign = 1 if v > 0 else -1
            changes += prev * sign < 0
            prev = sign
    return changes


def _isolate(p, end, width):
    """Strict disjoint interiors. Endpoints are never roots, even for exact hits."""
    if p.degree() < 1 or end <= 0 or width <= 0 or not p(0) or not p(end):
        raise ValueError("有限区間の端点・精度または多項式が不正です")
    chain = _chain(p)
    start = fmpq(0)
    pending = [(start, end, _changes(chain, start), _changes(chain, end))]
    while pending:
        a, b, left, right = pending.pop()
        if left == right:
            continue
        if left < right:
            raise ArithmeticError("符号変化数の向きが一致しません")
        # The original signal has a t² factor removed for root counting.
        # The sign at the physical endpoint t = 0 would therefore be zero.
        if a > 0 and left - right == 1 and b - a <= width:
            yield a, b
            continue
        mid = (a + b) / 2
        while not p(mid):
            mid = (a + mid) / 2
        v = _changes(chain, mid)
        pending.extend(((mid, b, v, right), (a, mid, left, v)))


def isolate(turns, width="1e-12"):
    """Report exact rational brackets. A touch has equal signs on its two sides."""
    turns = list(map(_number, turns))
    if not turns:
        raise ValueError("粒子がありません")
    precision = _number(width)
    end = 2 * max(turns)
    p = _numerator(turns)
    if p.degree() != 2 * len(turns) - 1 or p(0) <= 0 or p(end) >= 0:
        raise ArithmeticError("次数または両端の符号が物質モデルと一致しません")
    events = []
    for a, b in _isolate(p, end, precision):
        left = 1 if p(a) > 0 else -1
        right = 1 if p(b) > 0 else -1
        events.append(
            {
                "time": [str(a), str(b)],
                "before": left,
                "after": right,
                "kind": "crossing" if left != right else "touch",
            }
        )
    return {
        "turns": list(map(str, turns)),
        "end": str(end),
        "upper": p.degree(),
        "width": str(precision),
        "events": events,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("turns", nargs="+", help="粒子ごとの折り返し時刻")
    parser.add_argument("--width", default="1e-12", help="零点を含む区間の最大幅")
    opt = parser.parse_args()
    try:
        result = isolate(opt.turns, opt.width)
    except (ValueError, ZeroDivisionError, ArithmeticError) as exc:
        parser.error(str(exc))
    sys.stdout.write(encode(result))
