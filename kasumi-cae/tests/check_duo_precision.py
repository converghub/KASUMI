"""Independent replay of the third-order material time enclosure.

The coarse certificate first bounds the exact trajectory on every panel.
Here every coefficient is a closed rational interval, stored as integer
endpoints in units of 2^-192. Power series contain normalized coefficients
y^(k)/k!, recovered successively from (k+1)y[k+1] = F(y)[k].
"""

import json
import sys
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path

from tests import check_duo as coarse

UNIT = 1 << 192
ZERO = 0, 0


def dyadic(pair):
    return floor(UNIT * pair[0]), ceil(UNIT * pair[1])


def add(*pairs):
    return sum(a for a, _ in pairs), sum(b for _, b in pairs)


def neg(pair):
    return -pair[1], -pair[0]


def product(a, b):
    corners = [x * y for x in a for y in b]
    return min(corners) // UNIT, -(-max(corners) // UNIT)


def quotient(a, b):
    if b[0] <= 0:
        raise ValueError("nonpositive denominator")
    return min(x * UNIT // y for x in a for y in b), -min(
        -x * UNIT // y for x in a for y in b
    )


def square(pair):
    lo, hi = pair
    return (0 if lo <= 0 <= hi else min(lo * lo, hi * hi) // UNIT), -(
        -max(lo * lo, hi * hi) // UNIT
    )


def paired_sum(left, right, k, offset=0):
    # Cauchy product, with a tight diagonal bound for repeated factors.
    return add(
        *(
            square(left[i])
            if left is right and i == k - i
            else product(left[i], right[k - i])
            for i in range(offset, k + 1 - offset)
        )
    )


class Series(tuple):
    """Truncated power series with a common degree for each operation."""

    def fixed(self, n):
        if isinstance(n, Series):
            return n
        return Series([(n * UNIT,) * 2] + [ZERO] * (len(self) - 1))

    def __neg__(self):
        return Series(neg(a) for a in self)

    def __add__(self, other):
        return Series(add(a, b) for a, b in zip(self, self.fixed(other), strict=True))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        other = self.fixed(other)
        return Series(paired_sum(self, other, k) for k in range(len(self)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        # Compare powers in quotient * denominator = numerator.
        other = self.fixed(other)
        out = []
        for k, value in enumerate(self):
            known = add(*(product(out[i], other[k - i]) for i in range(k)))
            out.append(quotient(add(value, neg(known)), other[0]))
        return Series(out)

    def sqrt(self):
        # Compare powers in root^2 = radicand.
        lo, hi = self[0]
        if lo <= 0:
            raise ValueError("nonpositive radicand")
        out = [(isqrt(UNIT * lo), isqrt(UNIT * hi - 1) + 1)]
        for k in range(1, len(self)):
            known = paired_sum(out, out, k, 1)
            out.append(quotient(add(self[k], neg(known)), add(out[0], out[0])))
        return Series(out)


def flow(state, moments, k):
    m, n, p, a, b = (Series([v] + [ZERO] * (k - 1)) for v in moments)
    _, q, x, y = state[:4]
    edge = x + 2 * y
    r, heat = -edge, sum(state[4:9])
    if k == 1:
        # Intersect value arguments with physical signs for F itself.
        # Higher derivatives use the smooth compression extension.
        def clamp(s):
            return Series([tuple(max(j, 0) for j in s[0])])

        r, heat = clamp(r), clamp(heat)
    c = 1 + heat
    mach = (3 * r + (9 * (r * r) + 16).sqrt()) / 4
    push = mach * r
    ratio = (mach * mach - 1) / (mach * mach + 2)
    det = m * p - n * n
    spring = a * q + b * (q * q) * q
    # The integer rows are four times the four velocity probes.
    channels = ((4, 4), (4, 8), (4, 5), (0, 4))

    def component(v, w):
        def projection(j):
            return (
                sum(i[0] * i[j] for i in channels) * v
                + sum(i[1] * i[j] for i in channels) * w
            ) / 16

        return (
            (v + 2 * w) * push
            - c * (projection(0) * x + projection(1) * y)
            - w * spring
        ) / det

    return (
        x,
        y,
        component(p, -n),
        component(-n, m),
        *(c * (s * s) for s in (x + y, edge, x + 5 * y / 4, y)),
        push * r * ratio / 2,
        mach * ratio,
        push * edge + r * (1 + push) / 2,
    )


def coefficients(raw, moments, degree):
    """Bound the real time coefficients, including at the initial instant."""
    state = [Series([dyadic(v)]) for v in coarse.boxes(raw)]
    for k in range(1, degree + 1):
        rates = flow(state, moments, k)
        state = [
            Series((*z, quotient(d[-1], (k * UNIT,) * 2)))
            for z, d in zip(state, rates, strict=True)
        ]
    return state


def verify(data, trace, result):
    """Return the coarse accelerations after proving the sharper enclosures."""
    accel = coarse.verify(data, trace)
    if accel[1][1] >= 0:
        raise ValueError("strictly negative edge acceleration required")
    # v_edge(0)=0, so it is compressing for t>0. Each loss is nonnegative.
    # Along the true solution the clipped field equals its smooth extension
    # even at t=0. A box containing that solution may straddle the switch.
    n = data["steps"]
    if type(result.get("order")) is not int or result["order"] != 3:
        raise ValueError("wrong Taylor order")
    for key in ("steps", "alpha", "bits", "time", "step", "moments", "panelSha256"):
        if json.dumps(result.get(key)) != json.dumps(data[key]):
            raise ValueError(f"mismatched {key}")
    if len(result["frames"]) != 17 or len(result["endpoints"]) != n:
        raise ValueError("wrong number of Taylor records")
    exact = coarse.moments(data["alpha"])
    coeff = [dyadic(v) for v in exact]
    h = F(1, 4 * n)
    powers = [dyadic((h**i,) * 2) for i in (1, 2, 3)]
    left = coarse.START
    coarse.check_frame(result["frames"][0], left, exact)
    for i, (line, right) in enumerate(
        zip(trace.splitlines(), result["endpoints"], strict=True), 1
    ):
        _, window, _ = json.loads(line)
        start = coefficients(left, coeff, 2)
        swept = coefficients(window, coeff, 3)
        for key, u, v, new in zip(
            coarse.KEYS, start, swept, coarse.boxes(right), strict=True
        ):
            # The Lagrange remainder is evaluated component by component,
            # so no common intermediate time for all coordinates is needed.
            terms = (u[1], u[2], v[3])
            lo, hi = add(
                u[0], *(product(t, p) for t, p in zip(terms, powers, strict=True))
            )
            if not new[0] * UNIT <= lo <= hi <= new[1] * UNIT:
                raise ValueError(f"invalid Taylor enclosure at endpoint {i} for {key}")
        if i % (n // 16) == 0:
            coarse.check_frame(result["frames"][i * 16 // n], right, exact)
        left = right
    return accel


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    result = json.loads((directory / "precision.json").read_text(encoding="ascii"))
    verify(
        json.loads((directory / "duo.json").read_text(encoding="ascii")),
        (directory / "panels.jsonl").read_bytes(),
        result,
    )
    final = result["frames"][-1]
    gap = max(map(abs, final["balance"]))
    print(
        f"Taylor check passed for {result['steps']} steps and alpha={result['alpha']}."
    )
    print("Final maximum absolute balance (ticks)", gap)
    print(
        "Final smallest cumulative loss lower bound (ticks)",
        min(final[k][0] for k in coarse.KEYS[4:9]),
    )
