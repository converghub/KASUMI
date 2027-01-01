"""Verify the two-coordinate observations and full panel chain in rational arithmetic.

Run with python -m tests.check_duo build/duo. No solver code is imported.
The checks concern the finite-dimensional real equations, with a fixed
material geometry and work ports. The checker runs outside the Lean kernel.
"""

import hashlib
import json
import sys
from fractions import Fraction as F
from math import ceil, comb, floor
from pathlib import Path

from tests.check_medium import by, div, plus, root, square, times

SCALE = 1 << 112
KEYS = ("a", "b", "x", "y", "drag", "fluid", "solid", "slip", "shock", "rev", "input")
START = [[0, 0], [SCALE, SCALE]] + [[0, 0]] * 9


def moments(alpha):
    # pi = 6 asin(1/2). Every positive series term is less than 1/4
    # of its predecessor, so one geometric tail bounds the truncation.
    def term(k):
        return F(3 * comb(2 * k, k), (2 * k + 1) * 16**k)

    lower = sum(map(term, range(72)))
    pi = lower, lower + F(4, 3) * term(72)

    # Integrate z^k on the box and the slices of the displaced ball.
    # The latter have area pi*(r^2-u^2), u = z+1/2, |u|<=r.
    def ball(k):
        r = F(1, 4)
        return sum(
            comb(k, j) * F(-1, 2) ** (k - j) * 4 * r ** (j + 3) / ((j + 1) * (j + 3))
            for j in range(0, k + 1, 2)
        )

    def gram(k):
        box = sum(F(12 * comb(k, j), 2 * j + 1) for j in range(k + 1))
        inclusion = sum(comb(k, j) * ball(2 * j) for j in range(k + 1))
        diag = alpha if k != 1 else 0
        return plus((box + diag,) * 2, by(inclusion, pi))

    return gram(0), gram(1), gram(2), by(8 * ball(2), pi), by(F(64, 3) * ball(4), pi)


def slopes(state, coeff):
    m, n, p, a, b = coeff
    _, q, x, y = state[:4]
    center, edge, solid = [plus(x, by(k, y)) for k in (1, 2, F(5, 4))]
    r = tuple(max(0, s) for s in by(-1, edge))
    mach = by(F(1, 4), plus(by(3, r), root(plus(by(9, square(r)), (16, 16)))))
    push = times(r, mach)
    ratio = div(plus(square(mach), (-1, -1)), plus(square(mach), (2, 2)))
    factor = tuple(1 + max(0, s) for s in plus(*state[4:9]))
    # Project the four linear work ports through each adjugate row.
    # Collect velocity coefficients before evaluating the intervals.
    det = plus(times(m, p), by(-1, square(n)))
    spring = plus(times(a, q), times(b, q, square(q)))
    channels = ((1, 1), (1, 2), (1, F(5, 4)), (0, 1))

    def row(v, w):
        def response(i):
            return plus(
                by(sum(t[0] * t[i] for t in channels), v),
                by(sum(t[1] * t[i] for t in channels), w),
            )

        damping = plus(times(response(0), x), times(response(1), y))
        impulse = times(plus(v, by(2, w)), push)
        return div(
            plus(impulse, by(-1, times(factor, damping)), by(-1, times(w, spring))), det
        )

    dx = row(p, by(-1, n))
    dy = row(by(-1, n), m)
    losses = [times(factor, square(w)) for w in (center, edge, solid, y)]
    shock = by(F(1, 2), times(r, push, ratio))
    rev = times(mach, ratio)
    supply = plus(times(push, edge), by(F(1, 2), times(r, plus((1, 1), push))))
    return x, y, dx, dy, *losses, shock, rev, supply


def change(state, coeff):
    m, n, p, a, b = coeff
    _, q, x, y = state[:4]
    # The untranslated profile has unit amplitude at rest.
    return plus(
        by(F(1, 2), times(m, square(x))),
        times(n, x, y),
        by(F(1, 2), times(p, square(y))),
        by(F(1, 2), times(a, plus(square(q), (-1, -1)))),
        by(F(1, 4), times(b, plus(square(square(q)), (-1, -1)))),
    )


def decode(pair):
    if (
        not isinstance(pair, list)
        or len(pair) != 2
        or any(type(v) is not int for v in pair)
        or pair[0] > pair[1]
    ):
        raise ValueError("invalid tick interval")
    return F(pair[0], SCALE), F(pair[1], SCALE)


def boxes(raw):
    if not isinstance(raw, list) or len(raw) != len(KEYS):
        raise ValueError("invalid state dimension")
    return [decode(p) for p in raw]


def enclose(pair, target, name):
    lo, hi = decode(pair)
    if not lo <= target[0] <= target[1] <= hi:
        raise ValueError(f"bad enclosure for {name}")


def check_frame(frame, raw, coeff):
    def radius(i):
        lo, hi = raw[i]
        return (hi - lo + 1) // 2

    state = boxes([frame[k] for k in KEYS])
    if [frame[k] for k in KEYS] != raw:
        raise ValueError("frame mismatch")
    for offset, field, suffix in [(0, "surface", ""), (2, "velocity", "Velocity")]:
        value = frame[field + "Radius"]
        if type(value) is not int or value != radius(offset) + 2 * radius(offset + 1):
            raise ValueError("field radius")
        for k, key in [(1, "center"), (2, "edge")]:
            target = plus(state[offset], by(k, state[offset + 1]))
            if decode(frame[key + suffix]) != target:
                raise ValueError("point observation")
    delta = change(state, coeff)
    enclose(frame["mechanicalChange"], delta, "mechanical change")
    defect = plus(delta, *state[4:10], by(-1, state[10]))
    if not defect[0] <= 0 <= defect[1]:
        raise ValueError("nonzero energy defect")
    enclose(frame["balance"], defect, "balance")


def verify(data, trace):
    """Return bounds on the time derivatives of the four velocity readings.

    Each bound encloses a full panel-wise union. A strictly signed
    interval certifies a monotone reading throughout the entire horizon.
    """
    n, alpha = data["steps"], data["alpha"]
    if (
        type(n) is not int
        or n < 16
        or n % 16
        or type(alpha) is not int
        or alpha < 0
        or type(data["bits"]) is not int
        or data["bits"] != 112
        or data["time"] != "1/4"
        or len(data["frames"]) != 17
    ):
        raise ValueError("wrong model or horizon")
    if hashlib.sha256(trace).hexdigest() != data["panelSha256"]:
        raise ValueError("panel digest")
    h = F(1, 4 * n)
    step = decode(data["step"])
    if step != (F(floor(h * SCALE), SCALE), F(ceil(h * SCALE), SCALE)):
        raise ValueError("wrong step interval")
    coeff = moments(alpha)
    for pair, target in zip(data["moments"], coeff, strict=True):
        enclose(pair, target, "moment")
    rows = trace.splitlines()
    if len(rows) != n:
        raise ValueError("wrong number of panels")
    check_frame(data["frames"][0], START, coeff)
    left = boxes(START)
    accelerations = []
    for i, row in enumerate(rows, 1):
        index, window, end = json.loads(row)
        if type(index) is not int or index != i:
            raise ValueError("panel order")
        domain, right = boxes(window), boxes(end)
        rates = slopes(domain, coeff)
        for old, rate, open_box, new in zip(left, rates, domain, right, strict=True):
            lo, hi = plus(old, times((0, h), rate))
            if not open_box[0] < lo <= hi < open_box[1]:
                raise ValueError(f"step {i} can leave the open box")
            lo, hi = plus(old, by(h, rate))
            if not new[0] <= lo <= hi <= new[1]:
                raise ValueError(f"endpoint {i} outside its enclosure")
        if i % (n // 16) == 0:
            check_frame(data["frames"][i * 16 // n], end, coeff)
        dx, dy = rates[2:4]
        projected = (plus(dx, dy), plus(dx, by(2, dy)), plus(dx, by(F(5, 4), dy)), dy)
        if not accelerations:
            accelerations = list(projected)
        else:
            accelerations = [
                (min(a, c), max(b, d))
                for (a, b), (c, d) in zip(accelerations, projected, strict=True)
            ]
        left = right
    return accelerations


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    data = json.loads((directory / "duo.json").read_text())
    bounds = verify(data, (directory / "panels.jsonl").read_bytes())
    for k, (lo, hi) in zip(
        ("center", "edge", "solid", "difference"), bounds, strict=True
    ):
        # Outward decimal rounding preserves the enclosure in the CLI.
        low = F(floor(10**10 * lo), 10**10)
        high = F(ceil(10**10 * hi), 10**10)
        print(f"{k} acceleration [{low:.10f}, {high:.10f}]")
    print(
        f"Rational enclosure check passed for {data['steps']} steps and alpha={data['alpha']}."
    )
