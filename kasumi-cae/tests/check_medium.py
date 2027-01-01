"""Check the submitted 512-step trace using independent rational intervals.

No imports from solvers. Use exact rational products and quotients, a
separate identity for pi and 192-bit rational brackets for the square roots.
"""

import hashlib
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def plus(*args):
    return sum(x[0] for x in args), sum(x[1] for x in args)


def times(*args):
    result = (1, 1)
    for pair in args:
        corners = [a * b for a in result for b in pair]
        result = min(corners), max(corners)
    return result


def by(k, x):
    return times((k, k), x)


def div(x, y):
    if y[0] <= 0:
        raise ValueError("nonpositive denominator")
    return times(x, (F(1) / y[1], F(1) / y[0]))


def square(x):
    a, b = x
    return (0 if a <= 0 <= b else min(a * a, b * b)), max(a * a, b * b)


def root(x):
    def endpoint(t, upper):
        scale = 2**192
        v = F(isqrt(int(t * scale**2)), scale)
        return v + F(1, scale) if upper and v * v != t else v

    return endpoint(x[0], False), endpoint(x[1], True)


def coefficients():
    # atan(1/2)+atan(1/3)=pi/4 by the tangent addition formula.
    def angle(n):
        a = sum(F((-1) ** i, n ** (2 * i + 1) * (2 * i + 1)) for i in range(66))
        return a, a + F(1, 133 * n**133)

    pi = by(4, plus(angle(2), angle(3)))
    return (
        plus((F(117, 5),) * 2, by(F(2879, 48 * 1792), pi)),
        by(F(7, 160), pi),
        by(F(731, 20160), pi),
    )


def slopes(y, coeff):
    m, a, b = coeff
    q, v = y[:2]
    r = (max(0, -v[1]), max(0, -v[0]))
    mach = by(F(1, 4), plus(by(3, r), root(plus(by(9, square(r)), (16, 16)))))
    push = times(mach, r)
    ratio = div(plus(square(mach), (-1, -1)), plus(square(mach), (2, 2)))
    total = plus(*y[2:7])
    gain = (1 + max(0, total[0]), 1 + max(0, total[1]))
    acceleration = div(
        plus(
            push,
            by(-30, times(gain, v)),
            by(-1, times(a, q)),
            by(-1, times(b, square(q), q)),
        ),
        m,
    )
    losses = [by(i * i, times(gain, square(v))) for i in (1, 2, 3, 4)]
    shock = by(F(1, 2), times(push, r, ratio))
    rev = times(mach, ratio)
    source = plus(times(push, v), by(F(1, 2), times(r, plus((1, 1), push))))
    return v, acceleration, *losses, shock, rev, source


def verify(data, trace):
    def decode(entries):
        if len(entries) != 9 or any(
            type(a) is not int or type(b) is not int or a > b for a, b in entries
        ):
            raise ValueError("invalid state")
        return [(F(a, scale), F(b, scale)) for a, b in entries]

    main = data["main"]
    if (main["bits"], main["gain"], main["steps"], main["rigid"], data["time"]) != (
        112,
        1,
        512,
        True,
        "1/2",
    ):
        raise ValueError("wrong model or horizon")
    if hashlib.sha256(trace).hexdigest() != main["panelSha256"]:
        raise ValueError("panel digest")
    scale = 2**112
    h = F(1, 1024)
    coef = coefficients()
    for pair, (a, b) in zip(main["moments"], coef, strict=True):
        if not pair[0] <= a * scale <= b * scale <= pair[1]:
            raise ValueError("moment bracket")
    x = [(1, 1)] + [(0, 0)] * 8
    rows = trace.splitlines()
    if len(rows) != 512:
        raise ValueError("missing step")
    for i, row in enumerate(rows, 1):
        j, window, end = json.loads(row)
        if i != j:
            raise ValueError("order")
        u, z = decode(window), decode(end)
        d = slopes(u, coef)
        for left, rate, open_box, right in zip(x, d, u, z, strict=True):
            low, high = plus(left, times((0, h), rate))
            if not open_box[0] < low <= high < open_box[1]:
                raise ValueError(f"step {i} can leave the open box")
            low, high = plus(left, by(h, rate))
            if not right[0] <= low <= high <= right[1]:
                raise ValueError(f"endpoint {i} outside its enclosure")
        if i % 32 == 0:
            f = main["frames"][i // 32]
            keys = (
                "height",
                "velocity",
                "drag",
                "fluid",
                "solid",
                "slip",
                "shock",
                "rev",
                "input",
            )
            if [f[key] for key in keys] != end:
                raise ValueError("frame mismatch")
            for k, band in zip(
                ("surfaceRadius", "velocityRadius"), end[:2], strict=True
            ):
                if f[k] != 2 * ((band[1] - band[0] + 1) // 2):
                    raise ValueError("field radius")
        x = z


if __name__ == "__main__":
    out = Path(sys.argv[1])
    verify(
        json.loads((out / "medium.json").read_text()),
        (out / "panels.jsonl").read_bytes(),
    )
    print("Independent rational enclosure check passed for 512 steps.")
