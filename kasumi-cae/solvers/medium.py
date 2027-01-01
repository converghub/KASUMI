"""Interval replay of the quadratic lake mode from medium_reduction.lean.

From kasumi-cae run build/runtime/bin/python -B -m solvers.medium.
The estimates are for one regularized material coordinate. The integrals,
arithmetic and generated panels are checked outside the Lean kernel.
"""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

from .medium_view import page
from .sweep_box import BITS, ONE, Box

ZERO = Box.of(0)
START = (Box.of(1),) + (ZERO,) * 8
KEYS = ("height", "velocity", "drag", "fluid", "solid", "slip", "shock", "rev", "input")


def arctan_inv(n):
    """Two adjacent alternating sums for atan(1/n), n >= 2."""
    s = sum((Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(32)), Q())
    return Box(Box.of(s).lo, Box.of(s + Q(1, 65 * n**65)).hi)


def moments(rigid=True):
    """Moments of a solid ball of radius 1/4 centered at (-1/2,-1/2,0).

    Machin's identity for pi. For a centered ball the x-coordinate density
    is proportional to r^2-x^2. Water contributes one extra unit everywhere
    below y=0 including the ball, then the ball contributes one more.
    """
    volume = (16 * arctan_inv(5) - 4 * arctan_inv(239)) / 48
    r, c = Q(1, 4), Q(-1, 2)
    x2 = c * c + r * r / 5
    x4 = c**4 + 6 * c * c * r * r / 5 + 3 * r**4 / 35
    mass = 1 + Box.of(6 * (2 + Q(4, 3) + Q(2, 5))) + volume * Box.of(1 + 2 * x2 + x4)
    shear = volume if rigid else ZERO
    return mass, shear * Box.of(8 * x2), shear * Box.of(Q(64, 3) * x4)


def rates(y, coeff, gain):
    """All observations are linear in velocity with weights 1,2,3,4."""
    m, a, b = coeff
    q, v = y[:2]
    r = (-v).positive_part()
    mach = (3 * r + (9 * r**2 + 16).sqrt()) / 4
    p = mach * r
    ratio = (mach**2 - 1) / (mach**2 + 2)
    shock = p * r * ratio / 2
    rev = mach * ratio
    supply = p * v + r * (1 + p) / 2
    factor = 1 + gain * sum(y[2:7], ZERO).positive_part()
    dv = (p - factor * (30 * v) - (a * q + b * (q**2) * q)) / m
    return (v, dv, *(factor * (i * v) ** 2 for i in range(1, 5)), shock, rev, supply)


def energy(y, coeff):
    """Remove the fixed pressure offset, common to both endpoints."""
    m, a, b = coeff
    q, v = y[:2]
    return m * (v**2) / 2 + a * (q**2) / 2 + b * ((q**2) ** 2) / 4


def advance(x, t, d):
    return tuple(a + t * w for a, w in zip(x, d, strict=True))


def inside(x, u):
    return len(x) == len(u) == len(KEYS) and all(
        b.lo < a.lo and a.hi < b.hi for a, b in zip(x, u, strict=True)
    )


def panel(x, h, coeff, gain):
    """Enclose the entire step in an open box, adapting padding by component."""
    span = Box(0, h.hi)
    window = x
    for _ in range(24):
        derivative = rates(window, coeff, gain)
        swept = advance(x, span, derivative)
        if inside(swept, window):
            return window, advance(x, h, derivative)
        # At least one free tick on each face, even in the exact rest run.
        padding = [max(1, (h * d).mag // 8) for d in derivative]
        window = tuple(
            Box(a.lo - k, a.hi + k) for a, k in zip(swept, padding, strict=True)
        )
    raise ArithmeticError(
        "時間区間の包含検査に失敗しました。時間刻みを小さくしてください。"
    )


def replay(x, h, window, v, coeff, gain):
    """Recheck a submitted box independently of the iteration that chose it."""
    if h.lo <= 0 or not inside(x, window):
        raise ValueError("時間刻み、または始点の包含が不正です")
    d = rates(window, coeff, gain)
    if not inside(advance(x, Box(0, h.hi), d), window):
        raise ValueError("区間内で状態が検査範囲から外れる可能性があります")
    end = advance(x, h, d)
    if len(v) != len(KEYS) or any(
        (a.lo, a.hi) != (b.lo, b.hi) for a, b in zip(end, v, strict=True)
    ):
        raise ValueError("終点の区間が再計算と一致しません")


def ticks(x):
    return [[a.lo, a.hi] for a in x]


def record(y, coeff):
    delta = energy(y, coeff) - energy(START, coeff)
    defect = delta + sum(y[2:8], ZERO) - y[8]
    if not defect.lo <= 0 <= defect.hi:
        raise ArithmeticError("エネルギー収支がゼロを含みません")
    return dict(
        zip(
            (*KEYS, "mechanicalChange", "balance"),
            ticks((*y, delta, defect)),
            strict=True,
        ),
        surfaceRadius=2 * y[0].rad,
        velocityRadius=2 * y[1].rad,
    )


def run(steps=512, *, rigid=True, gain=1, trace=None):
    """Advance to time 1/2, retaining 17 evenly spaced observations."""
    if type(steps) is not int or steps < 16 or steps % 16:
        raise ValueError("ステップ数には16の正の倍数を指定してください")
    if type(gain) is not int or gain < 0 or type(rigid) is not bool:
        raise ValueError("熱帰還には非負整数、剛性の有無には真偽値を指定してください")
    coeff = moments(rigid)
    h = Box.of(Q(1, 2 * steps))
    x = START
    frames = [record(x, coeff)]
    witness = hashlib.sha256()
    for step in range(1, steps + 1):
        u, y = panel(x, h, coeff, gain)
        replay(x, h, u, y, coeff, gain)
        data = json.dumps([step, ticks(u), ticks(y)], separators=(",", ":")) + "\n"
        witness.update(data.encode("ascii"))
        if trace is not None:
            trace.write(data)
        if step % (steps // 16) == 0:
            frames.append(record(y, coeff))
        x = y
    return {
        "steps": steps,
        "rigid": rigid,
        "gain": gain,
        "bits": BITS,
        "moments": ticks(coeff),
        "step": ticks([h])[0],
        "frames": frames,
        "panelSha256": witness.hexdigest(),
    }


def study(trace=None):
    tests = [run(n) for n in (32, 128)]
    fine = run(512, trace=trace)
    control = run(512, rigid=False)
    return {
        "model": "quadratic-shear",
        "time": "1/2",
        "main": fine,
        "control": control,
        "refinement": [
            {
                "steps": r["steps"],
                "last": r["frames"][-1],
                "panelSha256": r["panelSha256"],
            }
            for r in tests
        ],
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=Path("build/lake"))
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "panels.jsonl").open("w", encoding="ascii") as trace:
        result = study(trace)
    (args.out / "medium.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="ascii"
    )
    (args.out / "medium.html").write_text(page(result), encoding="utf-8")
    last = result["main"]["frames"][-1]
    for k in (*KEYS, "balance"):
        print(k, *(f"{i / ONE:.10g}" for i in last[k]))
    print("surface error <=", last["surfaceRadius"] / ONE)


if __name__ == "__main__":
    main()
