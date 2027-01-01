"""Validated time panels for the two-coordinate material lake.

From kasumi-cae run build/runtime/bin/python -B -m solvers.duo.
The force law is twinField from medium_duo_law.lean. Numerical intervals
and the reduction of volume integrals to constants are external to Lean.
"""

import argparse
import hashlib
import io
import json
from fractions import Fraction as Q
from pathlib import Path

from .medium import ZERO, advance, arctan_inv, ticks
from .medium import moments as lake_moments
from .sweep_box import BITS, ONE, Box

KEYS = ("a", "b", "x", "y", "drag", "fluid", "solid", "slip", "shock", "rev", "input")
START = (ZERO, Box.of(1)) + (ZERO,) * 9


def moments(alpha=0):
    """The three inertia entries, then linear and cubic shear stiffness.

    The two displacement profiles are 1 and 1 + z². The original lake
    inertia already includes one unit of added inertia on the second mode.
    """
    if type(alpha) is not int or alpha < 0:
        raise ValueError("追加慣性には非負整数を指定してください")
    v = (16 * arctan_inv(5) - 4 * arctan_inv(239)) / 48
    m, a, b = lake_moments()
    return 12 + v + alpha, 16 + v * Box.of(Q(101, 80)), m - 1 + alpha, a, b


def rates(state, coeff):
    """Drag at center, fluid at edge, solid at z=−1/2, edge minus center."""
    m00, m01, m11, k_linear, k_cubic = coeff
    det = m00 * m11 - m01**2
    if det.lo <= 0:
        raise ArithmeticError("慣性行列の正定値性を確認できません")
    _, b, x, y = state[:4]
    center, edge, solid = x + y, x + 2 * y, x + 5 * y / 4
    r = (-edge).positive_part()
    mach = (3 * r + (9 * r**2 + 16).sqrt()) / 4
    p = mach * r
    ratio = (mach**2 - 1) / (mach**2 + 2)
    shock = p * r * ratio / 2
    rev = mach * ratio
    supply = p * edge + r * (1 + p) / 2
    c = 1 + sum(state[4:9], ZERO).positive_part()
    # Multiply the adjugate into the constant channel Gram matrix
    # ((3, 17/4), (17/4, 121/16)) before substituting the velocity box.
    # Otherwise correlated terms in the two forces lose cancellation.
    spring = k_linear * b + k_cubic * (b**2) * b
    dx = (
        (m11 - 2 * m01) * p
        - c * ((3 * m11 - 17 * m01 / 4) * x + (17 * m11 / 4 - 121 * m01 / 16) * y)
        + m01 * spring
    ) / det
    dy = (
        (2 * m00 - m01) * p
        - c * ((17 * m00 / 4 - 3 * m01) * x + (121 * m00 / 16 - 17 * m01 / 4) * y)
        - m00 * spring
    ) / det
    return (
        x,
        y,
        dx,
        dy,
        *(c * s**2 for s in (center, edge, solid, y)),
        shock,
        rev,
        supply,
    )


def energy(state, coeff):
    """The pressure offset cancels in the energy change."""
    _, b, x, y = state[:4]
    m00, m01, m11, k_linear, k_cubic = coeff
    kinetic = (m00 * x**2 + 2 * m01 * x * y + m11 * y**2) / 2
    return kinetic + k_linear * b**2 / 2 + k_cubic * (b**2) ** 2 / 4


def inside(x, u):
    return len(x) == len(u) == len(KEYS) and all(
        b.lo < a.lo and a.hi < b.hi for a, b in zip(x, u, strict=True)
    )


def panel(x, h, coeff):
    """Enclose the full swept step in the strict interior of a trial box."""
    span = Box(0, h.hi)
    window = x
    for _ in range(24):
        d = rates(window, coeff)
        swept = advance(x, span, d)
        if inside(swept, window):
            return window, advance(x, h, d)
        padding = [max(1, (h * w).mag // 8) for w in d]
        window = tuple(
            Box(a.lo - k, a.hi + k) for a, k in zip(swept, padding, strict=True)
        )
    raise ArithmeticError(
        "時間区間の包含検査に失敗しました。時間刻みを小さくしてください。"
    )


def replay(x, h, window, v, coeff):
    if h.lo <= 0 or not inside(x, window):
        raise ValueError("時間刻み、または始点の包含が不正です")
    d = rates(window, coeff)
    if not inside(advance(x, Box(0, h.hi), d), window):
        raise ValueError("区間内で状態が検査範囲から外れる可能性があります")
    if ticks(advance(x, h, d)) != ticks(v):
        raise ValueError("終点の区間が再計算と一致しません")


def record(state, coeff):
    a, b, x, y = state[:4]
    delta = energy(state, coeff) - energy(START, coeff)
    defect = delta + sum(state[4:10], ZERO) - state[10]
    if not defect.lo <= 0 <= defect.hi:
        raise ArithmeticError("エネルギー収支がゼロを含みません")
    return dict(
        zip(
            (
                *KEYS,
                "center",
                "edge",
                "centerVelocity",
                "edgeVelocity",
                "mechanicalChange",
                "balance",
            ),
            ticks((*state, a + b, a + 2 * b, x + y, x + 2 * y, delta, defect)),
            strict=True,
        ),
        surfaceRadius=a.rad + 2 * b.rad,
        velocityRadius=x.rad + 2 * y.rad,
    )


def run(panels=512, alpha=0, *, trace=None):
    """Advance to t=1/4. Each optional JSONL row gives step, open box and endpoint.

    All pairs and radii are integer ticks on the 2**(-bits) grid. The
    surface and velocity radii bound every lateral coordinate |z| <= 1
    when each modal coefficient is represented by its lower midpoint tick.
    """
    if type(panels) is not int or panels < 16 or panels % 16:
        raise ValueError("ステップ数には16の正の倍数を指定してください")
    coeff = moments(alpha)
    h = Box.of(Q(1, 4 * panels))
    x = START
    frames = [record(x, coeff)]
    witness = hashlib.sha256()
    for step in range(1, panels + 1):
        u, y = panel(x, h, coeff)
        replay(x, h, u, y, coeff)
        data = json.dumps([step, ticks(u), ticks(y)], separators=(",", ":")) + "\n"
        witness.update(data.encode("ascii"))
        if trace is not None:
            trace.write(data)
        if step % (panels // 16) == 0:
            frames.append(record(y, coeff))
        x = y
    return {
        "steps": panels,
        "alpha": alpha,
        "time": "1/4",
        "bits": BITS,
        "moments": ticks(coeff),
        "step": ticks([h])[0],
        "frames": frames,
        "panelSha256": witness.hexdigest(),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=Path("build/duo"))
    p.add_argument("--alpha", type=int, default=0)
    p.add_argument("--panels", type=int, default=512)
    args = p.parse_args()
    # A rejected run must not truncate the previous trace.
    trace = io.StringIO()
    result = run(args.panels, args.alpha, trace=trace)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "panels.jsonl").write_bytes(trace.getvalue().encode("ascii"))
    (args.out / "duo.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="ascii"
    )
    last = result["frames"][-1]
    print("Approximate display of exact tick intervals in duo.json")
    for k in ("center", "edge", *KEYS[4:9], "balance"):
        print(k, *(f"{i / ONE:.10g}" for i in last[k]))
    print("surface radius", last["surfaceRadius"] / ONE)


if __name__ == "__main__":
    main()
