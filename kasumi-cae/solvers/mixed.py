"""Interval simulation of three coupled coordinates in an infinite material space.

The time equations are packedMixed in medium_mixed_panel.lean. The inlet
reads both the shear and the transverse motion. The control removes the
transverse component from both the load and its conjugate velocity.
"""

import argparse
import hashlib
import io
import json
from fractions import Fraction as Q
from pathlib import Path

from . import duo, material_step
from .medium import ZERO, ticks
from .ribbon import ribbon_error, tail_mass
from .sweep_box import BITS, ONE, Box

KEYS = ("a", "b", "h", "x", "y", "c", *duo.KEYS[4:])
START = (ZERO,) * len(KEYS)


def _reading(state, coeff):
    return coeff[1] * state[3] + coeff[2] * state[4] + coeff[5] * state[5]


def rates(state, coeff):
    m, n, l, A, B, k, U = coeff
    _, b, _, x, y, c = state[:6]
    u = _reading(state, coeff)
    r = -u + U
    # A growing trial box can cross the branch point long before its
    # enclosure iteration stops. Fail immediately on such a time step.
    if isinstance(r, Box) and r.lo <= 0:
        raise ArithmeticError(
            "圧縮の継続を保証できません。時間刻みか終端時刻を小さくしてください。"
        )
    r = r.positive_part()
    mach = (3 * r + (9 * r**2 + 16).sqrt()) / 4
    p = mach * r
    ratio = (mach**2 - 1) / (mach**2 + 2)
    g = 1 + sum(state[6:11], ZERO).positive_part()
    spring = A * b + B * b**2 * b
    det = m * l - n**2
    if det.lo <= 0:
        raise ArithmeticError("慣性行列の正定値性が未確認です")
    dx = (
        -g * ((3 * l - 17 * n / 4) * x + (17 * l / 4 - 121 * n / 16) * y) + n * spring
    ) / det
    dy = (
        p
        - (
            g * ((17 * m / 4 - 3 * n) * x + (121 * m / 16 - 17 * n / 4) * y)
            + m * spring
        )
        / det
    )
    # k = 0 is reserved for the two-coordinate experiment.
    return (
        x,
        y,
        c,
        dx,
        dy,
        p if k.lo > 0 else p * 0,
        *(g * w**2 for w in (x + y, x + 2 * y, x + 5 * y / 4, y)),
        p * r * ratio / 2,
        mach * ratio,
        p * u + r * (1 + p) / 2,
    )


def radii(q, modes):
    """Bounds relative to the lower midpoint ticks and the N-strip profile."""
    a, b, h = q
    # mixed_errors for position and velocity with the exact truncated profile.
    err = ribbon_error(modes).hi
    slope = 32 * (ONE >> (modes * (modes + 1))) if modes * (modes + 1) <= BITS else 1

    def upper(x):
        return (abs(h.mid) * x + ONE - 1) // ONE

    return max(a.rad + 2 * b.rad, h.rad + upper(err)), max(
        2 * b.rad, 32 * h.rad + upper(slope)
    )


def record(state, coeff, modes):
    _, b, _, x, y, c = state[:6]
    e = duo.energy((ZERO, b, x, y), coeff[:5]) + coeff[5] * c**2 / 2
    defect = e + sum(state[6:12], ZERO) - state[12]
    if not defect.lo <= 0 <= defect.hi:
        raise ArithmeticError("物理仕事と加熱の収支が閉じていません")
    pos, grad = radii(state[:3], modes)
    vel, rate = radii(state[3:6], modes)
    u = _reading(state, coeff)
    r = (coeff[6] - u).positive_part()
    p = (3 * r + (9 * r**2 + 16).sqrt()) * r / 4
    return dict(
        zip(
            (*KEYS, "mechanical", "balance", "reading", "pressure"),
            ticks((*state, e, defect, u, p)),
            strict=True,
        ),
        positionRadius=pos,
        velocityRadius=vel,
        gradientRadius=grad,
        rateGradientRadius=rate,
    )


def case(steps, modes, duration, coeff, trace):
    dt = Box.of(duration / steps)
    witness = hashlib.sha256()
    coarse = fine = START
    frames = [record(fine, coeff, modes)]
    floor = coeff[-1].hi
    for i in range(1, steps + 1):
        window, end = material_step.panel(coarse, dt, coeff, rates, len(KEYS))
        material_step.replay(coarse, dt, window, end, coeff, rates, len(KEYS))
        # Cumulative heat is nonnegative from the five rate laws. Strict
        # compression everywhere permits the smooth extension used by the jet.
        floor = min(floor, (coeff[-1] - _reading(window, coeff)).lo)
        if floor <= 0:
            raise ArithmeticError(f"第{i}区間で圧縮の継続を保証できません")
        fine = material_step.taylor(
            fine, window, dt, coeff, rates, rates(window, coeff)
        )
        if any(a.hi < b.lo or b.hi < a.lo for a, b in zip(fine, end, strict=True)):
            raise ArithmeticError(f"第{i}区間の二つの終点評価が交わりません")
        line = (
            json.dumps(
                [i, ticks(window), ticks(end), ticks(fine)], separators=(",", ":")
            )
            + "\n"
        ).encode("ascii")
        witness.update(line)
        if trace is not None:
            trace.write(line)
        if i % (steps // 16) == 0:
            frames.append(record(fine, coeff, modes))
        coarse = end
    return {
        "frames": frames,
        "digest": witness.hexdigest(),
        "coeff": ticks(coeff),
        "closingLower": floor,
        "coarseFinal": record(coarse, coeff, modes),
    }


def run(steps=512, modes=5, mach=Q(2), duration=Q(1, 32), *, trace=None):
    """Both runs start from a quiescent undeformed lake. Time is nondimensional."""
    if type(steps) is not int or steps <= 0 or steps % 16:
        raise ValueError("時間区間数は16の正の倍数です")
    if type(modes) is not int or modes < 0:
        raise ValueError("描画用のモード数は非負整数です")
    if (
        type(mach) not in (int, Q)
        or mach <= 1
        or type(duration) not in (int, Q)
        or duration <= 0
    ):
        raise ValueError("入射マッハ数は1超、終端時刻は正の有理数です")
    M = Q(mach)
    U = Box.of(2 * (M**2 - 1) / (3 * M))
    data = {
        "bits": BITS,
        "mach": str(M),
        "time": str(duration),
        "steps": steps,
        "modes": modes,
    }
    mass = tail_mass()
    if mass.lo <= 0:
        raise ArithmeticError("横運動の質量下限を確認できません")
    for label, k in (("active", mass), ("control", ZERO)):
        data[label] = case(steps, modes, Q(duration), (*duo.moments(), k, U), trace)
    return data


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--steps", type=int, default=512)
    p.add_argument("--modes", type=int, default=5)
    p.add_argument("--mach", type=Q, default=Q(2))
    p.add_argument("--time", type=Q, default=Q(1, 32))
    p.add_argument("--out", type=Path, default=Path("build/mixed"))
    args = p.parse_args()
    trace = io.BytesIO()
    data = run(args.steps, args.modes, args.mach, args.time, trace=trace)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "panels.jsonl").write_bytes(trace.getvalue())
    (args.out / "mixed.json").write_text(encode(data), encoding="ascii")


if __name__ == "__main__":
    main()
