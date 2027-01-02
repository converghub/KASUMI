"""Numerical experiment for the compressible lake in medium_axial.lean.

RK4 advances three material coordinates with ordinary mass and seven
ledger entries. The constraints are sampled at every step endpoint.
Floating-point samples and their energy residuals carry no error enclosure.
"""

import argparse
import json
import math
from pathlib import Path

from .mixed import KEYS
from .ribbon import tail_mass
from .sweep_box import ONE

# The ball adds one unit of density above the water background. Its
# axial moments E[X²], E[X⁴] follow from area π(1/16 - (X+1/2)²).
_VOLUME = math.pi / 48
_X2, _X4 = 21 / 80, 731 / 8960
MASS_A = (12 / 5 + _VOLUME * _X4) / 4
MASS_B = 112 / 5 + _VOLUME * (1 + 2 * _X2 + _X4)
START = (0.0,) * len(KEYS)

# Positive half of the 12-point Gauss-Legendre rule. Transform to the
# solid's axial interval [-3/4,-1/4] and include the disk area and dX.
_BALL = tuple(
    (-0.5 + sign * node / 4, weight * math.pi * (1 - node * node) / 64)
    for node, weight in (
        (0.12523340851146891547, 0.24914704581340278500),
        (0.36783149899818019375, 0.23349253653835480876),
        (0.58731795428661744730, 0.20316742672306592175),
        (0.76990267419430468704, 0.16007832854334622633),
        (0.90411725637047485668, 0.10693932599531843096),
        (0.98156063424671925069, 0.04717533638651182719),
    )
    for sign in (-1, 1)
)


def _cube(a):
    """Integral of J + 1/J - 2 and its derivative for J=1+aX."""
    if not abs(a) < 1:
        raise ArithmeticError("体積比が正ではありません。時間刻みを小さくしてください")
    s = a * a
    if abs(a) < 0.125:
        # Avoid cancellation in atanh(a)/a - 1. The remainder after
        # a^20 is bounded by 8*s^11/(23*(1-s)) in the energy.
        v = d = 0.0
        for i in range(20, 0, -2):
            v = v * s + 1 / (i + 1)
            d = d * s + i / (i + 1)
        return 8 * s * v, 8 * a * d
    f = math.atanh(a) / a
    return 8 * (f - 1), 8 * (1 / (1 - s) - f) / a


def potential(a, b):
    """Return V-16, ∂a V, ∂b V. The transverse strips miss the solid."""
    v, da = _cube(a)
    db = 0.0
    for z, w in _BALL:
        delta = a * z
        J = 1 + delta
        j = math.cbrt(J)
        j2 = j * j
        # j² - 1 and I - 3j² in factored form near the unloaded state.
        e = delta * (j + 1) / (j2 + j + 1)
        shear = 4 * z * z * b
        I = J * J + 2 + shear * b
        excess = e * e * (j2 + 2) + shear * b
        v += w * I * excess / 3
        da += w * 2 * z * (J * excess + I * e * (j2 + 1) / j) / 3
        db += w * 2 * shear * (excess + I) / 3
    return v, da, db


def inlet(wind, x, y, c):
    u = MASS_A * x + MASS_B * y + c
    r = max(wind - u, 0.0)
    mach = (3 * r + math.sqrt(9 * r * r + 16)) / 4
    p = mach * r
    # 2*(mach²-1) = 3*p. The ratio stays accurate at valve closure.
    ratio = p / (p + 2)
    return u, p, p * r * ratio / 2, mach * ratio, p * u + r * (1 + p) / 2


def rates(state, wind):
    a, b, _, x, y, c = state[:6]
    _, p, shock, rev, supply = inlet(wind, x, y, c)
    _, da, db = potential(a, b)
    g = 1 + max(sum(state[6:11]), 0.0)
    return (
        x,
        y,
        c,
        p - (g * (3 * x + 17 / 4 * y) + da) / MASS_A,
        p - (g * (17 / 4 * x + 121 / 16 * y) + db) / MASS_B,
        p,
        *(g * w * w for w in (x + y, x + 2 * y, x + 5 / 4 * y, y)),
        shock,
        rev,
        supply,
    )


def _step(state, wind, dt):
    def stage(d, h):
        return tuple(q + h * v for q, v in zip(state, d, strict=True))

    k1 = rates(state, wind)
    k2 = rates(stage(k1, dt / 2), wind)
    k3 = rates(stage(k2, dt / 2), wind)
    k4 = rates(stage(k3, dt), wind)
    return tuple(
        q + dt * (a + 2 * (b + c) + d) / 6
        for q, a, b, c, d in zip(state, k1, k2, k3, k4, strict=True)
    )


def _frame(state, wind, time):
    a, b, _, x, y, c = state[:6]
    stored, _, _ = potential(a, b)
    u, p, *_ = inlet(wind, x, y, c)
    base = stored + (MASS_A * x * x + MASS_B * y * y) / 2
    energy = base + c * c / 2
    heat = sum(state[6:11])
    row = dict(
        zip(KEYS, state, strict=True),
        time=time,
        mechanical=energy,
        reading=u,
        pressure=p,
        balance=energy + heat + state[11] - state[12],
        minJ=1 - abs(a),
        shifted=base + (c - wind) ** 2 / 2 + heat + state[10],
    )
    if not all(map(math.isfinite, row.values())):
        raise ArithmeticError("有限でない数値が生じました")
    return row


def run(steps=4096, mach=2.0, duration=2.0):
    if type(steps) is not int or steps <= 0 or steps % 64:
        raise ValueError("時間区間数は64の正の倍数です")
    if (
        any(
            type(z) not in (int, float) or not math.isfinite(z)
            for z in (mach, duration)
        )
        or mach <= 1
        or duration <= 0
    ):
        raise ValueError("マッハ数は1超、終端時刻は正の有限値です")
    dt = duration / steps
    wind = 2 * (mach - 1 / mach) / 3
    budget = wind * wind / 2
    bound = math.sqrt(3) * wind / 4
    if not math.isfinite(budget) or dt <= 0:
        raise ValueError("計算範囲を超えています")
    state = START
    frames = [_frame(state, wind, 0.0)]
    max_abs_balance = 0.0
    min_j = 1.0
    for i in range(1, steps + 1):
        state = _step(state, wind, dt)
        row = _frame(state, wind, duration * (i / steps))
        if row["shifted"] > budget or abs(row["a"]) > bound:
            raise ArithmeticError(
                f"第{i}段で理論上限を超えました。時間刻みを小さくしてください"
            )
        max_abs_balance = max(max_abs_balance, abs(row["balance"]))
        min_j = min(min_j, row["minJ"])
        if i % (steps // 64) == 0:
            frames.append(row)
    return {
        "method": "RK4 / Gauss-Legendre 12 / binary64",
        "mach": mach,
        "wind": wind,
        "steps": steps,
        "time": duration,
        "massA": MASS_A,
        "massB": MASS_B,
        "tailMass": tail_mass().mid / ONE,
        "budget": budget,
        "amplitudeBound": bound,
        "maxAbsBalance": max_abs_balance,
        "minJ": min_j,
        "frames": frames,
    }


def encode(data):
    return (
        json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/swell"))
    parser.add_argument("--steps", type=int, default=4096)
    parser.add_argument("--mach", type=float, default=2.0)
    parser.add_argument("--time", type=float, default=2.0)
    args = parser.parse_args()
    data = run(args.steps, args.mach, args.time)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "swell.json").write_text(encode(data), encoding="ascii")


if __name__ == "__main__":
    main()
