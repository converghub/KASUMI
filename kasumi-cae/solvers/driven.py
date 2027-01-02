"""Accelerating planar shock, liquid slab and preloaded elastic bar.

The similarity coordinate xi=x/t² is integrated against h=w-W. This fixes
both endpoints, even though the wall location is unknown. A swept enclosure
and interval Taylor remainder cover the ODE, including three quadratures.
The program and its integer arithmetic are outside the Lean kernel.
"""

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from . import material_step
from .medium import ZERO
from .sweep_box import BITS, ONE, Box

DAMPERS = ("damperA", "damperB", "damperC", "damperD")
CHANNELS = ("shock", *DAMPERS)
SAMPLES = 32


def rates(state, K):
    """Return d(W,xi,S,kinetic,internal,smooth compression)/dh."""
    W, xi, S = state[:3]
    Z = S - W**2
    D = 4 * Z + W * (W - 2 * xi)
    dx = Z / D
    R = S / K
    P = R * S / 2
    V = W + 2 * xi
    return (
        0 * W - 1,
        dx,
        S * (W - 2 * xi) / D,
        R * V**2 * dx / 2,
        P * dx,
        P * (-2 * dx + 1),
    )


def _check(state, window):
    W, xi, S = window[:3]
    Z = S - W**2
    # W is known exactly as w-h on the true trajectory. A trial interval
    # can cross zero at the wall. The RHS stays analytic across that point.
    drag = W * (W - 2 * xi)
    D = 4 * Z + drag
    # Near a weak front the trial box can touch Z=0. If W>2ξ>0 and
    # D,S>0 then S increases as W decreases, so Z ≥ Z(left) follows.
    zmin = Z.lo
    if min(xi.lo, (W - 2 * xi).lo, S.lo, D.lo) > 0:
        zmin = max(zmin, (state[2] - state[0] ** 2).lo)
    if min(xi.lo, zmin, (2 * Z + drag).lo, D.lo) <= 0:
        raise ArithmeticError(
            "音速または単調性の境界に達しました。分割数を増やしてください"
        )


def _panel(state, step, K):
    if step.lo <= 0:
        raise ArithmeticError("格子幅が区間演算の分解能を下回りました")
    window, coarse = material_step.panel(state, step, K, rates, len(state))
    _check(state, window)
    tight = material_step.taylor(state, window, step, K, rates, rates(window, K))
    return tuple(
        Box(max(a.lo, b.lo), min(a.hi, b.hi))
        for a, b in zip(coarse, tight, strict=True)
    )


def _rk4(state, step, K):
    def stage(slope, h):
        return tuple(v + h * d for v, d in zip(state, slope, strict=True))

    a = rates(state, K)
    b = rates(stage(a, step / 2), K)
    c = rates(stage(b, step / 2), K)
    d = rates(stage(c, step), K)
    return stage(
        tuple((i + 2 * (j + k) + m) / 6 for i, j, k, m in zip(a, b, c, d, strict=True)),
        step,
    )


def fields(state, K, t):
    """Sample the transverse law F(label,z)=(z*label+label²/2)/8 at z=1/2."""
    W, xi, S = state[:3]
    R = S / K
    label = t**2 * t**2 * R * W
    return {
        "x": xi * t**2,
        "rho": t**2 * R,
        "pressure": t**2 * t**2 * S * R / 2,
        "u": t * (W + 2 * xi),
        "transverse": label * (1 + label) / 16,
        "curl": -(t**2) * R * (1 + 2 * label) / 4,
    }


def _budget(state, K, M, a, t):
    """Cumulative per unit area from t=0+; transverse energy is advected separately.

    Front internal flux is M/2 + rev + shock. Its initial M/2 cancels
    from the split ledger. Compression inside the layer is integrated
    independently with -P dV. The second ledger uses the full gas energy
    and adds only the four receiver losses to avoid counting shock twice.
    """
    _, b, S, kinetic, internal, smooth = state
    P = S**2 / (2 * K)
    t4 = t**2 * t**2
    t6 = t4 * t**2
    q, v = b * t**2, 2 * b * t
    # Water mass 1/8. The unit bar x(y)=1/8+y+q*(1-y) has density 3
    # and effective inertia 3 * integral (1-y)^2 dy = 1. Four distinct
    # resistances and the elastic modulus are matched to the incoming M.
    k = P / (2 * b**2)
    damp = [P * j / (20 * ((2 * b) ** 2) ** 2) for j in range(1, 5)]
    heats = [d * (v**2) ** 2 * v * t / 6 for d in damp]
    spring = k * q**2 * q / 3
    mech = 9 * v**2 / 16 - 9 * b * q / 4 + spring
    wet = P * t4 - b / 4
    loss = k * q**2 + sum(damp) * (v**2) ** 2
    load = wet + 9 * b / 4 - loss
    root = Box.sqrt if isinstance(P, Box) else math.sqrt
    # Factored irreversibility remains positive near the sonic threshold.
    gap = (M - 1) * (M + 1)
    r = 2 * gap / (3 * M)
    shock = M * r**2 * gap / (2 * (M**2 + 2)) * t6 / 6
    rev = M * gap / (M**2 + 2) * t6 / 6
    V = M + 2 * a
    incoming = (M * V**2 + V) * t6 / 12
    flow = kinetic * t6
    gas = internal * t6
    compression = smooth * t6 / 6
    return dict(
        b=b,
        wallP=P * t4,
        pistonP=wet,
        position=q,
        speed=v,
        stiffness=k,
        preload=9 * b / 4,
        barShift=q / 2,
        barJ=1 + (-q),
        centerStress=5 * b / 2 - loss,
        supportTraction=13 * b / 4 - loss,
        contactResidual=b / 4 - loss + wet,
        wetAfter=root(root(b / (4 * P))),
        regularBefore=1 / root(b),
        **dict(zip(DAMPERS, heats, strict=True)),
        shock=shock,
        rev=rev,
        kinetic=flow,
        internal=gas,
        compression=compression,
        incoming=incoming,
        mechanical=mech,
        forceResidual=load - 2 * b,
        internalResidual=gas - (M * t6 / 12 + rev + shock + compression),
        totalResidual=flow + gas + mech + sum(heats) - incoming - M * t6 / 12,
        splitResidual=flow + mech + sum(heats) + shock + rev + compression - incoming,
    )


def _measure(box, estimate):
    """All integer endpoints and absolute error ceilings are in ticks."""
    if not math.isfinite(estimate):
        raise ArithmeticError("浮動小数点の出力が有限値ではありません")
    approx = Q(estimate) * ONE
    err = math.ceil(max(approx - box.lo, box.hi - approx))
    return {"lo": box.lo, "hi": box.hi, "rk": estimate, "error": err}


def _compare(boxes, point):
    return {key: _measure(v, point[key]) for key, v in boxes.items()}


def _contact_interval(state, point, coeff, k, M, a, t, tf, budget, computed):
    """Subtract two independently enclosed similarity primitives.

    Use a representable interior time. Liquid pressure increases while J
    decreases, so the two endpoint checks apply on the whole interval.
    """
    wet = budget["wetAfter"].hi
    start = tf / 2
    if Box.of(Q(start)).lo <= wet:
        start = (tf + wet / ONE) / 2
    if not 0 < start < tf or budget["barJ"].lo <= 0:
        return None
    old = _budget(state, coeff, Box.of(M), Box.of(a), Box.of(Q(start)))
    if old["pistonP"].lo <= 0:
        return None
    old_rk = _budget(point, k, float(M), float(a), start)
    keys = (
        *CHANNELS,
        "rev",
        "compression",
        "kinetic",
        "mechanical",
        "incoming",
        "splitResidual",
    )
    return {
        "start": start,
        "budget": {
            key: _measure(budget[key] - old[key], computed[key] - old_rk[key])
            for key in keys
        },
    }


def run(steps=512, mach=2.0, time=1.0):
    if type(steps) is not int or steps <= 0 or steps % SAMPLES:
        raise ValueError("分割数は 32 の正の倍数です")
    if (
        any(type(x) not in (int, float) or not math.isfinite(x) for x in (mach, time))
        or mach <= 1
        or time <= 0
    ):
        raise ValueError("相対マッハ数は 1 超、時刻は正の有限値が必要です")
    M = Q(mach)
    ratio = 3 * M**2 / (M**2 + 2)
    w = M / ratio
    a = w / 8
    K = (4 * M**2 - 1) / (3 * ratio**2)
    state = tuple(map(Box.of, (w, a, K * ratio))) + (ZERO,) * 3
    point = tuple(map(float, (w, a, K * ratio))) + (0.0,) * 3
    step, coeff, t = map(Box.of, (w / steps, K, Q(time)))
    inc, k, tf = float(w / steps), float(K), float(time)
    inlet = fields((Box.of(M), Box.of(a), Box.of(1)), Box.of(1), t)
    left = fields((float(M), float(a), 1.0), 1.0, tf)
    rows = []
    for i in range(steps + 1):
        if i % (steps // SAMPLES) == 0:
            rows.append(_compare(fields(state, coeff, t), fields(point, k, tf)))
        if i == steps:
            break
        state = _panel(state, step, coeff)
        point = _rk4(point, inc, k)
        # W'=-1 exactly. Intersect the enclosure with the prescribed grid.
        W = Box.of(w * (steps - i - 1) / steps)
        state = (Box(max(W.lo, state[0].lo), min(W.hi, state[0].hi)), *state[1:])
    budget = _budget(state, coeff, Box.of(M), Box.of(a), t)
    computed = _budget(point, k, float(M), float(a), tf)
    for key, value in budget.items():
        if key.endswith("Residual") and not value.lo <= 0 <= value.hi:
            raise ArithmeticError(f"収支の再計算に失敗しました {key}")
    return {
        "bits": BITS,
        "steps": steps,
        "mach": mach,
        "time": time,
        "validContact": budget["pistonP"].lo > 0 and budget["barJ"].lo > 0,
        "contactInterval": _contact_interval(
            state, point, coeff, k, M, a, t, tf, budget, computed
        ),
        "upstream": _compare(inlet, left),
        "samples": rows,
        "budget": _compare(budget, computed),
    }


def encode(data):
    return (
        json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/driven"))
    parser.add_argument("--steps", type=int, default=512)
    parser.add_argument("--mach", type=float, default=2.0)
    parser.add_argument("--time", type=float, default=1.0)
    args = parser.parse_args()
    data = run(args.steps, args.mach, args.time)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "driven.json").write_text(encode(data), encoding="ascii")


if __name__ == "__main__":
    main()
