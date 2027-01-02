"""Cylindrical shock, incompressible annulus and sheared elastic sleeve.

All powers are instantaneous per unit angle and unit axial length. Integrate
the gas in h=w-W from the shock to first contact. Strict swept enclosures
and third-derivative remainder bounds are independent of the RK4 readout.
Neither the integer implementation nor sensor data are checked by Lean.
"""

import argparse
import math
from fractions import Fraction as Q
from pathlib import Path

from . import driven, material_step
from .driven import encode
from .medium import ZERO, advance
from .sweep_box import BITS, Box

CHANNELS = ("shock", "drag", "liquid", "solid", "slip")
COEFFICIENTS = ("alpha", "mu", "eta", "beta")
TAPS = ("T0", "Tm", "TL", "TO", "gamma", "s")
SAMPLES = 32
NOISE = Q(1, 10**6)
# Area coordinate y=(r²−q²)/2. The liquid fills [0,L] and the solid [L,L+A].
L, A, RHO_L, RHO_S, G = Q(1, 8), Q(1, 4), 1, 3, 2
BAND_STEPS = 8


def _unit_log(value):
    """Enclose log(value), 1 ≤ value ≤ 2, by 38 terms of 2*atanh(z)."""
    z = (value - 1) / (value + 1)
    square = z * z
    power, total = z, 0
    for odd in range(1, 76, 2):
        total += power / odd
        power *= square
    tail = power / (77 * (1 - square))
    return Box(Box.of(2 * total).lo, Box.of(2 * (total + tail)).hi)


_LOG2 = _unit_log(Q(2))


def _point_log(ticks):
    if ticks <= 0:
        raise ArithmeticError("対数の引数は正である必要があります")
    k = ticks.bit_length() - 1
    return _unit_log(Q(ticks, 1 << k)) + (k - BITS) * _LOG2


def _log(value):
    if isinstance(value, Box):
        return Box(_point_log(value.lo).lo, _point_log(value.hi).hi)
    return math.log(value)


def _terms(state):
    W, x, S = state[:3]
    Z = S - W**2
    V = W + 2 * x
    bend = V / x
    D = 4 * Z + W * (W - 2 * x) + S * bend
    return Z, V, bend, D


def rates(state, K):
    """d/dh of W, x, S and kinetic, internal, compression integrals."""
    W, x, S = state[:3]
    Z, V, bend, D = _terms(state)
    dx = Z / D
    R = S / K
    P = R * S / 2
    return (
        W * 0 - 1,
        dx,
        S * (W - 2 * x + W * bend) / D,
        x * R * V**2 * dx / 2,
        x * P * dx,
        x * P * (-(dx * (2 + bend)) + 1),
    )


def _panel(state, step, K):
    if step.lo <= 0:
        raise ArithmeticError("分割幅が区間演算の精度を下回りました")
    window, coarse = material_step.panel(state, step, K, rates, len(state))
    W, x, S = window[:3]
    Z, V, bend, D = _terms(window)
    # At a very weak shock, S-W² can straddle zero on a trial box.
    # On a rising S branch use W=w-h ≥0 and the exact left endpoint bound.
    zmin = Z.lo
    if min(S.lo, (W - 2 * x + W * bend).lo, D.lo) > 0:
        zmin = max(zmin, (state[2] - state[0] ** 2).lo)
    # D-Z(2+V/x) = margin + W² V/x, so compression is positive as well.
    margin = 2 * Z + W * (W - 2 * x)
    if min(x.lo, V.lo, zmin, margin.lo, D.lo) <= 0:
        raise ArithmeticError(
            "音速または単調性の境界を確認できません。分割数を増やしてください"
        )
    tight = material_step.taylor(state, window, step, K, rates, rates(window, K))
    return tuple(
        Box(max(a.lo, b.lo), min(a.hi, b.hi))
        for a, b in zip(coarse, tight, strict=True)
    )


def _rk4(state, step, K):
    a = rates(state, K)
    b = rates(advance(state, step / 2, a), K)
    c = rates(advance(state, step / 2, b), K)
    d = rates(advance(state, step, c), K)
    return advance(
        state,
        step / 6,
        tuple(i + 2 * (j + k) + m for i, j, k, m in zip(a, b, c, d, strict=True)),
    )


def _fields(state, K, t):
    """The axial shear (cos(θ)*label+label²/2)/8 at θ=0."""
    W, x, S = state[:3]
    R = S / K
    t4 = t**2 * t**2
    marker = t4 * t**2 * x * R * W
    return {
        "r": t**2 * x,
        "rho": t**2 * R,
        "pressure": t4 * S * R / 2,
        "u": t * (W + 2 * x),
        "axial": (marker + marker**2 / 2) / 8,
        "gradient": -6 * t4 * x * R * (1 + marker) / 8,
    }


def _geometry(b, t):
    num, root = (Box.of, Box.sqrt) if isinstance(b, Box) else (float, math.sqrt)
    q = b * t**2
    H = 2 * b**2 * t**2 * t
    rm, rL, rO = (root(q**2 + 2 * num(y)) for y in (L / 2, L, L + A))
    return {
        "b": b,
        "q": q,
        "H": H,
        "slope": 6 * b**2 * t**2,
        "offset": q**2 - b**2,
        "rm": rm,
        "rL": rL,
        "rO": rO,
    }


def _log1p(x):
    return _log(x + 1) if isinstance(x, Box) else math.log1p(x)


def _factors(geo, start, end):
    """Log radius ratio and inverse-square difference, even for thin bands."""
    num = Box.of if isinstance(geo["q"], Box) else float
    r02, r12 = (geo["q"] ** 2 + num(2 * y) for y in (start, end))
    # Use the prescribed difference in r². Subtraction of independently
    # enclosed large radii can lose even the sign of this difference.
    delta = num(2 * (end - start))
    return _log1p(delta / r02) / 2, delta / (r02 * r12)


def _band(geo, start, end, rho, shear=0):
    """Pressure increments as inertia + elasticity + alpha*a + viscosity*m."""
    H, D = geo["H"], geo["offset"]
    log_ratio, gap = _factors(geo, start, end)
    inertia = rho * (geo["slope"] * log_ratio - H**2 * gap / 2)
    elastic = 0
    if shear:
        # The additive constants in the two stress primitives cancel.
        num = Box.of if isinstance(H, Box) else float
        reference = geo["b"] ** 2 + num(2 * start)
        elastic = (
            shear
            * (_log1p(D * gap * (geo["q"] ** 2 + num(2 * start)) / reference) + D * gap)
            / 2
        )
    return inertia + elastic, H * log_ratio, 2 * H * gap


def _heats(geo, alpha, mu, eta, beta, s):
    H = geo["H"]
    log_ratio, liquid_gap = _factors(geo, 0, L)
    _, solid_gap = _factors(geo, L, L + A)
    return {
        "drag": alpha * H**2 * log_ratio,
        "liquid": 2 * mu * H**2 * liquid_gap,
        "solid": 2 * eta * H**2 * solid_gap,
        "slip": beta * s**2,
    }


def _determinant(geo, a1, m1, a2, m2):
    """Positive two-tap determinant without cancellation at large Mach.

    For h = L/rm² the determinant divided by H² L/(q² rL²) equals
    (1+h)log(1+h)+(1-h)log(1-h) = sum h^(2k)/(k(2k-1)), k >= 1.
    At h <= 1/2 use this series with a geometric remainder majorant.
    """
    interval = isinstance(geo["q"], Box)
    delta = Box.of(L) if interval else float(L)
    h = delta / geo["rm"] ** 2
    use_direct = h.hi > Box.of(Q(1, 2)).hi if interval else h > 0.5
    if use_direct:
        return a2 * m1 - a1 * m2
    square = h**2
    power, total = square, 0
    for k in range(1, 25):
        total += power / (k * (2 * k - 1))
        power *= square
    if interval:
        tail = power / (25 * 49 * (1 - square))
        total += Box(0, tail.hi)
    return geo["H"] ** 2 * delta * total / (geo["q"] ** 2 * geo["rL"] ** 2)


def recover(b, t, probes):
    """Infer the four dissipative coefficients from geometry and six taps.

    Requires the geometry, densities and elastic shear modulus, but neither
    the driving pressure nor any of the four true dissipation coefficients.
    """
    geo = _geometry(b, t)
    i1, a1, m1 = _band(geo, 0, L / 2, RHO_L)
    i2, a2, m2 = _band(geo, L / 2, L, RHO_L)
    i3, _, m3 = _band(geo, L, L + A, RHO_S, G)
    T0, Tm, TL, TO, gamma, s = (probes[key] for key in TAPS)
    det = _determinant(geo, a1, m1, a2, m2)
    if any((x.lo if isinstance(x, Box) else x) <= 0 for x in (det, m3, s)):
        raise ArithmeticError("測定間隔または相対滑りの下限が不十分です")
    d1, d2 = Tm - T0 - i1, TL - Tm - i2
    alpha = (m1 * d2 - m2 * d1) / det
    mu = (a2 * d1 - a1 * d2) / det
    eta = (TO - TL - i3) / m3
    beta = gamma / s
    heat = _heats(geo, alpha, mu, eta, beta, s)
    # Use the observed force directly to avoid counting slip uncertainty twice.
    heat["slip"] = gamma * s
    return dict(
        alpha=alpha,
        mu=mu,
        eta=eta,
        beta=beta,
        det=det,
        **heat,
    )


def _receiver(geo, taps, U, alpha, mu, eta):
    """Sample per-volume heat and Cauchy stresses on both sides of y=L."""
    H = geo["H"]
    num, root = (Box.of, Box.sqrt) if isinstance(H, Box) else (float, math.sqrt)
    sections = {"liquid": [], "solid": []}
    for name, start, span, base, rho, shear, visc, drag in (
        ("liquid", 0, L, taps["T0"], RHO_L, 0, mu, alpha),
        ("solid", L, A, taps["TL"], RHO_S, G, eta, num(0)),
    ):
        for i in range(BAND_STEPS + 1):
            y = start + span * i / BAND_STEPS
            square = geo["q"] ** 2 + num(2 * y)
            reference = geo["b"] ** 2 + num(2 * y)
            r = root(square)
            inertia, a, m = _band(geo, start, y, rho, shear)
            rr = base + inertia + a * drag + m * visc
            stretch = shear * (square / reference - reference / square)
            sections[name].append(
                {
                    "y": num(y),
                    "r": r,
                    "u": H / r,
                    "axial": U if shear else num(0),
                    "rr": rr,
                    "hoop": rr + stretch + 4 * visc * H / square,
                    "rz": taps["gamma"] * i / (BAND_STEPS * r) if shear else num(0),
                    "drag": drag * H**2 / square,
                    "visc": 4 * visc * (H / square) ** 2,
                    "stored": shear * geo["offset"] ** 2 / (2 * square * reference),
                }
            )
    return sections


def _shock(M, a, t7):
    gap = (M - 1) * (M + 1)
    drop = 2 * gap / (3 * M)
    return a * t7 * M * drop**2 * gap / (2 * (M**2 + 2))


def _contact(state, K, M, a, t):
    _, b, S, kinetic, internal, smooth = state
    P = S**2 / (2 * K)
    t4 = t**2 * t**2
    t7 = t4 * t**2 * t
    wallP = P * t4
    geo = _geometry(b, t)
    H = geo["H"]
    num = Box.of if isinstance(b, Box) else float
    alpha, mu, eta, beta, s = map(num, (Q(1, 4), Q(1, 32), Q(1, 16), Q(3, 4), Q(1, 2)))
    gamma = beta * s
    # The sleeve drives the solid axially. The tangential traction at
    # y=L is zero and r*tau_rz grows linearly to gamma at the outer face.
    U = gamma * (t - 1) / (RHO_S * num(A))
    T0 = -wallP
    im, am, mm = _band(geo, 0, L / 2, RHO_L)
    il, al, ml = _band(geo, 0, L, RHO_L)
    io, _, mo = _band(geo, L, L + A, RHO_S, G)
    Tm = T0 + im + am * alpha + mm * mu
    TL = T0 + il + al * alpha + ml * mu
    TO = TL + io + mo * eta
    taps = {"T0": T0, "Tm": Tm, "TL": TL, "TO": TO, "gamma": gamma, "s": s}
    heat = _heats(geo, alpha, mu, eta, beta, s)
    gasK = 8 * t7 * kinetic
    gasU = 8 * t7 * internal
    shock = _shock(M, a, t7)
    rev = a * t7 * M * (M**2 - 1) / (M**2 + 2)
    compression = t7 * smooth
    incoming = a * t7 * (M * (M + 2 * a) ** 2 + M + 2 * a) / 2
    # Power required to change kinetic and elastic energy of each band.
    liquid, solid, axial = H * il, H * io, gamma * U
    outer, sleeve = H * TO, gamma * (U + s)
    boundary = H * wallP
    other = liquid + solid + axial + sum(heat.values()) - outer - sleeve
    split = gasK + rev + compression + shock + other - incoming
    total = gasK + gasU + other - incoming - a * t7 * M / 2
    budget = dict(
        **geo,
        P=P,
        front=a * t**2,
        wallP=wallP,
        interfaceStress=TL,
        outerStress=TO,
        solidSpeed=U,
        sleeveSpeed=U + s,
        shock=shock,
        **heat,
        rev=rev,
        compression=compression,
        kinetic=gasK,
        internal=gasU,
        liquidWork=liquid,
        solidWork=solid,
        axialWork=axial,
        incoming=incoming,
        outerPower=outer,
        sleevePower=sleeve,
        contactPower=boundary,
        gasResidual=gasK + gasU + boundary - incoming - a * t7 * M / 2,
        internalResidual=gasU - (rev + compression + shock + a * t7 * M / 2),
        receiverResidual=other - boundary,
        splitResidual=split,
        totalResidual=total,
    )
    return budget, taps, _receiver(geo, taps, U, alpha, mu, eta)


def run(steps=512, mach=2.0, time=1.25):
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
    inlet = _fields((Box.of(M), Box.of(a), Box.of(1)), Box.of(1), t)
    left = _fields((float(M), float(a), 1.0), 1.0, tf)
    rows = []
    for i in range(steps + 1):
        if i % (steps // SAMPLES) == 0:
            rows.append(
                driven._compare(_fields(state, coeff, t), _fields(point, k, tf))
            )
        if i == steps:
            break
        state = _panel(state, step, coeff)
        point = _rk4(point, inc, k)
        # W'=-1 exactly. Intersect the enclosure with the prescribed grid.
        W = Box.of(w * (steps - i - 1) / steps)
        state = (Box(max(W.lo, state[0].lo), min(W.hi, state[0].hi)), *state[1:])

    budget, taps, receiver = _contact(state, coeff, Box.of(M), Box.of(a), t)
    computed, probes, sections = _contact(point, k, float(M), float(a), tf)
    for key, value in budget.items():
        if key.endswith("Residual") and not value.lo <= 0 <= value.hi:
            raise ArithmeticError(f"収支の再計算に失敗しました {key}")

    tolerance = Box.of(NOISE).hi
    noisy = {key: v + Box(-tolerance, tolerance) for key, v in taps.items()}
    estimate = recover(budget["b"], t, noisy)
    nominal = recover(computed["b"], tf, probes)
    # The incident state is known. The shock term needs no tap data.
    estimate["shock"], nominal["shock"] = budget["shock"], computed["shock"]
    return {
        "bits": BITS,
        "steps": steps,
        "mach": mach,
        "time": time,
        "noise": float(NOISE),
        "upstream": driven._compare(inlet, left),
        "samples": rows,
        "receiver": {
            name: [
                driven._compare(box, point)
                for box, point in zip(values, sections[name], strict=True)
            ]
            for name, values in receiver.items()
        },
        "budget": driven._compare(budget, computed),
        "probes": driven._compare(taps, probes),
        "estimate": driven._compare(estimate, nominal),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/annulus"))
    parser.add_argument("--steps", type=int, default=512)
    parser.add_argument("--mach", type=float, default=2.0)
    parser.add_argument("--time", type=float, default=1.25)
    args = parser.parse_args()
    data = run(args.steps, args.mach, args.time)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "annulus.json").write_text(encode(data), encoding="ascii")


if __name__ == "__main__":
    main()
