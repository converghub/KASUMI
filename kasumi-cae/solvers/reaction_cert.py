"""Integer enclosure of one nonlinear step of Kasumi.Reaction.Grid.

The certificate compares to the exact midpoint for the supplied discrete
initial data, coefficients and time step. It does not accumulate errors
from earlier steps or estimate the spatial or temporal truncation error.
"""

import itertools
from fractions import Fraction
from math import isqrt, lcm

import numpy as np
from scipy import sparse

_ROOT_SCALE = 1 << 80


def _integer(name, value):
    if type(value) is int or (
        isinstance(value, np.integer) and value.dtype.kind in "iu"
    ):
        return int(value)
    raise ValueError(f"{name} は整数で指定してください。")


def _integers(name, values, size=None):
    if not isinstance(values, np.ndarray):
        values = np.asarray(values, dtype=object)
    if values.ndim != 1 or (size is not None and len(values) != size):
        raise ValueError(f"{name} の要素数が一致しません。")
    if values.dtype.kind in "iu":
        return values.tolist()
    if values.dtype.kind == "O":
        return [_integer(name, v) for v in values]
    raise ValueError(f"{name} は整数列で指定してください。")


def _state(name, values, size):
    if (
        not isinstance(values, np.ndarray)
        or values.shape != (size,)
        or values.dtype != np.int64
    ):
        raise ValueError(f"{name} は長さ {size} の int64 配列で指定してください。")
    return values.tolist()


def _ceil_root(radicand):
    root = isqrt(radicand)
    return root + (root * root != radicand)


def supply_cap(area, wind, scale) -> Fraction:
    """Upper bound for Grid.cap, before multiplying by time or volume."""
    scale = _integer("scale", scale)
    area = _integers("area", area)
    wind = _integers("wind", wind, len(area))
    if scale <= 0 or min(area, default=0) < 0:
        raise ValueError("scale は正、開口面積は非負である必要があります。")
    # For u > 0, push(2u)*u = u²*(3u + sqrt(9u²+4)).
    total = 0
    Q = _ROOT_SCALE
    for aperture, speed in zip(area, wind):
        if aperture and speed > 0:
            root = _ceil_root((9 * speed**2 + 4 * scale**2) * Q**2)
            total += aperture * speed**2 * (3 * speed * Q + root)
    return Fraction(total, Q * scale**3)


def _shock_endpoint(relative, G, area, dscale, *, upper):
    """Round one shock heat endpoint to units of 1/(dscale*G²)."""
    if relative <= 0:
        return 0
    # r = relative/G. The Mach number is bracketed by mach/unit.
    # For M >= 1 both M and (M²-1)/(M²+2) are nonnegative and increasing.
    unit = 4 * G
    radicand = 9 * relative**2 + unit**2
    root = _ceil_root(radicand) if upper else isqrt(radicand)
    mach = 3 * relative + root
    num = dscale * area * relative**2 * mach * (mach**2 - unit**2)
    den = 2 * unit * (mach**2 + 2 * unit**2)
    return -(-num // den) if upper else num // den


def _heat_rates(pointers, z, scale, norm, G, kind, damping, dscale, area, wind):
    """Bound the exact midpoint rates and the trial midpoint total separately."""
    lo, hi = [0] * 5, [0] * 5
    trial_visc = trial_lo = trial_hi = 0
    stride = G // scale
    for j, speed in enumerate(z):
        # Every stored coefficient is ±1. The number of entries bounds
        # the absolute row sum even if a CSR column occurs more than once.
        width = (pointers[j + 1] - pointers[j]) * norm
        if damping[j]:
            trial_visc += damping[j] * speed**2
            center = abs(speed) * stride
            channel = kind[j] + 1
            lo[channel] += damping[j] * max(0, center - width) ** 2
            hi[channel] += damping[j] * (center + width) ** 2
        if area[j]:
            relative = (wind[j] - speed) * stride
            lo[0] += _shock_endpoint(relative - width, G, area[j], dscale, upper=False)
            hi[0] += _shock_endpoint(relative + width, G, area[j], dscale, upper=True)
            trial_lo += _shock_endpoint(relative, G, area[j], dscale, upper=False)
            trial_hi += _shock_endpoint(relative, G, area[j], dscale, upper=True)
    unit = dscale * G**2
    trial_visc *= stride**2
    return {
        "heat_lo": [Fraction(a, unit) for a in lo],
        "heat_hi": [Fraction(b, unit) for b in hi],
        "production_lo": Fraction(trial_visc + trial_lo, unit),
        "production_hi": Fraction(trial_visc + trial_hi, unit),
    }


def enclose(
    B,
    mass2,
    k16,
    cubic,
    damping,
    dscale,
    area,
    wind,
    n,
    tick,
    scale,
    x,
    v,
    w,
    kind=None,
    *,
    wide=False,
    correction=False,
) -> dict[str, Fraction | list[Fraction]]:
    """Return Fraction bounds for midpoint velocity and signed iteration work.

    B is a CSR matrix with entries ±1. The row coefficients are k16/16,
    q = (2/3)n²k on cubic rows (zero otherwise), damping/dscale, area,
    wind/scale. The int64 vectors represent x/(tick*scale), v/scale and
    w/scale. The step is 1/tick and the face masses are mass2/2.

    radius bounds the Euclidean norm of the midpoint error and thus every
    component. [work_lo, work_hi] encloses residual · midpoint before any
    volume factor. Optional row kinds 0, 1, 2, 3 select drag, fluid,
    solid and slip. With kind set, heat_lo and heat_hi enclose the five
    rates at the exact discrete midpoint (shock first, then the four kinds)
    before multiplying by h or volume. production_lo and production_hi
    bound the total rate evaluated at the supplied trial w in the same units.
    The wide comparison mode accepts arbitrary integer state vectors.
    Optional residual_units are centres in velocity lattice units for
    iterative refinement. They are never used to certify the bounds.
    """
    n = _integer("n", n)
    tick = _integer("tick", tick)
    scale = _integer("scale", scale)
    dscale = _integer("dscale", dscale)
    if min(n, tick, scale, dscale) <= 0:
        raise ValueError("n, tick, scale, dscale には正の整数が必要です。")
    if not sparse.issparse(B) or B.format != "csr" or B.ndim != 2:
        raise ValueError("B は二次元の CSR 行列で指定してください。")
    rows, size = B.shape
    pointers = _integers("B.indptr", B.indptr, rows + 1)
    columns = _integers("B.indices", B.indices, len(B.data))
    signs = _integers("B.data", B.data, len(B.data))
    if (
        not size
        or pointers[0] != 0
        or pointers[-1] != len(signs)
        or any(i > j for i, j in itertools.pairwise(pointers))
        or (columns and (min(columns) < 0 or max(columns) >= size))
        or any(sign not in (-1, 1) for sign in signs)
    ):
        raise ValueError("B の添字、自由度数、または係数（±1）が不正です。")
    mass2 = _integers("mass2", mass2, size)
    k16 = _integers("k16", k16, rows)
    damping = _integers("damping", damping, rows)
    area = _integers("area", area, rows)
    wind = _integers("wind", wind, rows)
    cubic = np.asarray(cubic)
    if cubic.dtype != np.bool_ or cubic.shape != (rows,):
        raise ValueError("cubic は各行に対応する真偽値の配列で指定してください。")
    cubic = cubic.tolist()
    if kind is not None:
        kind = _integers("kind", kind, rows)
        if any(k < 0 or k > 3 for k in kind):
            raise ValueError("kind は各行に 0 から 3 の整数を指定してください。")
    lower = min(mass2)
    if lower <= 0 or any(min(a, default=0) < 0 for a in (k16, damping, area)):
        raise ValueError(
            "質量は正、剛性、粘性係数、開口面積は非負である必要があります。"
        )
    reader = _integers if wide else _state
    x = reader("x", x, size)
    v = reader("v", v, size)
    w = reader("w", w, size)

    # For integer row sums s = Bx, z = Bw, t = s + z, the strains are
    # s/L and t/L. Use one common force denominator C. The only irrational
    # term is the shock square root, bracketed on a 2^-80 lattice.
    L = tick * scale
    Q = _ROOT_SCALE
    C = lcm(96 * L**3, dscale * scale, 4 * scale**2 * Q)
    linear = C // (32 * L)
    fourth = n * n * (C // (96 * L**3))
    visc = C // (dscale * scale)
    pressure = C // (4 * scale**2 * Q)
    # The residual contains h B^T f, so both endpoints have denominator C*tick.
    denom = C * tick
    inertia = denom // scale
    lo = [m * (b - a) * inertia for m, a, b in zip(mass2, v, w)]
    hi = lo.copy()
    speeds = [] if kind is not None else None
    for j in range(rows):
        entries = range(pointers[j], pointers[j + 1])
        s = z = 0
        for p in entries:
            i, sign = columns[p], signs[p]
            s += sign * x[i]
            z += sign * w[i]
        if speeds is not None:
            speeds.append(z)
        t = s + z
        stiffness = linear
        if cubic[j]:
            stiffness += fourth * (s * s + t * t)
        force_hi = k16[j] * (s + t) * stiffness + damping[j] * z * visc
        force_lo = force_hi
        delta = wind[j] - z
        if area[j] and delta > 0:
            radicand = (9 * delta**2 + 16 * scale**2) * Q**2
            root = isqrt(radicand)
            weight = pressure * area[j] * delta
            # Force subtracts the load. A perfect square has zero width.
            force_hi -= weight * (3 * delta * Q + root)
            force_lo = force_hi - weight * (root * root != radicand)
        for p in entries:
            i = columns[p]
            if signs[p] == 1:
                lo[i] += force_lo
                hi[i] += force_hi
            else:
                lo[i] -= force_hi
                hi[i] -= force_lo

    # Grid.norm_bound with g.lower = min(mass2)/2. Round the norm up.
    squares = work_lo = work_hi = 0
    for a, b, speed in zip(lo, hi, w):
        squares += max(-a, b) ** 2
        if speed < 0:
            a, b = b, a
        work_lo += a * speed
        work_hi += b * speed
    norm = _ceil_root(squares)
    G = denom * lower
    result = {
        "radius": Fraction(norm, G),
        "work_lo": Fraction(work_lo, denom * scale),
        "work_hi": Fraction(work_hi, denom * scale),
    }
    if kind is not None:
        result.update(
            _heat_rates(
                pointers, speeds, scale, norm, G, kind, damping, dscale, area, wind
            )
        )
    if correction:
        result["residual_units"] = [
            Fraction((a + b) * scale, 2 * denom) for a, b in zip(lo, hi, strict=True)
        ]
    return result
