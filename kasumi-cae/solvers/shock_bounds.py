"""Reference-free real-arithmetic bounds for averaging two Euler states."""

import math
from fractions import Fraction

import numpy as np


def pair_mixing(w, gamma):
    """Exact excess and analytical upper limit for an equal-volume merge.

    The two adjacent samples must represent physical conservative states.
    This is a sensitivity to one extra averaging operation, never a bound on
    the discretization error of a PDE solution.
    """
    a, b = w[..., :-1], w[..., 1:]
    dv2 = (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2
    za, zb = a[4], b[4]
    z = 0.5 * (za + zb)
    kinetic = 0.25 * a[0] * b[0] / (a[0] + b[0]) * dv2
    scalar = (0.5 * (za**gamma + zb**gamma) - z**gamma) / (gamma - 1)
    curvature = gamma * np.minimum(za, zb) ** (gamma - 2)
    bound = (a[0] + b[0]) * dv2 / 16 + curvature * (za - zb) ** 2 / 8
    return kinetic + scalar, bound


def certify_mixing(states, gamma, pressure):
    """Maximum rational majorant over adjacent pairs of stored samples.

    Every input is a dyadic rational. Use one integer denominator D and
    compare caps by cross multiplication. Only the outward-rounded GUI
    number is converted back to binary64. See ShockMerge.rational_cap.
    """
    n = states.shape[-1]
    rows = states.reshape(4, -1)
    ratios = [[float(v).as_integer_ratio() for v in row] for row in rows]
    gn, gd = float(gamma).as_integer_ratio()
    den = max(gd, *(max(d for _, d in col) for col in ratios))
    r, u, v, z = [[a * (den // b) for a, b in col] for col in ratios]
    g = gn * (den // gd)
    if min(r) <= 0 or min(z) <= 0 or not den < g <= 2 * den or pressure <= 0:
        raise ValueError(
            "二セル混合の上限には正の密度・移流量と 1 < 比熱比 ≤ 2 が必要です。"
        )
    best, divisor, index = -1, 1, 0
    for i in range(len(r) - 1):
        if (i + 1) % n == 0:
            continue
        j = i + 1
        kinetic = (r[i] + r[j]) * ((u[i] - u[j]) ** 2 + (v[i] - v[j]) ** 2)
        mn = min(z[i], z[j])
        numerator = kinetic * mn + 2 * g * max(mn, den) * (z[i] - z[j]) ** 2
        if numerator * divisor > best * mn:
            best, divisor, index = numerator, mn, i
    cap = Fraction(best, 16 * divisor * den**3) * Fraction(float(pressure))
    return {
        "theorem": "Kasumi.ShockMerge.rational_cap",
        "unit": "J/m³",
        "gamma": float(gamma),
        "pressure_Pa": float(pressure),
        "rows": len(r) // n,
        "columns": n,
        "axis": -1,
        "left_index": list(divmod(index, n)),
        **outward(cap),
    }


def outward(cap):
    """Keep the exact fraction and a binary64 value rounded upward."""
    ceiling = float(cap)
    if Fraction(ceiling) < cap:
        ceiling = math.nextafter(ceiling, math.inf)
    return {
        "numerator": str(cap.numerator),
        "denominator": str(cap.denominator),
        "upper_binary64": ceiling,
    }


def blend_packet(a, c):
    """Bound the velocity and tracer variations of one accepted SSPRK blend.

    Round each finite binary64 sample down to the lattice 2^-bits. Endpoints
    in different bins are at most 1+abs(bin1-bin2) quanta apart. The integer
    overflow guard is evaluated with arbitrary-precision Python integers.
    """
    count = a[0].size
    bound = max(float(abs(x[i]).max()) for i in (1, 2, 4) for x in (a, c))
    bits = min(30, (60 - count.bit_length()) // 2 - math.frexp(bound)[1] - 1)
    if bits < 0 or count * (2 * math.ceil(math.ldexp(bound, bits)) + 1) ** 2 >= 2**63:
        raise RuntimeError(
            "二段更新の差が整数集計の範囲を超えました。初期状態を確認してください。"
        )
    scale = 1 << bits

    def sum_of_squares(i):
        left = np.floor(a[i] * scale).astype(np.int64)
        right = np.floor(c[i] * scale).astype(np.int64)
        d = abs(left - right) + (a[i] != c[i])
        return int((d * d).sum(dtype=np.int64))

    return (
        bits,
        float(max(a[0].max(), c[0].max())),
        float(min(a[4].min(), c[4].min())),
        sum_of_squares(1),
        sum_of_squares(2),
        sum_of_squares(4),
    )


def blend_certificate(packets, gamma, pressure, length, count, planar):
    """Outward sum of the excess from reconstructing all final RK blends."""
    # A separate 60-bit ceiling per step prevents the exact denominators of
    # the reciprocal z bounds from growing multiplicatively through time.
    quantum = 1 << 60
    total = 0
    for bits, top, low, du, dv, dz in packets:
        c = Fraction(gamma) * max(1, 1 / Fraction(low))
        raw = (Fraction(top) * (du + dv) + c * dz) / (8 << (2 * bits))
        total += math.ceil(raw * quantum)
    weight = Fraction(pressure) * Fraction(length) / count
    if planar:
        weight *= Fraction(length) / 2
    cap = Fraction(total, quantum) * weight
    return {
        "theorem": "Kasumi.ShockMerge.packet_cap",
        "cell_count": count,
        "binary_fraction_bits": 60,
        "planar": planar,
        "length_m": length,
        "pressure_Pa": pressure,
        "gamma": gamma,
        "steps": len(packets),
        **outward(cap),
    }
