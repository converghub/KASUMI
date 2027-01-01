"""Two consecutive planar shock transmissions in material coordinates.

This is the unit-thickness test of Kasumi.Transmission. The undisturbed
pressure and longitudinal stretch are one. Speeds are positive magnitudes
in the reference coordinate. Reflected shocks travel to the left.
Loss is mechanical energy dissipated per unit reference area.
"""

import argparse
import json
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction as Q
from math import ceil, floor
from typing import NamedTuple

from .cubic_flux import rational
from .impact_interval import I, precision


class Medium(NamedTuple):
    rho: int
    mu: Q


GAS = Medium(1, Q(0))
WATER = Medium(2, Q(0))
SOLID = Medium(2, Q(1, 2))
REST = I(1)


def _extra_places(p):
    # Weak fronts require resolving p-1. At high pressures the fixed shear
    # contribution becomes small compared with the pressure, and r-q shrinks.
    u = p - 1
    order = len(str(u.numerator)) - len(str(u.denominator))
    if u < Q(10) ** order:
        order -= 1
    return abs(order)


def _bits(p):
    # This is a working precision. Acceptance still requires strict
    # residual signs and disjoint positive stretch intervals.
    return 256 + 9 * _extra_places(p)


def _solid_stretch(p):
    """Invert P(x) = 1/x² + (2/3) x (1-x²) on (0,1] at a rational p."""
    if p == 1:
        return I(1)
    # Clear the positive denominator 3*x²*p.denominator at x = m / D.
    # P strictly decreases, so the root always stays in [lo/D, hi/D].
    D = 1 << _bits(p)
    d2, d5, rhs_factor = D**2, 3 * D**5, 3 * D**3 * p.numerator
    lo, hi = 0, D
    while hi - lo > 1:
        m = (lo + hi) // 2
        lhs = (d5 + 2 * m**3 * (d2 - m**2)) * p.denominator
        rhs = m**2 * rhs_factor
        if lhs > rhs:
            lo = m
        else:
            hi = m
    return I(Q(lo, D), Q(hi, D))


def _stretch(medium, p):
    if medium.mu == 0:
        return (1 / p).sqrt()
    if medium != SOLID:
        raise ValueError("固体の物性値が検証例と一致しません。")
    if p.lo == p.hi:
        return _solid_stretch(p.lo)
    return I(_solid_stretch(p.hi).lo, _solid_stretch(p.lo).hi)


def _jump(medium, p, q):
    return ((q - p) * (_stretch(medium, p) - _stretch(medium, q)) / medium.rho).sqrt()


def _text(x):
    """Outward decimals, also for negative residuals."""

    def endpoint(q, direction):
        ctx = Context(prec=24, rounding=direction)
        return str(ctx.divide(Decimal(q.numerator), Decimal(q.denominator)))

    return [endpoint(x.lo, ROUND_FLOOR), endpoint(x.hi, ROUND_CEILING)]


def _match(left, right, p, digits):
    """Enclose the root for *every* incident pressure in p."""
    incident = _jump(left, REST, p)

    def residual(tick):
        q = I(Q(tick, scale))
        return _jump(left, p, q) + _jump(right, REST, q) - incident

    # A narrower first match keeps the propagated uncertainty small.
    places = digits + _extra_places(p.hi)
    scale = 10**places
    a = floor(p.hi * scale) + 1
    # Each incoming medium is fluid. At its stretch, the next medium's
    # pressure is at most p + 2/3. At 4p the transmitted compression is
    # larger and the density ratio is at most two, so its jump alone
    # exceeds the incident jump. The final signs are also checked below.
    b = ceil(4 * p.hi * scale)
    while b - a > 1:
        mid = (a + b) // 2
        value = residual(mid)
        if value.hi < 0:
            a = mid
        elif value.lo > 0:
            b = mid
        else:
            # No sign decision is made here. Verify both neighbours below.
            a, b = mid - 1, mid + 1
            break

    bracket = I(Q(a, scale), Q(b, scale))
    if bracket.lo <= p.hi:
        raise ArithmeticError("圧力の増加を確認できません。")
    low, high = residual(a), residual(b)
    if low.hi >= 0 or high.lo <= 0:
        raise ArithmeticError("両端の符号を確定できません。")
    # Return the exact two decimal arguments at which the signs were checked.
    ends = [f"{n // scale}.{n % scale:0{places}d}" for n in (a, b)]
    return bracket, ends, {"lower": _text(low), "upper": _text(high)}


def _wave(medium, p, q):
    x, y = _stretch(medium, p), _stretch(medium, q)
    if x.lo <= y.hi or y.lo <= 0:
        raise ArithmeticError("衝撃波の圧縮を確認できません。")
    velocity = _jump(medium, p, q)
    speed = velocity / (x - y)
    # The factored loss_formula avoids cancellation in weak compressions.
    loss = (x - y) ** 3 * (1 / (2 * x**2 * y**2) - medium.mu / 3 * (x + y))
    rate = speed * loss
    if rate.lo <= 0:
        raise ArithmeticError("力学的エネルギーの散逸を確認できません。")
    return velocity, speed, rate


def solve(pressure="4"):
    """Return decimal enclosures through the first return to the gas contact."""
    p = I(rational(pressure))
    if p.lo <= 1:
        raise ValueError("入射衝撃波の圧力は 1 より大きくしてください。")
    with precision(_bits(p.hi)):
        q, q_ends, q_signs = _match(GAS, WATER, p, 34)
        r, r_ends, r_signs = _match(WATER, SOLID, q, 20)
        waves = {
            "gas_reflected": _wave(GAS, p, q),
            "water_transmitted": _wave(WATER, REST, q),
            "water_reflected": _wave(WATER, q, r),
            "solid_transmitted": _wave(SOLID, REST, r),
        }
        _, _, kg = waves["gas_reflected"]
        water, sw, kw = waves["water_transmitted"]
        _, sr, kr = waves["water_reflected"]
        solid, _, ks = waves["solid_transmitted"]
        tau = 1 / sw
        returning = 1 / sr
        # The reflected gas wave remains active during both crossings.
        total = tau * (kg + kw) + returning * (kg + kr + ks)
        return {
            "p": str(p.lo),
            "q": q_ends,
            "r": r_ends,
            "residuals": {"q": q_signs, "r": r_signs},
            "water_velocity": _text(water),
            "solid_velocity": _text(solid),
            "tau": _text(tau),
            "T": _text(tau + returning),
            "total_loss": _text(total),
            "waves": {
                name: {"speed": _text(speed), "loss_rate": _text(rate)}
                for name, (_, speed, rate) in waves.items()
            },
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--pressure", default="4", help="気体の入射圧力（整数、小数、分数）"
    )
    args = parser.parse_args()
    try:
        report = solve(args.pressure)
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
