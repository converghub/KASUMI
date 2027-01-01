"""Relaxing shear and slip on the thin-layer release solutions.

The longitudinal calculation supplies the normal contact pressure and
shock loss. Shear is per unit reference area. Water has density 4 and
modulus 1/4, solid density 2 and modulus 2. Time and label are in [0,1]
and [-1/2,1]. The shear begins as a water velocity pulse, at zero stress.

The energy balance compares the change of axial and shear energy plus
the five losses with work from the far field. The initial_energy and
final_energy entries refer to shear alone. The interpolation bounds
apply at fixed normal solution. In particular the zero interpolation
error of shock leaves its independent axial enclosure unchanged.
"""

import argparse
import json
import sys
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from typing import NamedTuple

from . import release
from .cubic_flux import rational
from .impact_interval import I, precision
from .transmission import _text

LEVELS = (8, 16, 32, 64, 128)
PULSE = (0, 0, 16, -32, 16)
CHANNELS = ("shock", "drag", "fluid", "solid", "slip")


def _pulse(q):
    return 16 * q**2 * (1 - q) ** 2


def _slope(q):
    return 32 * q * (1 - q) * (1 - 2 * q)


def _hermite(a, b):
    """Cubic from endpoint samples of speed amplitude and its derivative."""
    h = b - a
    fa, fb, da, db = _pulse(a), _pulse(b), _slope(a), _slope(b)
    secant = (fb - fa) / h
    local = (fa, da, (3 * secant - 2 * da - db) / h, (da + db - 2 * secant) / h**2)
    return tuple(
        sum(local[j] * comb(j, i) * (-a) ** (j - i) for j in range(i, 4))
        for i in range(4)
    )


def _jet(q, cells):
    """The pulse and its material-argument derivative vanish off its support."""
    if not 0 < q < 1:
        return Q(0), Q(0)
    if cells is None:
        return _pulse(q), _slope(q)
    i = int(q * cells)
    c = _hermite(Q(i, cells), Q(i + 1, cells))
    return sum(v * q**j for j, v in enumerate(c)), sum(
        j * v * q ** (j - 1) for j, v in enumerate(c) if j
    )


class _Moments(NamedTuple):
    square: Q
    incoming: Q
    reflected: Q
    slip: Q
    initial_cross: Q
    reflected_cross: Q
    displacement: Q


@lru_cache(maxsize=8)
def _moments(cells):
    """Exact term-by-term integration of the incident or interpolated pulse.

    In water set r=-4X. For each cross term take a=t+r and b=|t-r|.
    Then 0<b<a<1, t=(a±b)/2 and dt dr = da db/2. The weight is
    lambda D² = (2-t)/4. Prefix moments integrate the entire triangle
    with one sweep, even where its two arguments occupy different cells.
    """
    n = cells or 1
    square = [Q(0)] * 3
    prefix = [Q(0)] * 2
    cross_even = cross_odd = Q(0)
    for i in range(n):
        a, b = Q(i, n), Q(i + 1, n)
        f = PULSE if cells is None else _hermite(a, b)
        # Integral of x^k over [a,b].
        power = [(b**j - a**j) / j for j in range(1, 2 * len(f) + 2)]
        # For d=0,1 the primitive ∫₀ˣ b^d f(b) db is a constant
        # plus ∑ f_j x^(j+d+1)/(j+d+1) on this cell.
        base = [
            prefix[d] - sum(v * a ** (j + d + 1) / (j + d + 1) for j, v in enumerate(f))
            for d in range(2)
        ]
        for j, u in enumerate(f):
            cross_even += u * base[0] * (4 * power[j] - power[j + 1])
            cross_odd += u * base[1] * power[j]
            for k, v in enumerate(f):
                uv = u * v
                m = j + k
                for d in range(3):
                    square[d] += uv * power[m + d]
                cross_even += uv * (4 * power[m + 1] - power[m + 2]) / (k + 1)
                cross_odd += uv * power[m + 2] / (k + 2)
            for d in range(2):
                prefix[d] += u * power[j + d]
    q, m, m2 = square
    incoming = m / 2 - m2 / 8
    return _Moments(
        q,
        incoming,
        3 * q / 8 - incoming,
        q - m + m2 / 4,
        (cross_even + cross_odd) / 16,
        (cross_even - cross_odd) / 16,
        prefix[0] - prefix[1] / 2,
    )


def _rates(t, m):
    """Integrated shear losses and final energy, each quadratic in T."""
    r = 1 - 2 * t
    diagonal = m.incoming + 3 * m.square / 8 + r**2 * m.reflected
    cross = m.initial_cross + r * m.reflected_cross
    solid = 2 * t**2 * m.reflected  # Equal solid drag and stress relaxation.
    drag = diagonal + 2 * cross + solid
    fluid = diagonal - 2 * cross
    slip = 2 * t * (2 - 3 * t) * m.slip  # p*(2-3T) = 2T.
    final = (1 + r**2 + 2 * t**2) * m.square / 4
    if drag + fluid + solid + slip + final != 2 * m.square:
        raise ArithmeticError(
            "横方向の初期エネルギーと終端・散逸の収支が一致しません。"
        )
    return drag, fluid, solid, slip, final


def _quadratics(transmission, m):
    # At any point of the T interval a quadratic is a convex combination
    # of its three Bernstein coefficients. Endpoint checks alone can miss
    # interior extrema. This construction includes the pressure dependency
    # shared by the incident, reflected and transmitted waves.
    samples = [
        _rates(t, m) for t in (transmission.lo, transmission.mid, transmission.hi)
    ]
    for a, b, c in zip(*samples, strict=True):
        mid = 2 * b - (a + c) / 2
        yield I(min(a, mid, c), max(a, mid, c))


def _field(t, x, T, cells):
    decay = 1 - t / 2
    states = []
    if x <= 0:
        r = -4 * x
        R = 1 - 2 * T
        a, da = _jet(t + r, cells)
        b, db = _jet(r - t, cells)
        c, dc = _jet(t - r, cells)
        states.append(
            {
                "material": "water",
                "velocity": _text(decay * (a + b + R * c)),
                "stress": _text(decay * (b + R * c - a)),
                "velocity_X": _text(-4 * decay * (da + db - R * dc)),
                "acceleration": _text(decay * (da - db + R * dc) - (a + b + R * c) / 2),
            }
        )
    if x >= 0:
        c, dc = _jet(t - x, cells)
        v = decay * T * c
        states.append(
            {
                "material": "solid",
                "velocity": _text(v),
                "stress": _text(-2 * v),
                "velocity_X": _text(-decay * T * dc),
                "acceleration": _text(T * (decay * dc - c / 2)),
            }
        )
    return states


def _error(cells):
    # For this quartic the interpolation remainder on [a,b] is
    # 16(q-a)²(q-b)² ≤ h⁴. The reconstruction keeps the axial problem.
    d, e = Q(1, cells**3), Q(1, cells**4)
    return {
        "pulse": e,
        "fluid_velocity": 2 * e,
        "fluid_stress": 2 * e,
        "solid_velocity": e,
        "solid_stress": 2 * e,
        "fluid_velocity_X": 96 * d,
        "fluid_acceleration": 24 * d + 3 * e / 2,
        "solid_velocity_X": 4 * d,
        "solid_acceleration": 4 * d + e / 4,
        "fluid_displacement": 2 * e,
        "solid_displacement": e,
        "slip_displacement": 2 * e,
        "shock": Q(0),
        "drag": 20 * e,
        "fluid": 16 * e,
        "solid": 4 * e,
        "slip": 12 * e,
    }


def _box(pair):
    return I(*map(Q, pair))


def _axial_change(data):
    """Integrate final minus initial energy over the whole material line.

    For piecewise constant energy E with fixed far states this difference
    is the change of -sum(X*[E]), with [E] = E_right-E_left. Initially
    all jumps sit at X=0 or have zero jump energy. The smooth fan adds
    -integral X(r) E'(r) dr. No work or loss rate enters this evaluation.
    """
    thin = data["thin_layer"]
    waves = data["waves"]
    g = Q(thin["initial_surface"])
    s = 1 - _box(thin["impact_time"])
    gas_x = _box(thin["gas_shock"]["X"])
    gas_u = _box(thin["surface_velocity"])
    lo = _box(thin["r"])
    hi = _box(data["pressure"]).sqrt().sqrt()
    # Across the material contact the stored energies coincide while
    # the kinetic densities use rho=1 and rho=4 on the two sides.
    change = -gas_x * (lo**2 + gas_u**2 / 2 - 1) - g * (3 * gas_u**2 / 2)
    u = _box(data["interface_displacement"])  # constant normal velocity
    root = I(2).sqrt()
    offset = u - root * hi

    def fan(r):
        # X = g+s*r³/√2, E = r² + 2(offset+√2 r)², E' = 10r+4√2 offset.
        return g * (5 * r**2 + 4 * root * offset * r) + s * (
            root * r**5 + offset * r**4
        )

    change += fan(lo) - fan(hi)

    def solid(j, v):
        return 1 / j + (j**2 - 1) ** 2 + v**2

    initial = solid(release.J0, release.U0)
    inside = solid(_box(data["z"]), u)
    # Combine shared boundaries before enclosing the two jumps. The
    # intermediate density only occurs in the thin region between fronts.
    front = _box(waves["release"]["speed"])
    change += front * (inside - initial)
    if "compression" in waves:
        y = data["y"]
        middle = solid(
            I(Q(y)) if isinstance(y, str) else _box(y),
            _box(data["intermediate_velocity"]),
        )
        change += (_box(waves["compression"]["speed"]) - front) * (middle - initial)
    return change


class _Axial(NamedTuple):
    change: I
    supply: I
    shock_box: list[str]


def _account(T, axial, cells, point, *, summary=False):
    shock = _box(axial.shock_box)
    m = _moments(cells)
    values = tuple(_quadratics(T, m))
    heat = dict(zip(CHANNELS, (shock, *values[:-1]), strict=True))
    final = values[-1]
    initial = I(2 * m.square)
    if min(x.lo for x in heat.values()) <= 0:
        raise ArithmeticError("各散逸の正性を確認できません。")
    balance = axial.change + final - initial + sum(heat.values()) - axial.supply
    if not balance.lo <= 0 <= balance.hi:
        raise ArithmeticError("エネルギー収支の区間がゼロを含みません。")
    result = {"heat": {k: _text(x) for k, x in heat.items()}, "balance": _text(balance)}
    # Preserve the original decimal endpoints, including trailing zeroes.
    result["heat"]["shock"] = list(axial.shock_box)
    if cells is not None:
        bound = _error(cells)
        result["heat_enclosure"] = {
            k: _text(I(x.lo - bound[k], x.hi + bound[k])) for k, x in heat.items()
        }
        result["heat_enclosure"]["shock"] = list(axial.shock_box)
    if summary:
        return result
    half = Q(3, 4) * _jet(Q(1, 2), cells)[0]
    result.update(
        {
            "initial_energy": _text(initial),
            "final_energy": _text(final),
            "interface": {
                "time": "1/2",
                "fluid_velocity": _text((2 - 2 * T) * half),
                "solid_velocity": _text(T * half),
                "traction": _text(-2 * T * half),
                "fluid_displacement": _text((2 - 2 * T) * m.displacement),
                "solid_displacement": _text(T * m.displacement),
                "slip_displacement": _text((2 - 3 * T) * m.displacement),
                "displacement_time": "1",
            },
        }
    )
    if point is not None:
        result["point_states"] = _field(*point, T, cells)
    return result


def _branch(data, cells, point, levels, grid_only):
    p = I(*map(Q, data["pressure"]))
    if not 1 < p.lo <= p.hi < Q("1.3"):
        raise ArithmeticError("法線圧力が対象の範囲にありません。")
    # Monotone endpoint transform retains narrow bounds for all split waves.
    T = I(2 * p.lo / (2 + 3 * p.lo), 2 * p.hi / (2 + 3 * p.hi))
    axial = _Axial(
        _axial_change(data),
        -release._pressure(release.J0) * release.U0,
        data["thin_layer"]["total_loss"],
    )
    residual = axial.change + _box(axial.shock_box) - axial.supply
    if not residual.lo <= 0 <= residual.hi:
        raise ArithmeticError("軸方向のエネルギー収支の区間がゼロを含みません。")
    return {
        "y": data["y"],
        "pressure": data["pressure"],
        "T": _text(T),
        "R": _text(1 - 2 * T),
        "axial_change": _text(axial.change),
        "axial_supply": _text(axial.supply),
        "axial_balance": _text(residual),
        **({} if grid_only else _account(T, axial, None, point)),
        "grid": _account(T, axial, cells, point),
        "refinement": {
            str(n): _account(T, axial, n, None, summary=True) for n in levels
        },
    }


def solve(cells=16, *, point=None, grid_only=False):
    """Compare the thin-layer release with sampled shear data at t=1.

    The optional point is (t,X) in exact decimal or fractional notation.
    Both shear traces are returned at X=0. Derivatives are in the material
    coordinate. Bounds for the Hermite approximation also cover material
    velocity gradients, acceleration and the two contact displacements.
    grid_only uses just the requested grid, without control moments or
    a second grid. Longitudinal pressure and shock loss always come from
    the interval solver for the release.
    """
    if type(cells) is not int or not 2 <= cells <= 4096:
        raise ValueError("格子数は2〜4096の整数で指定してください。")
    if point is not None:
        if not isinstance(point, (tuple, list)) or len(point) != 2:
            raise ValueError("時刻と物質座標を指定してください。")
        point = tuple(map(rational, point))
        if not (0 <= point[0] <= 1 and Q(-1, 2) <= point[1] <= 1):
            raise ValueError("時刻は0〜1、物質座標は−1/2〜1で指定してください。")
    with precision(256):
        data = release.solve()
        levels = (cells,) if grid_only else sorted({cells, *LEVELS})
        report = {
            "cells": cells,
            "error_bounds": {
                str(n): {k: _text(I(v))[1] for k, v in _error(n).items()}
                for n in levels
            },
            "direct": _branch(data["direct"], cells, point, levels, grid_only),
            "split": [
                _branch(v, cells, point, levels, grid_only) for v in data["split"]
            ],
            "split_family": _branch(
                data["split_family"], cells, point, levels, grid_only
            ),
        }
        # Compare the two patterns using only the interpolation certificates.
        # A signed interval that straddles zero is inconclusive.
        report["direct_minus_split"] = {
            str(n): {
                k: _text(
                    I(
                        *map(
                            Q,
                            report["direct"]["refinement"][str(n)]["heat_enclosure"][k],
                        )
                    )
                    - I(
                        *map(
                            Q,
                            report["split_family"]["refinement"][str(n)][
                                "heat_enclosure"
                            ][k],
                        )
                    )
                )
                for k in CHANNELS
            }
            for n in levels
        }
        if point is not None:
            report["point"] = list(map(str, point))
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cells", type=int, default=16, help="入射パルスを補間する格子数"
    )
    parser.add_argument(
        "--point", nargs=2, metavar=("TIME", "X"), help="時刻と物質座標"
    )
    parser.add_argument(
        "--grid-only",
        action="store_true",
        help="指定格子だけで評価し、連続パルスと他の格子での検算を省く",
    )
    args = parser.parse_args(
        [
            " " + token
            if token.startswith("-")
            and (token[1:2].isdigit() or token.startswith("-."))
            else token
            for token in sys.argv[1:]
        ]
    )
    try:
        output = solve(args.cells, point=args.point, grid_only=args.grid_only)
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(output, separators=(",", ":")))


if __name__ == "__main__":
    main()
