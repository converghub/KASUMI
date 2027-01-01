"""Thermally coupled shear rays on the direct thin-layer release branch.

Each directed coordinate runs from 0 to 1 in unit travel time. Arrays
carry *closed ranges over entire cells*, separate from the nodal bounds.
The update integrates a characteristic by one mesh width. Every source
on that path lies in a computed space-time box, including the two boxes
needed by a non-nodal path. No comparison solution enters the enclosure.

The longitudinal shock warms the same reservoir as interfacial drag,
slip and the two bulk relaxation mechanisms. A second solve freezes
the relaxation coefficient, retaining the same pressure and impact time.
The two velocities are also compared by enclosing their difference PDE.
"""

import argparse
import json
from fractions import Fraction as Q
from math import ceil, floor
from typing import NamedTuple

import numpy as np

from . import antiplane, release
from .cubic_flux import rational
from .impact_interval import I, precision
from .transmission import _text

# Arrays have shape (2,6,N), low then high. S is the integer scale for
# state and rate coefficients. Products are at scale S². A ray is bounded
# by 1, a pair difference by 2, and the comparison field by 2. Squares
# are only formed for the individual solutions, hence at most 4*S² < 2^63.
# In the comparison PDE the jump (<=4*S) multiplies S/32. For heat
# and energy differences, _product_sum rounds both factors outward at
# scale S/2 first, bounding every endpoint product by 4*S² = 2^62.
S = 1 << 30
COLD = (S // 32, S // 32)
E0 = Q(32, 315)
MOMENTUM = Q(8, 15)
CHANNELS = ("drag", "fluid", "solid", "slip")
LAYERS = ("gas", "water", "solid")


def _interval(pair):
    return I(*map(Q, pair))


def _fixed(box):
    return floor(box.lo * S), ceil(box.hi * S)


def _unpack(a):
    return I(Q(int(a[0]), S), Q(int(a[1]), S))


class Axial(NamedTuple):
    pressure: I
    hit: I
    water: I
    solid: I
    gas: I
    shock: I
    change: I
    supply: I
    front: I
    stretch: I

    def at(self, t):
        # The shock rates are positive. Enclose the arriving water wave
        # and the transmitted gas wave separately, including impact.
        water = I(min(t, self.hit.lo), min(t, self.hit.hi))
        gas = I(max(0, t - self.hit.hi), max(0, t - self.hit.lo))
        return self.solid * t + self.water * water + self.gas * gas


def _axial(data=None):
    if data is None:
        data = release.solve()["direct"]
    layer = data["thin_layer"]
    waves = data["waves"]
    solid = _interval(waves["release"]["loss_rate"])
    if "compression" in waves:
        solid += _interval(waves["compression"]["loss_rate"])
    a = Axial(
        _interval(data["pressure"]),
        _interval(layer["impact_time"]),
        _interval(waves["water"]["loss_rate"]),
        solid,
        _interval(layer["gas_shock"]["loss_rate"]),
        _interval(layer["total_loss"]),
        antiplane._axial_change(data),
        -release._pressure(release.J0) * release.U0,
        _interval(waves["water"]["speed"]),
        _interval(data["water_stretch"]),
    )
    if not (
        1 < a.pressure.lo <= a.pressure.hi < Q("1.3")
        and 0 < a.hit.lo <= a.hit.hi < 1
        and min(a.water.lo, a.solid.lo, a.gas.lo) > 0
    ):
        raise ArithmeticError("法線方向の状態が適用範囲を外れています。")
    q = a.at(1)
    if q.hi < a.shock.lo or a.shock.hi < q.lo:
        raise ArithmeticError("波ごとの積算と保存されている衝撃散逸が一致しません。")
    return a


def _hull(a, b):
    return np.stack((np.minimum(a[0], b[0]), np.maximum(a[1], b[1])))


def _bound(a, limit):
    result = np.clip(a, -limit, limit)
    if np.any(a[0] > a[1]) or np.any(a[0] > limit) or np.any(a[1] < -limit):
        raise ArithmeticError("特性線の値が保証範囲を外れています。")
    return result


def _scatter(trace, b):
    # b is positive. The extrema of a convex blend of two intervals
    # occur at the two lower or the two upper endpoints, respectively.
    def turn(x, y):
        a, c = map(int, x)
        d, e = map(int, y)
        lo = a + min((d - a) * r for r in b) // S
        hi = c - min((c - e) * r for r in b) // S
        return lo, hi

    result = trace[:, [1, 0, 3, 2, 5, 4]].copy()
    lo, hi = map(int, trace[:, 0] + trace[:, 3])
    result[:, 1] = result[:, 2] = (lo // 2, -(-hi // 2))
    result[:, 3] = turn(trace[:, 2], trace[:, 5])
    result[:, 4] = turn(trace[:, 5], trace[:, 2])
    return result


def _increment(tube, k):
    # Source enclosures in S² units. Ray pairs contribute with opposite
    # signs at reflected coordinates. Preserve that pairing explicitly.
    jump = tube[:, 1::2, ::-1] - tube[::-1, ::2]
    pair = np.stack(
        (
            np.minimum(k[0] * jump[0], k[1] * jump[0]),
            np.maximum(k[0] * jump[1], k[1] * jump[1]),
        )
    )
    result = np.empty_like(tube)
    result[:, ::2] = pair
    result[:, 1::2] = -pair[::-1, :, ::-1]
    return result


def _total(v):
    # Exact reduction without int64 overflow even for 6*2048 squares.
    # Both limb sums are below 2^47. Recombine as Python integers.
    return (int((v >> 32).sum()) << 32) + int((v & ((1 << 32) - 1)).sum())


def _square_sum(a):
    return _total(np.maximum(0, np.maximum(a[0], -a[1])) ** 2), _total(
        np.maximum(-a[0], a[1]) ** 2
    )


def _product_sum(a, b):
    # Both factors are bounded by 4. Reduce scale to S/2 before
    # multiplication so all four endpoint products fit in int64.
    al, ah = a[0] // 2, -(-a[1] // 2)
    bl, bh = b[0] // 2, -(-b[1] // 2)
    aa, ab, ba, bb = al * bl, al * bh, ah * bl, ah * bh
    lo = _total(np.minimum(np.minimum(aa, ab), np.minimum(ba, bb)))
    hi = _total(np.maximum(np.maximum(aa, ab), np.maximum(ba, bb)))
    return I(Q(lo, (S // 2) ** 2), Q(hi, (S // 2) ** 2))


def _energy(a):
    den = 2 * S * S * a.shape[-1]
    return I(*(Q(v, den) for v in _square_sum(a)))


def _pulse(n):
    # Exact rational endpoints. The only interior extremum is 1/2.
    nodes = np.zeros((2, 6, n + 1), dtype=np.int64)
    for j in range(n + 1):
        v = 8 * S * j**2 * (n - j) ** 2
        nodes[:, 2, j] = nodes[:, 3, j] = v // n**4, -(-v // n**4)
    cells = _hull(nodes[:, :, :-1], nodes[:, :, 1:])
    if n % 2:
        cells[1, 2:4, n // 2] = S // 2
    return cells, nodes


def _tube(cells, b, limit):
    n = cells.shape[-1]
    # A backward path leaves its rectangle through the bottom or the
    # previous cell. At x=0 it continues in a convex combination of exit
    # rays. The two legs together have length <=h, so one h/8 allowance
    # suffices (h/4 for hot minus frozen).
    starts = np.empty_like(cells)
    starts[:, :, 1:] = cells[:, :, :-1]
    starts[:, :, 0] = _scatter(cells[:, :, -1], b)
    tube = _hull(cells, starts)
    margin = -(-limit // (8 * n))
    tube[0] -= margin
    tube[1] += margin
    return _bound(tube, limit)


def _advance(cells, nodes, src, b, limit):
    n = cells.shape[-1]
    inc = np.stack((src[0] // (n * S), -(-src[1] // (n * S))))
    # Each nodal characteristic stays in one rectangle.
    final = np.empty_like(nodes)
    final[:, :, 1:] = nodes[:, :, :-1] + inc
    final[:, :, 0] = _scatter(final[:, :, -1], b)
    # The whole outflow over the step has a characteristic foot in
    # the last cell. Its path can be shorter than h, including zero.
    zero = np.zeros((2, 6), dtype=np.int64)
    out = _bound(cells[:, :, -1] + _hull(zero, inc[:, :, -1]), limit)
    result = np.empty_like(cells)
    result[:, :, 1:] = cells[:, :, :-1] + _hull(inc[:, :, :-1], inc[:, :, 1:])
    result[:, :, 0] = _scatter(out, b) + _hull(zero, inc[:, :, 0])
    return _bound(result, limit), _bound(final, limit), out


def _heat(tube, out, k, slip):
    # Contact powers use exit traces. Integrate bulk power on each
    # material once, using the even ray and the reflected odd ray.
    n = tube.shape[-1]

    def bulk(jump):
        lo, hi = _square_sum(jump)
        den = S**3 * n * n
        return I(Q(lo * k[0], den), Q(hi * k[1], den))

    jump = tube[:, ::2] - tube[::-1, 1::2, ::-1]
    drag = (_unpack(out[:, 0]) - _unpack(out[:, 3])) ** 2 / (4 * n)
    contact = (_unpack(out[:, 2]) - _unpack(out[:, 5])) ** 2 * slip / n
    return (drag, bulk(jump[:, :2]), bulk(jump[:, 2]), contact)


def _sensitivity(tube, cold, delta, out, cout, dout, k, slip):
    # k*u² - k0*v² = (k-k0)*u² + k0*(u-v)*(u+v).
    n = tube.shape[-1]

    def jump(x):
        return x[:, ::2] - x[::-1, 1::2, ::-1]

    def bulk(a, c, d):
        lo, hi = _square_sum(a)
        extra = I(Q(lo * (k[0] - COLD[0]), S**3), Q(hi * (k[1] - COLD[1]), S**3))
        return (extra + _product_sum(d, a + c) / 32) / (n * n)

    def face(a, i, j):
        return _unpack(a[:, i]) - _unpack(a[:, j])

    def change(i, j):
        return face(dout, i, j) * (face(out, i, j) + face(cout, i, j)) / n

    a, c, d = map(jump, (tube, cold, delta))
    return (
        change(0, 3) / 4,
        bulk(a[:, :2], c[:, :2], d[:, :2]),
        bulk(a[:, 2], c[:, 2], d[:, 2]),
        slip * change(2, 5),
    )


def _feedback(axial, E, previous, upper):
    # The positive heat production also brackets H_a(t)+E0-E(t)
    # independently of the width of the instantaneous energy.
    energy = axial + E0 - E
    heat = axial + sum(previous) + I(0, upper)
    theta = I(max(energy.lo, heat.lo), min(energy.hi, heat.hi))
    return _fixed((1 + I(min(1, theta.lo), min(1, theta.hi))) / 32)


def _refine_delta(diff, tube, src, b):
    # The crude h/4 margin can swamp the small difference. Re-use
    # the source bounds to enclose any partial traversal more tightly.
    n = tube.shape[-1]
    inc = np.stack(
        (np.minimum(0, src[0] // (n * S)), np.maximum(0, -(-src[1] // (n * S))))
    )
    result = np.empty_like(tube)
    result[:, :, 1:] = _hull(diff[:, :, :-1], diff[:, :, 1:]) + _hull(
        inc[:, :, :-1], inc[:, :, 1:]
    )
    out = diff[:, :, -1] + inc[:, :, -1]
    result[:, :, 0] = _hull(diff[:, :, 0], _scatter(out, b)) + inc[:, :, 0]
    return _bound(
        np.stack((np.maximum(result[0], tube[0]), np.minimum(result[1], tube[1]))),
        2 * S,
    )


def _contacts(nodes):
    enter = list(map(_unpack, nodes[:, :, 0].T))
    leave = list(map(_unpack, nodes[:, :, -1].T))
    return {
        "gas_at_water": (leave[0] + enter[1]) / 2,
        "water_at_gas": (enter[2] + leave[3]) / 2,
        "water_at_solid": (leave[2] + enter[3]) / 2,
        "solid_at_water": (enter[4] + leave[5]) / 2,
        "water_solid_traction": enter[3] - leave[2],
    }


def _report(cells, nodes, heat, axial, full_width):
    """mass is transverse momentum. Widths are for individual rays.

    max_slab_width covers all space-time boxes and max_node_width covers
    only the final nodes. These are full interval widths, not radii.
    """
    n = cells.shape[-1]
    energy = _energy(cells)
    mass = I(*(Q(int(row.sum()), S * n) for row in cells))
    totals = {"shock": axial.shock, **dict(zip(CHANNELS, heat, strict=True))}
    # The signed axial mechanical change is an independent integral over
    # front positions and the rarefaction, not the shock amount negated.
    balance = axial.change + energy - E0 + sum(totals.values()) - axial.supply
    if not mass.lo <= MOMENTUM <= mass.hi or not balance.lo <= 0 <= balance.hi:
        raise ArithmeticError("運動量またはエネルギー収支を包絡できません。")
    return {
        "mass": _text(mass),
        "energy": _text(energy),
        "balance": _text(balance),
        "heat": {name: _text(box) for name, box in totals.items()},
        "contact": {name: _text(value) for name, value in _contacts(nodes).items()},
        "max_slab_width": _text(I(Q(full_width, S)))[1],
        "max_node_width": _text(I(Q(int((nodes[1] - nodes[0]).max()), S)))[1],
    }


def _sample(cells, nodes, x):
    # x increases physically from left to right in each layer.
    # The odd coordinate runs in reverse, so the two members of a pair
    # are sampled at x and 1-x, respectively.
    n = cells.shape[-1]
    j = int(x * n)
    if nodes is not None and x * n == j:
        forward = nodes[:, ::2, j]
        backward = nodes[:, 1::2, n - j]
    else:
        j = min(j, n - 1)
        forward = cells[:, ::2, j]
        backward = cells[:, 1::2, n - 1 - j]
    result = {}
    for i, name in enumerate(LAYERS):
        a, c = _unpack(forward[:, i]), _unpack(backward[:, i])
        result[name] = {
            "right": _text(a),
            "left": _text(c),
            "velocity": _text((a + c) / 2),
            "traction": _text(c - a),
        }
    return result


class _Lag(NamedTuple):
    """D for fixed k, E = D_fixed - D_hot and their time integrals."""

    D: I
    E: I
    B: I
    gap: I

    def advance(self, start, end, k):
        # Both D' = 1-2*k*D lie in [0,1] since 0<=D<=t<=1/16.
        # E>=0 by lag_lt. E'=2*(k-k0)*D_hot - E/16.
        h = end - start
        factor = 2 * (_unpack(k) - Q(1, 32))
        if not (0 <= factor.lo <= factor.hi <= Q(1, 16)):
            raise ArithmeticError("渦度計算の緩和率が範囲外です。")
        dc = I(self.D.lo, min(end, self.D.hi + h))
        # First bound E on the whole time slab using D_hot <= end.
        envelope = self.E.hi + h * factor.hi * end
        delta = I(max(0, self.E.lo - h * envelope / 16), envelope)
        dh = I(max(0, dc.lo - delta.hi), min(end, dc.hi - delta.lo))
        slope = 1 - dc / 16
        growth = factor * dh - delta / 16
        # Integrate the same derivative ranges a second time. For
        # B'=D the increment is h*D(start) + h²/2 * range(D').
        return _Lag(
            self.D + h * slope,
            self.E + h * growth,
            self.B + h * self.D + (h * h / 2) * slope,
            self.gap + h * self.E + (h * h / 2) * growth,
        )

    def curl(self, y):
        p1 = ((32 * y - 48) * y + 16) * y
        p3 = 192 * y - 96
        frozen = 2 * (p1 + p3 * self.B)
        change = -2 * p3 * self.gap
        return {"frozen": frozen, "hot": frozen + change, "hot_minus_frozen": change}


def _curl(axial, states, lag):
    """Recover one-sided vorticity at the *same* water shock at t=1/16.

    Lean measured_curl proves that the water speed is locally quartic
    for this packet and that the material derivative is the stencil below.
    Time or space requests between nodes use full space-time or cell bounds.
    """
    t = Q(1, 16)
    x = axial.front * t
    y = 1 + 2 * x
    if not (
        Q("0.87") < y.lo <= y.hi < Q("0.925")
        and 0 < axial.stretch.lo <= axial.stretch.hi < 1
        and t < axial.hit.lo
    ):
        raise ArithmeticError("水中の衝撃波が渦度の保証範囲を外れています。")
    q = 100 * y - 87
    # q = 100*(1+2*X)-87. Derivative coefficients of the five
    # Lagrange polynomials at q, including dq/dX = 200.
    rows = (
        (30, 70, 50, 24),
        (27, 52, 24, -6),
        (24, 38, 12, 4),
        (21, 28, 8, -6),
        (18, 22, 6, 24),
    )
    weights = [200 * (((4 * q - a) * q + b) * q - c) / d for a, b, c, d in rows]
    result = {
        "time": str(t),
        "X": _text(x),
        "y": _text(y),
        "stretch": _text(axial.stretch),
    }
    moment = lag.curl(y)
    result["stencil"] = {}
    result["memory"] = {}
    values = {}
    for mode, state in states.items():
        speeds = [
            _interval(_sample(*state, Q(i, 100))["water"]["velocity"])
            for i in range(87, 92)
        ]
        # Two representations of the same derivative. A disjoint pair
        # indicates an error, even when a single interval looks plausible.
        stencil = sum(w * v for w, v in zip(weights, speeds, strict=True))
        clock = moment[mode]
        result["stencil"][mode] = _text(stencil)
        result["memory"][mode] = _text(clock)
        if max(stencil.lo, clock.lo) > min(stencil.hi, clock.hi):
            raise ArithmeticError("5点の渦度と時間係数から求めた渦度が一致しません。")
        upstream = I(max(stencil.lo, clock.lo), min(stencil.hi, clock.hi))
        values[mode] = upstream
        result[mode] = {
            "upstream": _text(upstream),
            "downstream": _text(upstream / axial.stretch),
        }
    change = values["hot"] - values["frozen"]
    delta = values["hot_minus_frozen"]
    if (
        change.hi < delta.lo
        or delta.hi < change.lo
        or delta.lo >= 0  # stronger_curl rules out a nonnegative-only range
        or max(values["hot"].lo, values["frozen"].lo) > Q(-1, 16)
    ):
        raise ArithmeticError("渦度の包絡と解析的な傾きの上限または差が整合しません。")
    return result


def _profile(cells, nodes):
    n = cells.shape[-1]
    out = {k: {"velocity": [], "traction": []} for k in LAYERS}
    for j in range(n + 1):
        data = _sample(cells, nodes, Q(j, n))
        for key, fields in out.items():
            for field, values in fields.items():
                values.append(data[key][field])
    return out


def _validate_observation(cells, point, profile):
    if type(cells) is not int or not 2 <= cells <= 2048:
        raise ValueError("格子数は2〜2048の整数で指定してください。")
    if point is not None:
        if not isinstance(point, (tuple, list)) or len(point) != 2:
            raise ValueError("時刻と各層の正規化座標を指定してください。")
        point = tuple(map(rational, point))
        if any(x < 0 or x > 1 for x in point):
            raise ValueError("時刻と各層の正規化座標を0〜1で指定してください。")
    if profile is not None:
        profile = rational(profile)
        if not 0 <= profile <= 1:
            raise ValueError("断面の時刻を0〜1で指定してください。")
    return point, profile


def solve(cells=256, *, point=None, profile=None):
    """Return continuum enclosures for the two thermal interventions."""
    point, profile = _validate_observation(cells, point, profile)
    with precision(256):
        return _solve(cells, _axial(), point, profile)


def _solve(n, axial, point, profile, *, capture=None):
    b = axial.pressure / (1 + axial.pressure)
    fraction = _fixed(b)
    slip = b * (1 - b)
    hot, nodes = _pulse(n)
    frozen, other = hot, nodes
    diff, dnodes = np.zeros_like(hot), np.zeros_like(nodes)
    hot_heat = cold_heat = diff_heat = [I(0)] * 4
    width = cold_width = 0
    comparison = {}
    observation = {}
    lag = _Lag(I(0), I(0), I(0), I(0))

    def observe(start, end, a, c, d):
        # At a time node use the stored nodal values. Otherwise use
        # the full space-time enclosures for the requested time.
        def matches(t):
            return start == t * n == end or start < t * n < end

        states = {"hot": a, "frozen": c, "hot_minus_frozen": d}
        if matches(Q(1, 16)):
            observation["curl"] = _curl(axial, states, lag)
        if point is not None and matches(point[0]):
            t, x = point
            observation["point"] = {
                "time": str(t),
                "x": str(x),
                **{name: _sample(*field, x) for name, field in states.items()},
            }
        if profile is not None and matches(profile):
            observation["profile"] = {
                "time": str(profile),
                "x": [str(Q(m, n)) for m in range(n + 1)],
                **{name: _profile(*field) for name, field in states.items()},
            }

    for j in range(n):
        observe(j, j, (hot, nodes), (frozen, other), (diff, dnodes))
        tube = _tube(hot, fraction, S)
        cold = _tube(frozen, fraction, S)
        delta = _tube(diff, fraction, 2 * S)
        H = I(axial.at(Q(j, n)).lo, axial.at(Q(j + 1, n)).hi)
        # A first enclosure of all powers over this time step uses
        # the universal rate bound k<=1/16. Its contact traces are
        # contained in the last space-time rectangle of every ray.
        upper = sum(_heat(tube, tube[:, :, -1], (COLD[0], S // 16), slip)).hi
        k = _feedback(H, _energy(tube), hot_heat, upper)
        if 16 * j < n:
            lag = lag.advance(Q(j, n), min(Q(j + 1, n), Q(1, 16)), k)
        hot_src = _increment(tube, k)
        cold_src = _increment(cold, COLD)
        # This is the difference equation, not a subtraction of
        # independent intervals for two close solutions.
        diff_src = _increment(delta, COLD) + _increment(
            tube, (k[0] - COLD[0], k[1] - COLD[1])
        )
        delta = _refine_delta(diff, delta, diff_src, fraction)
        diff_src = _increment(delta, COLD) + _increment(
            tube, (k[0] - COLD[0], k[1] - COLD[1])
        )
        observe(j, j + 1, (tube, None), (cold, None), (delta, None))
        hot, nodes, out = _advance(hot, nodes, hot_src, fraction, S)
        if capture is not None:
            capture(j + 1, tube, hot, nodes, k)
        frozen, other, cout = _advance(frozen, other, cold_src, fraction, S)
        diff, dnodes, dout = _advance(diff, dnodes, diff_src, fraction, 2 * S)
        diff_heat = [
            a + x
            for a, x in zip(
                diff_heat,
                _sensitivity(tube, cold, delta, out, cout, dout, k, slip),
                strict=True,
            )
        ]
        hot_heat = [
            a + x for a, x in zip(hot_heat, _heat(tube, out, k, slip), strict=True)
        ]
        cold_heat = [
            a + x for a, x in zip(cold_heat, _heat(cold, cout, COLD, slip), strict=True)
        ]
        width = max(width, int((tube[1] - tube[0]).max()))
        cold_width = max(cold_width, int((cold[1] - cold[0]).max()))
        if j + 1 in (n // 2, n):
            change = _contacts(dnodes)
            a, c = _contacts(nodes), _contacts(other)
            for key, d in change.items():
                e = a[key] - c[key]
                if e.lo > d.hi or d.lo > e.hi:
                    raise ArithmeticError("接触値の差の包絡が一致しません。")
            comparison[str(Q(j + 1, n))] = {key: _text(v) for key, v in change.items()}
    observe(n, n, (hot, nodes), (frozen, other), (diff, dnodes))
    denergy = _product_sum(diff, hot + frozen) / (2 * n)
    dbalance = denergy + sum(diff_heat)
    if not dbalance.lo <= 0 <= dbalance.hi:
        raise ArithmeticError(
            "熱帰還の有無による散逸差が機械エネルギー差と整合しません。"
        )
    return {
        "cells": n,
        **observation,
        "pressure": _text(axial.pressure),
        "transmission": _text(b),
        "impact_time": _text(axial.hit),
        "axial_change": _text(axial.change),
        "axial_supply": _text(axial.supply),
        "hot": _report(hot, nodes, hot_heat, axial, width),
        "frozen": _report(frozen, other, cold_heat, axial, cold_width),
        "hot_minus_frozen": comparison,
        "heat_change": {
            "shock": ["0", "0"],
            **{key: _text(v) for key, v in zip(CHANNELS, diff_heat, strict=True)},
        },
        "energy_change": _text(denergy),
        "balance_change": _text(dbalance),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cells", type=int, default=256, help="各特性座標と時刻の分割数"
    )
    parser.add_argument(
        "--point",
        nargs=2,
        metavar=("TIME", "X"),
        help="時刻と各層の左端からの正規化座標（0〜1）",
    )
    parser.add_argument(
        "--profile", metavar="TIME", help="各層の時刻断面を全節点で出力（0〜1）"
    )
    args = parser.parse_args()
    try:
        data = solve(args.cells, point=args.point, profile=args.profile)
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(data, separators=(",", ":")))


if __name__ == "__main__":
    main()
