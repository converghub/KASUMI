"""Outward interval replay of Kasumi.Echo on a unit time slab.

The unknown shock and reflected wave use inverse characteristic clocks.
Store just the changes in their primitives, so that interval dependency
does not hide the small change caused by the drive. No comparison solution
is used to enclose either run. The Python arithmetic is outside Lean.
"""

import argparse
import json
from bisect import bisect_right
from fractions import Fraction as Q
from math import ceil, floor

import numpy as np

from . import release
from . import thermal_rays as rays
from .cubic_flux import rational
from .impact_interval import I, precision
from .thermal_piston import _gross, _intersect
from .transmission import _text

LAG = Q(1, 5)
HALF = Q(1, 2)
PROBE = Q(1, 16)
ZERO = I(0)


def _positive(x):
    return I(max(0, x.lo), max(0, x.hi))


DEFAULT_WAVE = "2,9/4"


class _Wave:
    """Piecewise linear incoming characteristic with constant extensions.

    Knots are equally spaced on [0,1], independent of the solver mesh.
    A corner of the signal may occur strictly inside a transport cell.
    """

    def __init__(self, spec=DEFAULT_WAVE):
        if not isinstance(spec, str):
            raise TypeError("入射波の値をコンマ区切りで指定してください。")
        self.knots = tuple(rational(v.strip()) for v in spec.split(","))
        self.m = len(self.knots) - 1
        if self.m < 1 or not all(2 <= v <= 3 for v in self.knots):
            raise ValueError("入射波は2以上3以下の値を2個以上指定してください。")
        self.f, self.sq, self.q = [Q(0)], [Q(0)], [ZERO]
        for j in range(self.m):
            u = Q(1, self.m)
            a, b = self.knots[j : j + 2]
            self.f.append(self.f[-1] + u * (a + b) / 2)
            self.sq.append(self.sq[-1] + u * (a * a + a * b + b * b) / 3)
            self.q.append((self.q[-1] + self._q(a, b, u)).outward())
        # Index 0 in this table inverts F itself for the impact time.
        self.clocks = [self.f] + [
            [Q(j, self.m) + k * f for j, f in enumerate(self.f)] for k in (1, 2)
        ]

    def _segment(self, t):
        j = min(self.m, max(0, floor(t * self.m)))
        u = t - Q(j, self.m)
        a = self.knots[j]
        b = a if t <= 0 or j == self.m else a + (self.knots[j + 1] - a) * self.m * u
        return j, u, a, b

    def base(self, t):
        a = self._segment(t.lo)[-1]
        if t.lo == t.hi:
            return I(a)
        b = self._segment(t.hi)[-1]
        inside = self.knots[
            max(0, ceil(t.lo * self.m)) : max(0, floor(t.hi * self.m) + 1)
        ]
        return I(min((a, b) + inside), max((a, b) + inside))

    def primitive(self, t):
        j, u, a, b = self._segment(t)
        return I(self.f[j] + u * (a + b) / 2)

    @staticmethod
    def _q(a, b, u):
        # Integral of v^2/(1+2v) on a segment with endpoint values a,b.
        # Avoid log cancellation on almost flat segments.
        if u == 0 or a == b:
            return I(u * a * a / (1 + 2 * a))
        if abs(b - a) < Q(1, 10**30):
            x = I(min(a, b), max(a, b))
            return u * x * _echo(x)
        return u * (a + b - 1) / 4 + I((1 + 2 * b) / (1 + 2 * a)).log() * u / (
            8 * (b - a)
        )

    def _integrals(self, r):
        j, u, a, b = self._segment(r)
        return self.sq[j] + u * (a * a + a * b + b * b) / 3, self.q[j] + self._q(
            a, b, u
        )

    def square(self, r):
        return I(self._integrals(r.lo)[0], self._integrals(r.hi)[0])

    def reflected(self, r):
        return I(self._integrals(r.lo)[1].lo, self._integrals(r.hi)[1].hi)

    def loss(self, r):
        sq, reflected = self._integrals(r)
        return (sq - reflected - Q(2, 3) * self.primitive(r)) / 256

    def _root(self, n, s):
        clock = self.clocks[n]
        j = max(0, bisect_right(clock, s) - 1)
        k = n or 1
        c = int(n != 0) + k * self.knots[j]
        z = s - clock[j]
        if z <= 0 or j == self.m:
            return I(Q(j, self.m) + z / c)
        m = self.m * (self.knots[j + 1] - self.knots[j])
        return Q(j, self.m) + 2 * z / (c + I(c * c + 2 * k * m * z).sqrt())

    def inverse(self, n, x):
        """Increasing inverse, including negative time on the left."""
        if x.lo == x.hi:
            return self._root(n, x.lo)
        return I(self._root(n, x.lo).lo, self._root(n, x.hi).hi)

    def reflected_value(self, s):
        return _echo(self.base(self.inverse(2, s)))


def _echo(a):
    return I(a.lo / (1 + 2 * a.lo), a.hi / (1 + 2 * a.hi))


class _Integral:
    """Prefix integral of a nonnegative rate enclosed on whole cells."""

    def __init__(self, n):
        self.n = n
        self.rates = []
        self.values = [ZERO]

    def append(self, rate):
        if rate.lo < 0:
            raise ArithmeticError("累積量に負の増分があります。")
        self.rates.append(rate)
        self.values.append((self.values[-1] + rate / self.n).outward())

    def _at(self, x):
        if x <= 0:
            return ZERO
        j = floor(x * self.n)
        if x * self.n > len(self.rates):
            raise ArithmeticError("未計算の履歴を参照しています。")
        if j == x * self.n:
            return self.values[j]
        return self.values[j] + (x - Q(j, self.n)) * self.rates[j]

    def __call__(self, x):
        if x.lo == x.hi:
            return self._at(x.lo)
        return I(self._at(x.lo).lo, self._at(x.hi).hi)


class _Column:
    def __init__(self, n, wave=None):
        self.wave = wave if wave is not None else _Wave()
        self.n = n
        self.boost = _Integral(n)
        self.square = _Integral(n)
        self.reflected = _Integral(n)
        self.generation = _Integral(n)
        self.supply = ZERO
        self.left_energy = ZERO

    def _boost(self, j):
        return self.boost.rates[j] if j >= 0 else ZERO

    def _cell(self, j):
        return I(Q(j, self.n), Q(j + 1, self.n))

    def advance_signal(self, j):
        # Changes in a² and q(a)=a²/(1+2a). The factorization also
        # covers the leading cell where the drive is exactly zero.
        b = self.wave.base(self._cell(j))
        delta = self._boost(j - self.n // 5)
        a = b + delta
        slope = (a + b + 2 * a * b) / ((1 + 2 * a) * (1 + 2 * b))
        self.square.append(delta * (a + b))
        self.reflected.append(delta * slope)
        self.generation.append(delta * (a + b - Q(2, 3) - slope) / 256)

    def foot(self, n, t):
        # Start with the entire possible root interval. Intersecting
        # images is safe even if the iteration is stopped early.
        x = I(t)
        if t <= (1 + 2 * n) * LAG:
            return self.wave.inverse(n, x)
        r = I(0, self.wave.inverse(n, x).hi)
        for _ in range(5):
            r = _intersect(r, self.wave.inverse(n, x - n * self.boost(r - LAG)))
        return r

    def impact(self):
        # F(r)=1/2, and t=r+F(r) at the water/gas interface.
        r = I(0, Q(1, 4))
        for _ in range(5):
            z = HALF - self.boost(r - LAG)
            r = _intersect(r, self.wave.inverse(0, z))
        return HALF + r

    def shock(self, t):
        r = self.foot(1, t)

        # G0(a) = [a²-q(a)-2a/3]/256. Its integral increases with r.
        base_loss = self.wave.loss
        loss = I(base_loss(r.lo).lo, base_loss(r.hi).hi) + self.generation(r)
        return t - r, _positive(loss)

    def _drive_at(self, x):
        if x.hi <= 0:
            return ZERO
        a = max(0, ceil(x.lo * self.n) - 1)
        b = min(len(self.boost.rates), floor(x.hi * self.n) + 1)
        if x.hi * self.n > len(self.boost.rates):
            raise ArithmeticError("時刻が駆動履歴の範囲外です。")
        # The rate is continuous. At a mesh node both closed cells
        # enclose it. Use the hull also for an uncertain return time.
        rates = self.boost.rates[a:b]
        return I(0 if x.lo <= 0 else min(i.lo for i in rates), max(i.hi for i in rates))

    def _place(self, t, x):
        s = t + x
        if x < -LAG:
            r = self.wave.inverse(2, I(s))
            return x + (
                self.wave.primitive(t - x) + (s - r) / 2 + self.boost(I(s + LAG))
            ) / 16, r
        r = self.foot(2, s)
        f = self.wave.primitive(t - x) + self.boost(I(t - x - LAG))
        w = (f + (s - r) / 2) / 16 - max(0, x) * Q(1, 8)
        return x + max(0, x - HALF) + _positive(w), r

    def fields(self, t, x):
        """At one material label, enclose placement and both normal traces.

        Use the sheet's right trace. If the front may be on either side
        of x include the intact and the compressed states in the hull.
        """
        if not (0 <= t <= 1 and -HALF <= x <= 1):
            raise ValueError("時刻または物質座標が範囲外です。")
        y, r = self._place(t, x)
        front = t - self.foot(1, t)
        if x > front.hi:
            return y, ZERO, ZERO
        if x < -LAG:
            a = self.wave.base(I(t - x))
            b = _echo(self.wave.base(r)) + self._drive_at(I(t + x + LAG))
        else:
            a = self.wave.base(I(t - x)) + self._drive_at(I(t - x - LAG))
            b = _echo(self.wave.base(r) + self._drive_at(r - LAG))
        v, p = (a + b) / 16, (a - b) / 16
        if x > front.lo:
            v, p = I(min(0, v.lo), max(0, v.hi)), I(min(0, p.lo), max(0, p.hi))
        return y, v, p

    def positions(self, t):
        labels = {"left": -HALF, "driver": -LAG, "contact": Q(0), "surface": HALF}
        return {k: self._place(t, x)[0] for k, x in labels.items()}

    def book(self, j):
        # Boundary work and the reflected part of the final inventory
        # to the left of the source, integrated in physical time.
        t = self._cell(j)
        a = self.wave.base(t + HALF)
        b = self.wave.reflected_value(t - HALF) + self._boost(j - 3 * self.n // 10)
        self.supply += (a**2 - b**2) / (256 * self.n)
        if j >= 7 * self.n // 10:
            self.left_energy += (
                self.wave.reflected_value(t - LAG) + self._boost(j)
            ) ** 2 / self.n

    def energy(self):
        # Final volume inventory. On the right of the sheet, change
        # variables from return time s to r via ds=(1+2a) dr.
        for j in range(self.n, 6 * self.n // 5):
            self.advance_signal(j)
        r = self.foot(1, 1)
        q = self.foot(2, 1 - LAG)
        incident = (
            self.wave.square(I(1 + LAG))
            + self.square.values[-1]
            - self.wave.square(r)
            - self.square(r)
        )
        outgoing = (
            self.wave.reflected(r)
            + self.reflected(r)
            - self.wave.reflected(q)
            - self.reflected(q)
        )
        left = Q(3, 10) * self.wave.knots[-1] ** 2 + self.left_energy
        final = (incident + outgoing + left) / 256 + (1 - r) / 384
        initial = (
            self.wave.square(I(HALF)) + HALF * _echo(I(self.wave.knots[0])) ** 2
        ) / 256
        return initial, final


def _drive(t, gain, gross, spent, n, wave):
    # A two-pass enclosure of the rate over this time cell. The shock
    # only reads strictly earlier boosts, even on the first active cell.
    temp = _intersect(I(Q(19, 20) * gross.lo, gross.hi - spent.lo), I(0, Q(3, 25)))
    incident = wave.base(t + LAG) + wave.reflected_value(t - LAG)
    for _ in range(2):
        delta = gain * t * temp
        power = delta * (incident + delta) / 128
        temp = _intersect(temp, gross - spent - I(0, power.hi / n))
    return delta, power, temp


def _frame(column, t, front, shock, energy, heat, spent):
    gross = _gross(shock, energy, sum(heat))
    theta = _intersect(gross - spent, I(Q(133, 100000) * t, Q(3, 25)))
    return {
        "time": _text(I(t)),
        "front": _text(front),
        **{name: _text(x) for name, x in column.positions(t).items()},
        "heat": {
            "shock": _text(shock),
            **dict(zip(rays.CHANNELS, map(_text, heat), strict=True)),
        },
        "spent": _text(spent),
        "thermal": _text(theta),
    }, theta


def _probe(column, lag):
    r = column.foot(1, PROBE)
    x = PROBE - r
    a = column.wave.base(r)
    stretch = 1 - Q(1, 8) - (a - _echo(a)) / 16
    ahead = -2 * lag.curl(1 - 2 * x)["hot"]
    return {
        "time": _text(I(PROBE)),
        "front": _text(x),
        "stretch": _text(stretch),
        "ahead": _text(ahead),
        "behind": _text(ahead / stretch),
    }


# The difference is multiplied by 16 before fixed point conversion to
# preserve small signals. On the full slab let U=sup |16*(u1-u0)|.
# Convex scattering and zero initial difference give U <= U/8+0.12
# since |16*delta k| <= 0.06. Hence the source is < 1/4, and the
# standard two-unit tube and product bounds apply also at contacts.
SCALE = 16


def _source(tube, dk):
    # _increment assumes nonnegative coefficients. For a signed
    # interval, enclose the positive and negative parts separately.
    l, h = rays._fixed(SCALE * dk)
    plus = rays._increment(tube, (max(l, 0), max(h, 0)))
    minus = rays._increment(tube, (max(-h, 0), max(-l, 0)))
    return plus - minus[::-1]


def _loss_change(a, c, d, out, cout, dout, k0, dk, slip):
    """Exact factorization of each quadratic power before enclosure."""
    n = a.shape[-1]

    def bulk(start, stop):
        def jump(tube):
            return (tube[:, ::2] - tube[::-1, 1::2, ::-1])[:, start:stop]

        x = jump(a)
        lo, hi = rays._square_sum(x)
        norm = I(Q(lo, rays.S**2), Q(hi, rays.S**2))
        cross = rays._product_sum(jump(d), x + jump(c)) / SCALE
        return (dk * norm + rays._unpack(k0) * cross) / (n * n)

    def face(i, j):
        def jump(trace):
            return rays._unpack(trace[:, i]) - rays._unpack(trace[:, j])

        return jump(dout) * (jump(out) + jump(cout)) / (SCALE * n)

    return (face(0, 3) / 4, bulk(0, 2), bulk(2, 3), slip * face(2, 5))


def _compare(n, b, beta, active, passive):
    """March both solutions and their signed transport difference."""
    fraction = rays._fixed(b)
    slip = b * (1 - b)
    diff = np.zeros((2, 6, n), dtype=np.int64)
    nodes = np.zeros((2, 6, n + 1), dtype=np.int64)
    changes = [ZERO] * 4
    rmin = prev_work = Q(0)
    for j in range(n):
        a, out, col, front, spent, _ = next(active)
        c, cout, _, _, _, k0 = next(passive)
        end = Q(j + 1, n)
        r = end - front
        # Compare the shocks at the same time. The clocks give
        # r0-r = integral(delta)/(1+average base). Enclose the
        # integral of G0 on this short interval by its range.
        x = I(rmin, r.hi)
        y = col.wave.inverse(1, I(Q(j, n), end))
        base = col.wave.base(I(x.lo, y.hi))
        gap = col.boost(x - LAG) / (1 + base)
        rate = base * (base - _echo(base) - Q(2, 3)) / 256
        drive = col.generation(x) - gap * rate - I(prev_work, spent.hi)
        delta = rays._tube(diff, fraction, 2 * rays.S)
        for _ in range(3):
            de = rays._product_sum(delta, a + c) / (2 * SCALE * n)
            dk = beta * _intersect(drive - de, I(Q(-3, 25), Q(3, 25))) / 32
            src = rays._increment(delta, k0) + _source(a, dk)
            delta = rays._refine_delta(diff, delta, src, fraction)
        diff, nodes, dout = rays._advance(diff, nodes, src, fraction, 2 * rays.S)
        increments = _loss_change(a, c, delta, out, cout, dout, k0, dk, slip)
        changes = [(u + v).outward() for u, v in zip(changes, increments, strict=True)]
        rmin, prev_work = r.lo, spent.lo

    def finish(march):
        try:
            next(march)
        except StopIteration as done:
            return done.value
        raise ArithmeticError("時間積分の終了時刻が一致しません。")

    on, off = finish(active), finish(passive)
    f, g = on["frames"][-1], off["frames"][-1]
    raw = {
        k: rays._interval(f["heat"][k]) - rays._interval(g["heat"][k])
        for k in f["heat"]
    }
    heat = {
        "shock": raw["shock"],
        **{
            k: _intersect(raw[k], x)
            for k, x in zip(rays.CHANNELS, changes, strict=True)
        },
    }
    thermal = _intersect(
        sum(heat.values()) - spent,
        rays._interval(f["thermal"]) - rays._interval(g["thermal"]),
    )
    change = {"heat": {k: _text(x) for k, x in heat.items()}, "thermal": _text(thermal)}
    return on, off, change


class _Reconstruction:
    """Errors of continuous trials, including times between saved frames.

    z is linear between exact midpoints of saved thermal intervals.
    V is bilinear between ray nodal midpoints. On each rectangle both
    trials are convex combinations of their corner values.
    """

    def __init__(self):
        self.thermal = Q(0)
        self.ray = 0
        self.heat = {key: Q(0) for key in ("shock", *rays.CHANNELS)}

    def add(self, previous, frame, before, after, tube, temp):
        frame["thermalSlab"] = _text(temp)
        slab = rays._interval(frame["thermalSlab"])
        for endpoint in (previous, frame):
            z = rays._interval(endpoint["thermal"]).mid
            self.thermal = max(self.thermal, abs(slab - z).hi)
        for key in self.heat:
            # Each heat is a cumulative nonnegative power.
            a = rays._interval(previous["heat"][key])
            b = rays._interval(frame["heat"][key])
            self.heat[key] = max(
                self.heat[key], b.hi - a.mid, b.mid - a.lo, a.width / 2, b.width / 2
            )
        for nodes in (before, after):
            centers = nodes[0] + nodes[1]
            for corners in (centers[:, :-1], centers[:, 1:]):
                self.ray = max(
                    self.ray,
                    int((2 * tube[1] - corners).max()),
                    int((corners - 2 * tube[0]).max()),
                )

    def bounds(self, gain):
        # Echo.motion_time_error and the clock/input stability lemmas.
        # "axial" compares with the exact motion for z, not with
        # pointwise interpolation of a discontinuous pressure field.
        d = self.thermal
        out = {
            "thermal": d,
            "ray": Q(self.ray, 2 * rays.S),
            "axial": gain * d / 32,
            "front": d / 3,
            "shock": Q(7, 100) * d,
            "power": Q(1, 20) * d,
        }
        return {
            **{k: _text(I(x))[1] for k, x in out.items()},
            "interpolatedHeat": {k: _text(I(x))[1] for k, x in self.heat.items()},
        }


def _run(n, b, gain, beta, wave, capture=None):
    trial = _Reconstruction()
    column = _Column(n, wave)
    fraction = rays._fixed(b)
    slip = b * (1 - b)
    cells, nodes = rays._pulse(n)
    heat = [ZERO] * 4
    spent = shock = ZERO
    lag = rays._Lag(ZERO, ZERO, ZERO, ZERO)
    frames = [_frame(column, Q(0), ZERO, ZERO, I(rays.E0), heat, spent)[0]]
    for j in range(n):
        start, end = Q(j, n), Q(j + 1, n)
        column.advance_signal(j)
        front, loss = column.shock(end)
        tube = rays._tube(cells, fraction, rays.S)
        upper = sum(
            rays._heat(tube, tube[:, :, -1], (rays.COLD[0], rays.S // 16), slip)
        )
        gross = _gross(
            I(shock.lo, loss.hi), rays._energy(tube), sum(heat) + I(0, upper.hi)
        )
        delta, power, temp = _drive(I(start, end), gain, gross, spent, n, wave)
        column.boost.append(delta)
        column.book(j)
        k = rays._fixed((1 + beta * temp) / 32)
        if start < PROBE:
            lag = lag.advance(start, min(end, PROBE), k)
        old_nodes = nodes
        cells, nodes, out = rays._advance(
            cells, nodes, rays._increment(tube, k), fraction, rays.S
        )
        heat = [
            a + h for a, h in zip(heat, rays._heat(tube, out, k, slip), strict=True)
        ]
        shock = loss
        spent = (spent + power / n).outward()
        energy = rays._energy(cells)
        frame, theta = _frame(column, end, front, shock, energy, heat, spent)
        trial.add(frames[-1], frame, old_nodes, nodes, tube, temp)
        frames.append(frame)
        if capture is not None:
            capture(j + 1, tube, cells, nodes, k, column)
        yield tube, out, column, front, spent, k
    initial, final = column.energy()
    normal = final - initial + shock - spent - column.supply
    total = final - initial + energy - rays.E0 + theta - column.supply
    if not (normal.lo <= 0 <= normal.hi and total.lo <= 0 <= total.hi):
        raise ArithmeticError("境界仕事とエネルギーの収支が一致しません。")
    return {
        "gain": str(gain),
        "reconstruction": trial.bounds(gain),
        "frames": frames,
        "impact": _text(column.impact()),
        "curl": _probe(column, lag),
        "energyResidual": _text(total),
        "normalResidual": _text(normal),
        "axialInitial": _text(initial),
        "axialFinal": _text(final),
        "shearFinal": _text(energy),
        "supply": _text(column.supply),
    }


def _shock_certificate(wave, gain, on, off, n):
    """Intersect the measured changes with the Echo gain theorem.

    Keep the raw comparison in change.heat.shock, including inconclusive
    cells. The conversion here uses mass-coordinate advance, never the
    displayed Eulerian position, which doubles after impact in the gas.
    """
    label = wave.primitive(LAG).lo
    threshold = LAG + label
    for i, (a, b) in enumerate(zip(on["frames"], off["frames"], strict=True)):
        measured = rays._interval(a["front"]) - rays._interval(b["front"])
        raw = rays._interval(a["heat"]["shock"]) - rays._interval(b["heat"]["shock"])
        if gain == 0 or Q(i, n) <= threshold:
            advance = _intersect(measured, ZERO)
        else:
            if measured.hi <= 0 or raw.hi <= 0:
                raise ArithmeticError("駆動到達後の前進と発熱が正になりません。")
            lower = gain * Q(11, 10**9) if i == n else Q(0)
            advance = _intersect(measured, I(lower, 1))
        heat = _intersect(raw, I(advance.lo / 100, 109 * advance.hi / 1000))
    return {
        "checkedNodes": n + 1,
        "onset": str(threshold) if gain else None,
        "labelAtOnset": str(label) if gain else None,
        "terminalAdvance": _text(advance),
        "terminalHeat": _text(heat),
    }


def solve(cells=400, *, gain="1", beta="1", wave=DEFAULT_WAVE, capture=None):
    """Compare a controlled internal stress source to the zero drive."""
    rays._validate_observation(cells, None, None)
    if cells % 10:
        raise ValueError("駆動面と外端の遅延に合わせて格子数は10の倍数にしてください。")
    gain, beta = rational(gain), rational(beta)
    if not (0 <= gain <= 1 and 0 <= beta <= 1):
        raise ValueError("駆動率と熱結合係数は0から1の範囲で指定してください。")
    with precision(256):
        signal = _Wave(wave)
        p = rays._interval(release.solve()["direct"]["pressure"])
        b = p / (1 + p)
        on, off, change = _compare(
            cells,
            b,
            beta,
            _run(cells, b, gain, beta, signal, capture),
            _run(cells, b, Q(0), beta, signal),
        )
        return {
            "cells": cells,
            "wave": [str(x) for x in signal.knots],
            "beta": str(beta),
            "mix": _text(b),
            "active": on,
            "passive": off,
            "change": change,
            "shockCertificate": _shock_certificate(signal, gain, on, off, cells),
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=400)
    parser.add_argument(
        "--wave", default=DEFAULT_WAVE, help="uniform knots on [0,1], e.g. 2,3,5/2,2"
    )
    parser.add_argument("--gain", default="1")
    parser.add_argument("--beta", default="1")
    args = parser.parse_args()
    try:
        data = solve(**vars(args))
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")))


if __name__ == "__main__":
    main()
