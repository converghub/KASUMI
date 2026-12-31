"""Resolve an arrival inside a time step, in material coordinates.

The projection in the calculation always uses four-ray affine pressure
knots for the target. The subray time selects *when* to inspect the field.
No Euler reflection, visual threshold or interpolated heat is used.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil

import numpy as np

from .coupled_bounds import outward
from .coupled_fields import vertices
from .coupled_grid import GAS, SOLID, VEL
from .coupled_load import RAY
from .coupled_rotation import Rotation, observe

UNIT = 1 << 40
NAME = "coupled-contact.npz"


@dataclass(frozen=True)
class Address:
    gas: tuple
    water: tuple
    spring: int
    beam: int
    ray: int
    step: int
    w: Q
    base: int

    def key(self):
        # Choose a reproducible location, independent of heating magnitude.
        return self.gas, self.water, self.step, self.w, self.ray

    @property
    def indices(self):
        return (
            self.base,
            self.step,
            self.w.numerator,
            self.w.denominator,
            *self.gas,
            *self.water,
            self.spring,
            self.beam,
            self.ray,
        )


@dataclass
class Encounter:
    address: Address
    values: tuple
    d: np.ndarray
    v: np.ndarray
    rotation: Rotation

    @property
    def observations(self):
        r = self.rotation
        return self.values + (r.start.center, r.arrival.center, r.arrival.radius)

    @property
    def indices(self):
        return self.address.indices

    def display(self, interval):
        (
            t,
            q,
            s,
            x0,
            x,
            normal,
            trace,
            start,
            h,
            dh,
            vy,
            dvy,
            e,
            de,
            w,
            dw,
            v,
            dv,
            f,
            p,
            dp,
            bd,
            bv,
            *bars,
        ) = self.values
        a = self.address
        return {
            "step": a.step,
            "rotation": self.rotation.display(interval),
            "gas": list(a.gas),
            "water": list(a.water),
            "ray": a.ray,
            "time": float(t),
            "rational": f"{t.numerator}/{t.denominator}",
            "mach": float(q),
            "speed": float(s),
            "origin": float(x0),
            "front": float(x),
            "normal": float(normal),
            "trace": float(trace),
            "initial": interval(start, Q()),
            "force": interval(f, Q()),
            "elevation": interval(h, dh),
            "vertical": interval(vy, dvy),
            "strain": interval(e, de),
            "curl": interval(w, dw),
            "velocity": interval(v, dv),
            "power": interval(p, dp),
            "bounds": [outward(bd), outward(bv)],
            "heat": [
                [outward(bars[i], False), outward(bars[i + 1])] for i in range(0, 10, 2)
            ],
        }

    def scene(self, g, a):
        """All face coordinates are available in the same integer record."""
        j = self.address.ray + 1
        t = self.values[0]
        # Display that subray across all columns, not the mean front.
        front = (a.origin[j] * t.denominator - a.speed[j] * t.numerator) / (
            RAY * t.denominator
        )
        x = self.d.astype(float) / UNIT
        u = g.centered(self.v.astype(float) / UNIT)
        fields = {
            "face_d": self.d,
            "face_v": self.v,
            "material": g.material,
            "front": front,
            "overview": np.linalg.norm(u, axis=0).reshape(g.material.shape),
        }
        for key, value, delta in zip("xyz", u, vertices(g, x), strict=True):
            fields["u" + key] = value.reshape(g.material.shape)
            fields["d" + key] = delta
        return fields


def arrivals(g, a, p):
    """Group all eligible subray arrivals by the step ending after the hit."""
    n, mat = g.n, g.material
    base = round(Q(str(p["shock_mach"])) * RAY)
    gas = np.flatnonzero(mat.ravel() == GAS)
    surface = {
        int(g.left[j]): k
        for k, j in enumerate(g.surface, start=len(g.k) - len(g.surface))
    }
    events = {}
    for z, y, i in np.argwhere((mat[:, :, :-1] == SOLID) & (mat[:, :, 1:] == GAS)):
        x, y, z = int(i) + 1, int(y), int(z)
        if not (2 <= x < 2 * n - 2 and 2 <= y < n - 2 and 0 < z < n - 1):
            continue
        if not (mat[z, y : y + 2, x : x + 2] == GAS).all():
            continue
        j = x + 2 * n * (y + n * z)
        beam = int(np.searchsorted(gas, j))
        for offset in (0, 1):
            cell = j - 2 * n + offset
            if cell not in surface:
                continue
            for ray in range(4):
                k = ray + 1, z, y
                speed = int(a.speed[k])
                if speed == base or not a.normal[k]:
                    continue
                tau = Q(g.tick * (int(a.origin[k]) * n - RAY * x), speed * n)
                end = ceil(tau)
                if 1 < end <= p["steps"]:
                    site = Address(
                        (x, y, z),
                        (x + offset, y - 1, z),
                        surface[cell],
                        beam,
                        ray,
                        end - 1,
                        tau - end + 1,
                        base,
                    )
                    events.setdefault(end, []).append(site)
    return {i: sorted(items, key=Address.key) for i, items in events.items()}


def _sample_column(g, v0, a):
    n = g.n
    x, y, z = a.gas
    x = (31 * n + 10) // 20 - 1
    step_y = y + (1 if a.ray % 2 else -1)
    step_z = z + (1 if a.ray >= 2 else -1)

    def face(iy, iz):
        return int(v0[g.ids[0, 1, x + 2 * n * (iy + n * iz)]])

    return Q(
        9 * face(y, z)
        + 3 * face(y, step_z)
        + 3 * face(step_y, z)
        + face(step_y, step_z),
        16 * VEL,
    )


class Sample:
    """The polynomial is raw quadratic motion plus an integer correction."""

    def __init__(self, g, rec, w):
        self.start = rec.start
        self.coeff = rec.fine.coeff
        self.amp = rec.fine.amp
        self.w = w
        self.scale = (g.tick * VEL, VEL)

    def at(self, k, i):
        d, v, mid = (int(a[i]) for a in self.start)
        w = self.w
        base = d + v * w + (mid - v) * w * w if k == 0 else v + 2 * (mid - v) * w
        correction = Q()
        for c in reversed(self.coeff):
            correction = correction * w + int(c[k][i])
        return (base + correction / self.amp) / self.scale[k]

    def project(self):
        # Fix a common integer denominator before vectorizing. Products may
        # exceed int64 even though the final displayed values are small.
        d, v, mid = (a.astype(object) for a in self.start)
        degree = len(self.coeff) - 1
        a, b = self.w.numerator, self.w.denominator
        weights = [a**j * b ** (degree - j) for j in range(degree + 1)]
        delta = mid - v
        raw = [
            weights[0] * d + weights[1] * v + weights[2] * delta,
            weights[0] * v + 2 * weights[1] * delta,
        ]
        result = []
        for k in range(2):
            num = self.amp * raw[k]
            for c, weight in zip(self.coeff, weights, strict=True):
                num += c[k].astype(object) * weight
            code = num * UNIT // (self.scale[k] * self.amp * weights[0])
            if np.max(abs(code)) >= 2**50:
                raise OverflowError("到達時の場を正確に描画できる範囲を超えました。")
            result.append(code.astype(np.int64))
        return result


def _test(g, a, v0, addr, rec, limits):
    n = g.n
    w = addr.w
    x, y, z = addr.gas
    j = x + 2 * n * (y + n * z)
    wet = addr.water[0] + 2 * n * (y - 1 + n * z)
    surface = g.ids[1, 1, wet]
    left, shared, right = g.ids[0, 1, [j - 2, j - 1, j]]
    links = (right, g.ids[0, 1, j + 2 * n], g.ids[1, 1, j], g.ids[1, 1, j + 1])
    signs = (1, -1, -1, 1)
    start = Q(n * sum(s * int(v0[i]) for s, i in zip(signs, links, strict=True)), VEL)
    if not start:
        return None
    k = addr.ray + 1, z, y
    t = (addr.step + w) / g.tick
    q, s, x0 = (Q(int(r[k]), RAY) for r in (a.strength, a.speed, a.origin))
    front = x0 - s * t
    trace = _sample_column(g, v0, addr)
    normal = q - s
    if front != Q(x, n) or int(a.normal[k]) != normal * RAY:
        raise ArithmeticError("波面と初期速度の位置または設定が一致しません。")
    if not normal or not trace or s * RAY == addr.base:
        return None
    if abs(normal - trace) > Q(1, 2 * RAY) or abs(
        q * RAY - addr.base - (addr.base - RAY) * normal
    ) > Q(1, 2):
        raise ArithmeticError("入射波と初期渦の整合性を確認できません。")
    sample = Sample(g, rec, w)
    du, dd = limits["corrected_velocity"], limits["corrected_displacement"]
    face_v = sample.at(1, shared)
    f0, f1 = (int(f[shared]) for f in rec.force_knots)
    load = (f0 + w * (f1 - f0)) / (VEL * n**3)
    power, dp = face_v * load, abs(load) * du
    strain = n * (sample.at(0, shared) - sample.at(0, left))
    h = sample.at(0, surface)
    vy = sample.at(1, surface)
    curl = n * sum(sg * sample.at(1, i) for sg, i in zip(signs, links, strict=True))
    if (
        power <= dp
        or abs(strain) <= 2 * n * dd
        or abs(vy) <= du
        or abs(h) <= dd
        or abs(curl) <= 4 * n * du
        or abs(face_v) <= du
    ):
        return None
    values = (
        t,
        q,
        s,
        x0,
        front,
        normal,
        trace,
        start,
        h,
        dd,
        vy,
        du,
        strain,
        2 * n * dd,
        curl,
        4 * n * du,
        face_v,
        du,
        load,
        power,
        dp,
        dd + Q(1, UNIT),
        du + Q(1, UNIT),
    )
    return values, sample


def locate(g, a, v0, candidates, rec, limits, before, after, current=None):
    if not candidates or any(
        before["values"][k] <= before["bars"][k] for k in range(5)
    ):
        return current
    for addr in candidates:
        if current and addr.key() >= current.address.key():
            return current
        hit = _test(g, a, v0, addr, rec, limits)
        if hit is None:
            continue
        values, sample = hit
        bands = tuple(
            q
            for k in range(5)
            for q in (
                before["values"][k] - before["bars"][k],
                after["values"][k] + after["bars"][k],
            )
        )
        d, v = sample.project()
        return Encounter(
            addr, values + bands, d, v, observe(g, v0, v, UNIT, values[22])
        )
    return current
