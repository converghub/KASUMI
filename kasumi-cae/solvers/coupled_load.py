"""Incident wave on a moving reference grid, with local normal traces.

Each ray carries the excess internal energy of a gamma=2 gas. The
approach speed depends on the sampled upstream vortex. These independent
rays prescribe loads, not a free multidimensional Euler shock. The grid
ODE takes recorded pressure knots and uses their affine interpolant.
"""

from fractions import Fraction as Q

import numpy as np

from .coupled_grid import GAS, VEL

RAY = 1 << 12
DOSE = 1 << 36


def vortex(g, p):
    """Discrete curl of a compact transverse stream function."""
    n = g.n
    z, y, x = np.indices((n, n + 1, 2 * n + 1))
    xx, yy, zz = x / n, y / n, (z + 0.5) / n
    radius = 0.22
    rr = ((xx - 1.55) ** 2 + (yy - 0.75) ** 2) / radius**2
    az = (
        0.58
        * p["swirl"]
        * radius
        * np.maximum(0.0, 1.0 - rr) ** 3
        * (4 * zz * (1 - zz)) ** 2
    )
    # Zero circulation potential on every edge touching another material.
    for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
        az[:, i : i + n, j : j + 2 * n][g.material != GAS] = 0
    psi = np.rint(az * n * VEL).astype(np.int64)
    v = np.zeros(g.mass2.size, dtype=np.int64)
    for k, field in enumerate(
        (np.diff(psi, axis=1)[:, :, 1:-1], -np.diff(psi, axis=2)[:, 1:-1, :])
    ):
        v[g.axis == k] = field.ravel()
    if np.any(g.div @ v):
        raise ArithmeticError("初期渦の面流量が閉じません。")
    return v


def _speed(g, v):
    """Normal velocities on five rays, from the same staggered field."""
    n = g.n
    u = v[g.axis == 0].reshape(n, n, 2 * n - 1)[:, :, round(n * 1.55) - 1]
    x = np.pad(u, 1, mode="edge")
    rays = [16 * u]
    for i in (0, 2):
        for j in (0, 2):
            rays.append(
                9 * u
                + 3 * x[i : i + n, 1 : n + 1]
                + 3 * x[1 : n + 1, j : j + n]
                + x[i : i + n, j : j + n]
            )
    return np.rint(np.array(rays) * (RAY / (16 * VEL))).astype(np.int64)


def flux(strength):
    """Kasumi.Drive.heat on a rational normal Mach number."""
    q = Q(int(strength), RAY)
    if not q > 1:
        raise ValueError("入射波の相対法線マッハ数が1以下です。")
    return 2 * (q * q - 1) ** 3 / (9 * q * (q * q + 2))


def _fractions(q, s):
    j = flux(q)
    return int(j * DOSE), int(j * DOSE / Q(int(s), RAY))


def _rays(g, p, v):
    n = g.n
    u = _speed(g, v)
    # q-s=u. The modulation (q0-1)*u defines the transverse load.
    q0 = round(Q(str(p["shock_mach"])) * RAY)
    q = q0 + np.rint((q0 - RAY) * u / RAY).astype(np.int64)
    s = q - u
    if (q <= RAY).any() or (s <= 0).any() or np.max(q) > 2 * RAY or np.max(s) > 2 * RAY:
        raise ValueError("入射波と渦の組合せが局所モデルの範囲外です。")
    z, y = np.indices((n, n))
    ref = [(0, 0), (-0.25, -0.25), (-0.25, 0.25), (0.25, -0.25), (0.25, 0.25)]
    shape = [
        2 * ((z + 0.5 + i) / n - 0.5) ** 2 + ((y + 0.5 + j) / n - 0.75) ** 2
        for i, j in ref
    ]
    origin = np.rint(RAY * (1.875 - p["bend"] * np.array(shape))).astype(np.int64)
    return origin, q, s, u


class Incident:
    """Integer operations up to the division into fixed-point units.

    q,s <= 2*RAY, tick <= 1024. Pressure numerators across four
    subrays are below 2^59. The dose product is bounded using heat(q)/s
    explicitly. Summing over cells needs arbitrary precision.
    """

    def __init__(self, g, p, initial):
        self.g = g
        self.origin, self.strength, self.speed, self.normal = _rays(g, p, initial)
        self.four = p["load_rule"] == "four"
        self.scale = RAY * g.tick
        self.jump = 2 * (self.strength**2 - RAY**2) * (VEL // (RAY * RAY))
        self.gas = g.material == GAS
        self.axis = np.arange(1, 2 * g.n + 1) * self.scale
        values = np.array(
            [
                _fractions(q, s)
                for q, s in zip(self.strength.flat, self.speed.flat, strict=True)
            ],
            dtype=np.int64,
        )
        self.rates, self.doses = values.T.reshape((2, *self.strength.shape))
        if int(self.doses.max()) * self.scale * 4 >= 2**63:
            raise OverflowError("衝撃加熱の整数範囲を超えました。")
        self.start = self.covered(0)

    def front(self, step):
        return self.origin * self.g.tick - self.speed * step

    def covered(self, step):
        a = self.axis - self.g.n * self.front(step)[..., None]
        return np.clip(a, 0, self.scale) * self.gas

    def _average(self, a):
        return a[1:].sum(axis=0), a[0] * 4

    def pressure(self, step):
        """Four-ray load and actual load, integer units of 1/VEL."""
        fine, center = self._average(self.covered(step) * self.jump[..., None])
        denom = 12 * self.scale
        high = fine // denom
        return high, high if self.four else center // denom

    def sweep(self, step):
        """Integrated shock heat, including an outward flux-rounding slack."""
        exposed = self.covered(step) - self.start
        fine, center = self._average(exposed * self.doses[..., None])
        a, b = self._average(exposed)
        denom = 4 * self.scale * DOSE * self.g.n**3
        return fine, (fine if self.four else center), a, (a if self.four else b), denom

    def sampled(self, step):
        """Midpoint shock flux times area and step, for interval [step, step+1]."""
        j = self.g.n * (2 * self.front(step) - self.speed) // (2 * self.scale)
        mask = (j[..., None] == np.arange(2 * self.g.n)) & self.gas
        fine, center = self._average(mask * self.rates[..., None])
        return (fine if self.four else center), 4 * DOSE * self.g.tick * self.g.n**2
