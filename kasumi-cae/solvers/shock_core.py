"""KASUMI Euler transport and measured energy balances for shock.py.

Primitive order is (rho, u, v, p, z). Temporal conserved variables are
(rho, rho*u, rho*v, E, z). In the wedge, streamwise flux replaces that
vector and s replaces t. z is advected conservatively, never reset from p.
All variables here are dimensionless. No reference profiles enter this file.
"""

from dataclasses import dataclass

import numpy as np

from .shock_bounds import blend_packet


class InvalidState(Exception):
    """Unphysical state or loss of the downstream domain of dependence."""


@dataclass
class Balance:
    # Five outward boundary fluxes, then the internal and excess ledgers.
    out: np.ndarray
    wall: float = 0.0
    adv: float = 0.0
    adv_h: float = 0.0
    phi: float = 0.0
    phi_h: float = 0.0
    work: float = 0.0
    work_h: float = 0.0
    diffusion: float = 0.0
    diffusion_z: float = 0.0
    coupling: float = 0.0
    coupling_h: float = 0.0
    correction: float = 0.0
    correction_h: float = 0.0
    stream: float = 0.0
    stream_h: float = 0.0
    stage: float = 0.0
    stage_z: float = 0.0

    def add(self, other, weight=1.0):
        for name, val in vars(other).items():
            setattr(self, name, getattr(self, name) + weight * val)

    def residuals(self, start, end):
        """All seven balances, using the measured states and actual flux."""
        di = (
            self.work
            + self.diffusion
            + self.coupling
            + self.correction
            + self.stream
            + self.stage
        )
        dh = (
            self.work_h
            + self.diffusion
            + self.diffusion_z
            + self.coupling_h
            + self.correction_h
            + self.stream_h
            + self.stage
            + self.stage_z
        )
        net = np.r_[self.out, self.phi, self.phi_h]
        rhs = np.r_[np.zeros(5), di, dh]
        scale = np.maximum(1.0, abs(start) + abs(end) + abs(net) + abs(rhs))
        return (end - start + net - rhs) / scale


def dot_internal(w, flux):
    _, u, v, _, _ = w
    return 0.5 * (u * u + v * v) * flux[0] - u * flux[1] - v * flux[2] + flux[3]


def limit(w, cyclic):
    """Primitive MC-family reconstruction, two one-sided half slopes."""
    diff = np.diff(w, axis=-1)
    a, b = diff[..., :-1], diff[..., 1:]
    mag = np.minimum(0.75 * np.minimum(abs(a), abs(b)), 0.25 * abs(a + b))
    half = np.where(a * b > 0, np.copysign(mag, a), 0.0)
    if not cyclic:
        half[..., 0] = half[..., -1] = 0.0
    left = w[..., :-1].copy()
    right = w[..., 1:].copy()
    left[..., 1:] += half
    right[..., :-1] -= half
    if cyclic:
        left[..., 0] += half[..., -1]
        right[..., -1] -= half[..., 0]
    return left, right


class Transport:
    """Advance one transverse row in space, or a 1D/2D flow in time."""

    def __init__(self, gamma, dx, case, inlet, high=True, dy=None, trace_blend=False):
        self.g = gamma
        self.dx = dx
        self.dy = dx if dy is None else dy
        self.spatial = case == "wedge"
        self.planar = case == "vortex"
        self.uniform_y = case == "plane"
        self.inlet = np.asarray(inlet)
        self.high = high
        self.volume = dx * (self.dy if self.planar else 0.5 if self.uniform_y else 1.0)
        self.steps = self.rejections = self.fallbacks = 0
        self.book = Balance(np.zeros(5))
        self.min_density = self.min_pressure = self.min_z = float("inf")
        self.packets = [] if trace_blend and not self.spatial else None
        self.blend = 0.0

    def energy(self, w):
        r, u, v, p, _ = w
        return p / (self.g - 1) + 0.5 * r * (u * u + v * v)

    def physical_flux(self, w, normal):
        r, u, v, p, z = w
        un = w[normal]
        j = r * un
        f = np.array((j, j * u, j * v, (self.energy(w) + p) * un, z * un))
        f[normal] += p
        return f

    def conserved(self, w):
        if self.spatial:
            return self.physical_flux(w, 1)
        r, u, v, _, z = w
        return np.array((r, r * u, r * v, self.energy(w), z))

    def integrals(self, w):
        """Integrate q, I and H, or their streamwise rates for the wedge."""
        q = self.conserved(w)
        fac = w[1] if self.spatial else 1.0
        i = w[3] / (self.g - 1)
        h = i - w[4] ** self.g / (self.g - 1)
        return (
            self.volume
            * np.r_[q.reshape(5, -1).sum(axis=1), (i * fac).sum(), (h * fac).sum()]
        )

    def primitive(self, q):
        """Invert physical conserved states or the supersonic F_s branch."""
        j, m, n, e, k = q
        if j.min() <= 0 or k.min() <= 0 or not np.isfinite(q).all():
            raise InvalidState
        v = n / j
        if self.spatial:
            a = m / j
            h = e / j - 0.5 * v * v
            d = (self.g * a) ** 2 - 2 * (self.g**2 - 1) * h
            if d.min() <= 0:
                raise InvalidState
            u = (self.g * a + np.sqrt(d)) / (self.g + 1)
            r = j / u
            p = m - j * u
            z = k / u
            if (
                r.min() <= 0
                or z.min() <= 0
                or u.min() <= 0
                or np.any(u * u * r <= self.g * p)
            ):
                raise InvalidState
        else:
            r, u, z = j, m / j, k
            p = (self.g - 1) * (e - 0.5 * (m * u + n * v))
        if p.min() <= 0:
            raise InvalidState
        return np.array((r, u, v, p, z))

    def speeds(self, w, normal):
        r, u, v, p, _ = w
        c2 = self.g * p / r
        if self.spatial:
            den = u * u - c2
            if den.min() <= 0:
                raise InvalidState
            dp = np.sqrt(c2 * (den + v * v))
            return (u * v - dp) / den, (u * v + dp) / den
        c = np.sqrt(c2)
        return w[normal] - c, w[normal] + c

    def bound(self, w, normal):
        if self.spatial:
            lm, lp = self.speeds(w, normal)
            return np.maximum(-lm, lp)
        return abs(w[normal]) + np.sqrt(self.g * w[3] / w[0])

    def step_limit(self, w):
        if self.spatial:
            return 0.45 * self.dx / self.bound(w, 2).max()
        c = np.sqrt(self.g * w[3] / w[0])
        speed = (abs(w[1]) + c).max() / self.dx
        if self.planar:
            speed += (abs(w[2]) + c).max() / self.dy
        return 0.43 / speed

    def pad(self, w, normal):
        periodic = self.planar and normal == 2
        if periodic:
            return np.concatenate((w[..., -1:], w, w[..., :1]), axis=-1)
        left, right = w[..., :1], w[..., -1:]
        if self.spatial:
            left = left.copy()
            left[2] *= -1
            right = self.inlet[:, None]
        elif self.planar:
            left = np.broadcast_to(self.inlet[:, None, None], left.shape)
        elif self.uniform_y:
            left = self.inlet[:, None]
        return np.concatenate((left, w, right), axis=-1)

    def hll(self, l, r, normal):
        ml, pl = self.speeds(l, normal)
        mr, pr = self.speeds(r, normal)
        sm = np.minimum(0.0, np.minimum(ml, mr))
        sp = np.maximum(0.0, np.maximum(pl, pr))
        fl = self.physical_flux(l, normal)
        fr = self.physical_flux(r, normal)
        return (
            sp * fl - sm * fr + (sp * sm) * (self.conserved(r) - self.conserved(l))
        ) / (sp - sm)

    def hllc(self, l, r, normal):
        """Contact-resolving temporal flux with HLL on invalid star states."""
        ml, pl = self.speeds(l, normal)
        mr, pr = self.speeds(r, normal)
        sl = np.minimum(ml, mr)
        sr = np.maximum(pl, pr)
        ul, ur = l[normal], r[normal]
        ml, mr = l[0] * (sl - ul), r[0] * (sr - ur)
        sm = (r[3] - l[3] + ml * ul - mr * ur) / (ml - mr)
        active = (sl < 0) & (sr > 0)
        choose_l = (sl >= 0) | (active & (sm >= 0))
        k = np.where(choose_l, l, r)
        s = np.where(choose_l, sl, sr)
        un = k[normal]
        pstar = k[3] + k[0] * (s - un) * (sm - un)
        bad = active & ((sm <= sl) | (sm >= sr) | (pstar <= 0))
        use = active & ~bad
        den = np.where(use, s - sm, 1.0)
        fac = np.where(use, (s - un) / den, 1.0)
        uf = np.where(use, sm, un)
        pf = np.where(use, pstar, k[3])
        ef = self.energy(k) * fac + np.where(use, (pstar * sm - k[3] * un) / den, 0.0)
        j = k[0] * fac * uf
        flux = np.array((j, j * k[1], j * k[2], (ef + pf) * uf, k[4] * fac * uf))
        flux[normal] = j * uf + pf
        if bad.any():
            flux[:, bad] = self.hll(l[:, bad], r[:, bad], normal)
        return flux

    def face_balance(self, w, wp, flux, normal, periodic, a):
        """Independent contractions on cell states, including both end faces."""
        result = Balance(np.zeros(5))
        if not periodic:

            def boundary(side):
                wi = w[..., side]
                fi = flux[..., side]
                tang = dot_internal(wi, fi)
                rev = wi[4] ** self.g
                b = self.g / (self.g - 1) * rev / wi[4]
                tang_h = tang - b * fi[4] + rev * wi[normal]
                # A separate advective convention gives zero heat transfer
                # at a slip wall. Do not treat the tangent as an outlet.
                inflow = fi[0] > 0 if side == 0 else fi[0] < 0
                donor = np.where(inflow, wp[..., side], wi)
                vol = fi[0] / donor[0] / (self.g - 1)
                adv = vol * donor[3]
                adv_h = vol * (donor[3] - donor[4] ** self.g)
                return np.r_[
                    fi.reshape(5, -1).sum(axis=1),
                    tang.sum(),
                    tang_h.sum(),
                    adv.sum(),
                    adv_h.sum(),
                ]

            out = boundary(-1) - boundary(0)
            result.out = out[:5]
            result.phi, result.phi_h, result.adv, result.adv_h = out[5:]
            if self.spatial:
                result.wall = flux[2, 0]
        # Each periodic seam is an interior face, counted once.
        faces = slice(0 if periodic else 1, -1)
        l = wp[..., :-1][..., faces]
        r = wp[..., 1:][..., faces]
        f = flux[..., faces]
        alpha = np.maximum(a[..., :-1], a[..., 1:])[..., faces]
        vn_l, vn_r = l[normal], r[normal]
        wl, wr = (l[1], r[1]) if self.spatial else (1.0, 1.0)
        al, ar = alpha * wl + vn_l, alpha * wr - vn_r
        du, dv = r[1] - l[1], r[2] - l[2]
        dp = 0.5 * (l[3] + r[3])
        dif = 0.25 * (al * l[0] + ar * r[0]) * (du * du + dv * dv)
        # Evaluate the difference from a fresh cell-centred LLF flux. An
        # error in the work or diffusion terms must not get subtracted
        # back into the correction by construction.
        jl, jr = 0.5 * al * l[0], 0.5 * ar * r[0]
        dm = f[0] - (jl - jr)
        fx = f[1] - (jl * l[1] - jr * r[1])
        fy = f[2] - (jl * l[2] - jr * r[2])
        if normal == 1:
            fx -= dp
        else:
            fy -= dp
        if self.spatial:
            fx -= 0.5 * alpha * (l[3] - r[3])
        result.correction = (
            du * (0.5 * (r[1] + l[1]) * dm - fx) + dv * (0.5 * (r[2] + l[2]) * dm - fy)
        ).sum()
        result.work = -(dp * (vn_r - vn_l)).sum()
        result.diffusion = dif.sum()
        zl, zr = l[4], r[4]
        pl, pr = zl**self.g, zr**self.g
        if self.spatial:
            result.coupling = 0.5 * (alpha * du * (r[3] - l[3])).sum()
            result.coupling_h = result.coupling + 0.5 * (alpha * du * (pr - pl)).sum()
        fl, fr = pl / (self.g - 1), pr / (self.g - 1)
        bl, br = self.g * fl / zl, self.g * fr / zr
        dr = fr - fl - bl * (zr - zl)
        dl = fl - fr - br * (zl - zr)
        result.diffusion_z = 0.5 * (al * dl + ar * dr).sum()
        result.work_h = -((dp - 0.5 * (pl + pr)) * (vn_r - vn_l)).sum()
        dz = f[4] - 0.5 * (al * zl - ar * zr)
        result.correction_h = result.correction - ((br - bl) * dz).sum()
        return result

    def transverse(self, w, normal, high):
        """Use the same numerical flux in both neighbors and the audit."""
        rotate = self.planar and normal == 2
        if rotate:
            w = w.swapaxes(1, 2)
        wp = self.pad(w, normal)
        a = self.bound(wp, normal)
        if high:
            l, r = limit(wp, rotate)
            flux = self.hll(l, r, normal) if self.spatial else self.hllc(l, r, normal)
        else:
            alpha = np.maximum(a[..., :-1], a[..., 1:])
            f = self.physical_flux(wp, normal)
            flux = 0.5 * (
                f[..., :-1] + f[..., 1:] - alpha * np.diff(self.conserved(wp), axis=-1)
            )
        book = self.face_balance(w, wp, flux, normal, rotate, a)
        dq = flux[..., :-1] - flux[..., 1:]
        return (dq.swapaxes(1, 2) if rotate else dq), book

    def tangent_gap(self, a, b, qb, book, factor):
        """Accumulate exact finite-increment defects of the two tangents."""
        du = b[1] - a[1]
        dv = b[2] - a[2]
        book.stage -= factor * 0.5 * (qb[0] * (du * du + dv * dv)).sum()
        za, zb = a[4], b[4]
        rev = za**self.g
        hz = (zb**self.g - rev - self.g * rev * (zb - za) / za) / (self.g - 1)
        if self.spatial:
            book.stream -= factor * (b[3] * du).sum()
            book.stream_h -= factor * ((b[3] - rev) * du).sum()
            hz *= b[1]
        book.stage_z -= factor * hz.sum()

    def euler(self, w, q, dt, high, book):
        rhs, a = self.transverse(w, 2 if self.spatial else 1, high)
        if self.planar:
            other, b = self.transverse(w, 2, high)
            rhs += (self.dx / self.dy) * other
            a.add(b, self.dx / self.dy)
        z = q + (dt / self.dx) * rhs
        wn = self.primitive(z)
        book.add(a, 0.5 * self.volume * dt / self.dx)
        self.tangent_gap(w, wn, z, book, 0.5 * self.volume)
        return wn, z

    def trial(self, w, q, dt, high):
        book = Balance(np.zeros(5))
        b, qb = self.euler(w, q, dt, high, book)
        c, qc = self.euler(b, qb, dt, high, book)
        qd = 0.5 * (q + qc)
        d = self.primitive(qd)
        # Linear terms cancel because qd is exactly the blend.
        before = book.stage + book.stage_z
        self.tangent_gap(d, w, q, book, -0.5 * self.volume)
        self.tangent_gap(d, c, qc, book, -0.5 * self.volume)
        mix = book.stage + book.stage_z - before
        minima = [min(x[i].min() for x in (w, b, c, d)) for i in (0, 3, 4)]
        return d, qd, book, minima, c, mix

    def step(self, w, q, dt):
        states, accepted = advance([(self, w, q)], dt)
        return *states[0][1:], accepted


def advance(group, dt):
    """Accept or reject all members together. No rejected budget is booked."""
    high = group[0][0].high
    for _ in range(12):
        try:
            with np.errstate(over="raise", invalid="raise", divide="raise"):
                trials = [model.trial(w, q, dt, high) for model, w, q in group]
        except (InvalidState, FloatingPointError):
            for model, _, _ in group:
                model.rejections += 1
            if high:
                high = False
            else:
                dt *= 0.5
            continue
        states = []
        for (model, old, _), (w, q, book, mins, c, mix) in zip(group, trials):
            if model.packets is not None:
                model.packets.append(blend_packet(old, c))
                model.blend += mix
            model.book.add(book)
            model.min_density = min(model.min_density, mins[0])
            model.min_pressure = min(model.min_pressure, mins[1])
            model.min_z = min(model.min_z, mins[2])
            model.steps += 1
            model.fallbacks += int(model.high and not high)
            states.append((model, w, q))
        return states, dt
    if group[0][0].spatial:
        raise ValueError(
            "くさび方向の超音速性を維持できません。角度を小さくするか入口マッハ数を上げてください。"
        )
    raise RuntimeError(
        "正の密度・圧力を維持できません。圧力比を弱めるか、格子を細かくしてください。"
    )
