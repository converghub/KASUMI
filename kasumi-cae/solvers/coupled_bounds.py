"""Integer residuals and outward rational enclosures for the coupled solver.

Coordinates agree with Kasumi.Grid. An integer V represents velocity V/S,
D represents displacement D/(T S), and a load F represents F/(S n^3).
T is the reciprocal step and S the velocity scale. The mass, spring and
damping scales respectively are 2 n^3, C n^3 and 2 T C n^3. The sparse
products have checked int64 ranges. Quadratic forms use Python integers.
"""

from fractions import Fraction as Q
from math import inf, isqrt, lcm, nextafter

import numpy as np

from .coupled_grid import K_SCALE as C
from .coupled_grid import VEL as S
from .coupled_moments import denominator, moments

BITS = 72
LIMIT = 1 << 63


def root(q):
    """Ceiling sqrt(q) to a multiple of 2^-BITS without a floating operation."""
    if q < 0:
        raise ValueError("負数の平方根は計算できません。")
    a, b = int(q.numerator) << (2 * BITS), int(q.denominator)
    v = isqrt(a // b)
    return Q(v + (v * v * b < a), 1 << BITS)


def outward(q, upper=True):
    """Cover both the binary64 and the decimal printed in CSV and JSON."""
    f = float(q)
    if upper:
        while q > f or q > Q(str(f)):
            f = nextafter(f, inf)
    else:
        while q < f or q < Q(str(f)):
            f = nextafter(f, -inf)
    return f


def _max(v):
    return max(abs(int(v.max(initial=0))), abs(int(v.min(initial=0))))


def _check(absolute):
    if absolute >= LIMIT:
        raise ArithmeticError(
            "格子の整数演算範囲を超えました。条件または分割数を変更してください。"
        )


def dot(a, b):
    """No int64 accumulation of products."""
    return np.dot(a.astype(object), b.astype(object))


def integer_sum(a):
    return sum(map(int, a.flat))


def _form(a, q):
    b = a.astype(object)
    return np.dot(b * b, q)


def heat_bar(x, b):
    return root(2 * x) * b + b * b / 2


class Scale:
    def __init__(self, g):
        self.grid = g
        t = g.tick
        self.P = 2 * t * t * C * S * g.n**3
        self.unit = self.P * S
        self.impulse = t * t * C * g.mass2
        self.stiff = _max(g.k)
        self.damp = _max(g.r)
        self.row_l1 = int(abs(g.B).sum(axis=1).max())
        self.col_l1 = int(abs(g.B).sum(axis=0).max())
        common = lcm(*map(int, np.unique(g.mass2)))
        self.weight = (common // g.mass2).astype(object)
        self.factor = Q(2 * g.n**3, self.P**2 * common)

    def measured(self, integer):
        return Q(integer, self.unit)

    def energy(self, d, v):
        _check(_max(d) * self.row_l1)
        return _form(v, self.impulse // 2) + _form(self.grid.B @ d, self.grid.k)

    def dual2(self, res):
        return self.factor * _form(res, self.weight)

    def forces(self, pair):
        g = self.grid
        _check(2 * g.n * max(map(_max, pair)))
        fine = g.force(pair[0])
        return fine, fine if pair[0] is pair[1] else g.force(pair[1])

    def advance(self, d, v, w):
        if w.dtype != np.int64 or w.shape != v.shape:
            raise ValueError("保存した面速度の形式が不正です。")
        _check(max(2 * _max(w) + _max(v), _max(d) + _max(w)))
        return d + w, 2 * w - v

    def residuals(self, d, v, w, first, last):
        """Return P times the three coefficients at s=0..1.

        The quadratic momentum defect times dt equals r0 + (s-1/2) r1
        + (s*s-s) r2, including the signed midpoint impulse r0.
        """
        g = self.grid
        u = 2 * (_max(w) + _max(v))
        _check(self.row_l1 * max(u, 2 * _max(d) + _max(w)))
        change = 2 * (w - v)
        D = g.B @ (2 * d + w)
        W = g.B @ w
        A = g.B @ change
        _check(
            max(
                _max(D) * self.stiff + _max(W) * self.damp,
                2 * _max(W) * self.stiff + _max(A) * self.damp,
                _max(A) * self.stiff,
            )
        )
        a0 = g.k * D + g.r * W
        a1 = 2 * g.k * W + g.r * A
        a2 = g.k * A
        _check(
            max(map(_max, (a0, a1, a2))) * self.col_l1
            + _max(self.impulse) * _max(change)
            + 4 * g.tick * C * max(map(_max, first + last))
        )
        y0 = self.impulse * change + g.B.T @ a0
        y1 = g.B.T @ a1
        y2 = g.B.T @ a2
        f, u = first
        k, y = last
        h = g.tick * C
        i0 = y0 - h * (u + y)
        i1 = y1 - 2 * h * (y - u)
        if f is u and k is y:
            p0, p1 = i0, i1
        else:
            p0 = y0 - h * (f + k)
            p1 = y1 - 2 * h * (k - f)
        return (i0, i1, y2, p0, p1, W, A)


def degree(g):
    """Select the degree. Reliability does not depend on this estimate.

    Very coarse time divisions retain the original kinematic path.
    Its defect is still bounded and may be large.
    """
    b = abs(g.B)
    width = b.sum(1).A1
    elastic = np.sqrt((b.T @ (width * g.k / C) / g.mass).max())
    viscous = (b.T @ (width * g.r / g.Rscale) / g.mass).max()
    length = (elastic + viscous) / g.tick
    if length <= 1.9:
        return 10
    if length <= 3:
        return 14
    if length <= 5:
        return 18
    return 2


class Reconstruction:
    """Integrate the polynomial defect of the stored, quantized motion.

    The base displacement has coefficients D, V, delta/2 and velocity
    V, delta. The two correction polynomials start from the previous
    correction endpoint. Their coefficients, times amp, remain integers.
    Every j+1 divides the j-th velocity coefficient exactly. This ensures
    that the displacement derivative equals the velocity, including the
    last (truncated) term. No Taylor remainder estimate is required.
    """

    def __init__(self, sc, order):
        self.sc, self.order = sc, order
        self.amp = 128 if order > 2 else 1
        self.d = np.zeros_like(sc.impulse)
        self.v = np.zeros_like(sc.impulse)
        self.zeros = np.zeros_like(sc.impulse)
        self.budget = Q(0)
        self.heat = [0] * 4
        self.unit = denominator(order) * sc.unit * self.amp**2
        self.maps = np.zeros((4, sc.grid.cells))
        self.hilbert = 1.0 / (np.add.outer(np.arange(order), np.arange(order)) + 1)

    def dose(self):
        return [Q(x, self.unit) for x in self.heat]

    def step(self, r0, r1, r2, W, A):
        sc = self.sc
        g = sc.grid
        b = g.B
        amp = self.amp
        d, v = self.d, self.v
        E = []
        Z = []
        _check((max(_max(r0), _max(r2)) + _max(r1)) * amp)
        coeff = (r0 - r1 // 2, r1 - r2, r2)
        if np.any(r1 % 2):
            raise ArithmeticError("残差の一次係数を正確に二分できません。")
        ds, vs = _max(d), _max(v)
        self.coeff = []
        for j in range(self.order + 1):
            # Updates below allocate new arrays. Keep only the current
            # interval's coefficients for off-grid arrival queries.
            self.coeff.append((d, v))
            _check(sc.row_l1 * max(_max(d), _max(v)))
            D, U = b @ d, b @ v
            _check(2 * sc.stiff * _max(D) + sc.damp * _max(U))
            pressure = 2 * g.k * D + g.r * U
            force = amp * coeff[j] if j < 3 else self.zeros
            _check(sc.col_l1 * _max(pressure) + _max(force))
            y = b.T @ pressure + force
            if j < self.order:
                if j == 0:
                    _check(_max(U) + amp * (_max(W) + _max(A)))
                    U = U + amp * (W - A // 2)
                if j == 1:
                    _check(_max(U) + amp * _max(A))
                    U = U + amp * A
                Z.append(U)
            n = j + 1
            if n < self.order and self.order > 2:
                # Nearest multiple of n+1, ties toward positive infinity.
                den = sc.impulse * n * (n + 1)
                _check(_max(y) + _max(den))
                vnext = ((den // 2 - y) // den) * (n + 1)
                e = y + (sc.impulse * n) * vnext
            else:
                vnext, e = self.zeros, y
            q = sc.dual2(e)
            term = root(q) / (amp * n)
            self.budget += term
            E.append(q)
            if j == self.order:
                break
            dnext = v // n
            ds += _max(dnext)
            vs += _max(vnext)
            _check(max(ds, vs))
            self.d = self.d + dnext
            self.v = self.v + vnext
            d, v = dnext, vnext
        z = np.stack(Z)
        out = moments(z, g.r, g.kind)
        if min(out) < 0:
            raise ArithmeticError("散逸の積分値が負です。")
        for k, value in enumerate(out):
            self.heat[k] += value
        # Only maps are for visualization. The integral above sees no
        # floating-point products.
        u = z.astype(float) / self.amp
        placed = g.r * np.einsum("ij,ij->j", u, self.hilbert @ u) / sc.unit
        for k in range(4):
            self.maps[k] += g.share @ np.where(g.kind == k, placed, 0.0)
        return E, out


class Moments:
    """Prefix statistics determined by the initial state and stored W."""

    def __init__(self, g, same, order=None):
        self.scale = Scale(g)
        self.bins = [np.flatnonzero(g.kind == k) for k in range(4)]
        self.dt = [0] * 4
        self.work = self.error = self.sampled = 0
        self.sample_den = 1
        self.iteration = Q(0)
        self.steps = []
        m = degree(g) if order is None else order
        self.fine = Reconstruction(self.scale, m)
        self.chosen = self.fine if same else Reconstruction(self.scale, m)
        self.discrete = np.zeros(g.cells)
        self.sampling = np.zeros(g.cells)
        self.stopping = np.zeros(g.cells)

    def add(self, d, v, w, first, last, sample):
        sc = self.scale
        g = sc.grid
        self.start = (d, v, w)
        self.force_knots = (first[0], last[0])
        _, u = first
        _, y = last
        r, a, b, h, l, W, A = sc.residuals(d, v, w, first, last)
        r2 = sc.dual2(r)
        self.iteration += root(r2)
        high = self.fine.step(h, l, b, W, A)
        actual = high if self.chosen is self.fine else self.chosen.step(r, a, b, W, A)
        step_work = g.tick * C * dot(u + y, w)
        step_error = -dot(r, w)
        self.work += step_work
        self.error += step_error
        bins = []
        for k, rows in enumerate(self.bins):
            m = _form(W[rows], g.r[rows])
            self.dt[k] += m
            bins.append(m)
        self.steps.append((r2, step_work, step_error, bins, high, actual))
        values, denom = sample
        self.sampled += integer_sum(values)
        self.sample_den = denom
        self.sampling += values.ravel() / denom
        self.discrete += g.share @ (g.r * (W.astype(float) ** 2) / sc.unit)
        stops = -r.astype(float) * w / (2 * sc.unit)
        self.stopping += np.bincount(g.left, weights=stops, minlength=g.cells)
        self.stopping += np.bincount(g.right, weights=stops, minlength=g.cells)

    def ledger(self, shock):
        """Enclose all eight exact coordinates with signed reported centers."""
        high, actual, high_eps, actual_eps, denom = shock
        q, q0, eps, eps0 = (
            Q(integer_sum(a), denom) for a in (high, actual, high_eps, actual_eps)
        )
        qt = Q(self.sampled, self.sample_den)
        timing = [Q(w, self.scale.unit) for w in self.dt]
        fine, chosen = self.fine.dose(), self.chosen.dose()
        iteration = self.scale.measured(self.error)
        physical = [q, *fine]
        space_readout = q0 + sum(chosen)
        time_readout = qt + sum(timing)
        differences = [
            space_readout - sum(physical),
            time_readout - space_readout,
            iteration,
        ]
        stop = time_readout + iteration
        if sum(physical) + sum(differences) != stop:
            raise ArithmeticError("保存した8項が停止時の熱量と一致しません。")
        total = eps + heat_bar(sum(fine), self.fine.budget)
        spatial = eps0 + heat_bar(sum(chosen), self.chosen.budget)
        iterative = heat_bar(sum(timing), self.iteration)
        bars = [
            eps,
            *[heat_bar(x, self.fine.budget) for x in fine],
            Q(0) if self.fine is self.chosen else total + spatial,
            spatial + iterative,
            iterative,
        ]
        return {
            "values": physical + differences,
            "bars": bars,
            "total": sum(physical),
            "total_bar": total,
            "stopped": stop,
            "load_work": self.scale.measured(self.work),
            "midpoint": timing,
            "chosen": chosen,
            "sampled": qt,
            "selected": q0,
            "selected_rounding": eps0,
            "budgets": [self.iteration, self.chosen.budget, self.fine.budget],
        }

    def distribution(self, shock):
        fine, actual, _, _, denom = shock
        high = fine.ravel() / denom
        space = (actual - fine).ravel() / denom + (
            self.chosen.maps - self.fine.maps
        ).sum(axis=0)
        timing = (
            self.sampling
            - actual.ravel() / denom
            + self.discrete
            - self.chosen.maps.sum(axis=0)
        )
        return np.stack([high, *self.fine.maps, space, timing, self.stopping])
