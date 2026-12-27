#!/usr/bin/env python3
"""Exact arithmetic examples for the frozen two-way grain/MAC exchange.

All reported energy quantities are twice the kinetic energy in normalized
mass units. The central audit uses only fractions and integers. Display
rounding, when requested, happens after all identities have been checked.
"""

from __future__ import annotations

import argparse
import csv
import json
from dataclasses import dataclass, replace
from fractions import Fraction as R
from itertools import combinations, product
from math import ceil, floor
from pathlib import Path

AXES = range(3)
L = 1 << 22
Vec = tuple[R, R, R]
Cell = tuple[int, int, int]
Face = tuple[int, Cell]


def require(ok, name):
    if not ok:
        raise AssertionError(name)


def vec(x=0, y=0, z=0) -> Vec:
    return R(x), R(y), R(z)


ZERO = vec()
E = (vec(1), vec(0, 1), vec(0, 0, 1))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mul(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), R())


def sq(x):
    return dot(x, x)


def absolute(x):
    return tuple(abs(a) for a in x)


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b * f - c * e, c * d - a * f, a * e - b * d


def vsum(values):
    v = ZERO
    for x in values:
        v = add(v, x)
    return v


def up(x, scale):
    return R(ceil(x * scale), scale)


def rounded(x, scale):
    return tuple(R(round(a * scale), scale) for a in x)


@dataclass(frozen=True)
class Grain:
    # Physical semiaxes are sqrt(5/3) times the rational support radii A,C.
    mass: R
    A: R
    C: R
    n: Vec
    x: Vec
    v: Vec = ZERO
    omega: Vec = ZERO

    @property
    def transverse(self):
        return self.mass * (self.A**2 + self.C**2) / 3

    @property
    def axial(self):
        return self.mass * 2 * self.A**2 / 3

    def apply(self, z, transverse, axial):
        return add(mul(transverse, z), mul((axial - transverse) * dot(self.n, z), self.n))

    def inertia(self, z):
        return self.apply(z, self.transverse, self.axial)

    def inverse(self, z):
        return self.apply(z, 1 / self.transverse, 1 / self.axial)

    def arm(self, d, sign):
        return mul(sign, self.apply(E[d], self.A, self.C))

    def point_v(self, r):
        return add(self.v, cross(self.omega, r))

    def energy(self):
        return self.mass * sq(self.v) + dot(self.omega, self.inertia(self.omega))

    def momentum(self):
        return mul(self.mass, self.v)

    def angular(self):
        return add(cross(self.x, self.momentum()), self.inertia(self.omega))

    def check(self):
        require(min(self.mass, self.A, self.C) > 0 and sq(self.n) == 1, "positive grain, unit axis")
        arms = [self.arm(d, sign) for d, sign in product(AXES, (-1, 1))]
        m = self.mass / 6
        require(6 * m == self.mass and vsum(arms) == ZERO, "six masses and centroid")
        for i, j in product(AXES, repeat=2):
            second = self.A**2 * (i == j) + (self.C**2 - self.A**2) * self.n[i] * self.n[j]
            require(sum(r[i] * r[j] for r in arms) == 2 * second, "six second moments")
        for w in (*E, self.omega):
            require(self.inverse(self.inertia(w)) == w, "inverse inertia")
            require(mul(m, vsum(cross(r, cross(w, r)) for r in arms)) == self.inertia(w),
                    "spin moment")
        require(m * sum(sq(self.point_v(r)) for r in arms) == self.energy(), "six kinetic")


def interpolate(site, shape):
    """Trilinear stencil in cell-centre coordinates. Clamp before splitting."""
    lo, frac = [], []
    for x, size in zip(site, shape):
        y = min(max(x, R()), R(size - 1))
        lo.append(floor(y))
        frac.append(y - floor(y))
    weights = {}
    for offset in product((0, 1), repeat=3):
        w = R(1)
        for d in AXES:
            w *= frac[d] if offset[d] else 1 - frac[d]
        if w:
            i = tuple(lo[d] + offset[d] for d in AXES)
            weights[i] = weights.get(i, R()) + w
    require(sum(weights.values()) == 1 and min(weights.values()) > 0, "stencil partition")
    centre = vsum(mul(w, i) for i, w in weights.items())
    clamped = tuple(min(max(x, R()), R(n - 1)) for x, n in zip(site, shape))
    require(centre == clamped, "trilinear first moment")
    return weights, centre


class Exchange:
    def __init__(self, shape, grains, mass, velocity, free_boundary=False):
        self.shape = shape
        self.g = grains
        self.cell = {i: R(mass(i)) for i in product(*(range(n) for n in shape))}
        require(min(self.cell.values()) > 0, "positive cell masses")
        self.inc = {}
        self.slots = {i: [] for i in self.cell}
        for i in self.cell:
            for d, side in product(AXES, (0, 1)):
                f = d, tuple(i[k] + (side if k == d else 0) for k in AXES)
                self.inc.setdefault(f, []).append(i)
                self.slots[i].append(f)
        self.mf, self.u, self.y = {}, {}, {}
        self.free = set()
        for f, cells in self.inc.items():
            d, idx = f
            self.mf[f] = sum(self.cell[i] for i in cells) / 2
            self.y[f] = sub(idx, mul(R(1, 2), E[d]))
            if len(cells) == 2 or free_boundary:
                self.free.add(f)
            self.u[f] = R(velocity(f)) if f in self.free else R()
        self.U = {i: vsum(mul(self.u[f] / 2, E[f[0]]) for f in self.slots[i])
                  for i in self.cell}
        self.m, self.r, self.x, self.s, self.delta, self.cx = {}, {}, {}, {}, {}, {}
        self.by_body, self.by_cell = {}, {i: {} for i in self.cell}
        self.weights = {}
        for b, g in enumerate(grains):
            g.check()
            self.by_body[b] = []
            for d, sign in product(AXES, (-1, 1)):
                q = b, d, sign
                self.by_body[b].append(q)
                self.m[q] = g.mass / 6
                self.r[q] = g.arm(d, sign)
                self.x[q] = add(g.x, self.r[q])
                self.s[q] = g.point_v(self.r[q])
                w, self.cx[q] = interpolate(self.x[q], shape)
                for i, value in w.items():
                    self.weights[i, q] = value
                    self.by_cell[i][q] = value
                self.delta[q] = sub(vsum(mul(v, self.U[i]) for i, v in w.items()), self.s[q])
        self.load = self.loads()
        self.D = self.diagonal(self.load)
        require(sum(self.load.values()) == sum(self.m.values()), "load conservation")

    def loads(self, scale=None):
        return {i: sum((up(v * self.m[q], scale) if scale else v * self.m[q]
                        for q, v in w.items()), R()) for i, w in self.by_cell.items()}

    def diagonal(self, loads):
        d = dict.fromkeys(self.m, R(1))
        for (i, q), w in self.weights.items():
            d[q] += w * loads[i] / self.cell[i]
        return d

    def spread(self, J):
        return {(i, q): mul(w, J[q]) for (i, q), w in self.weights.items()}

    def totals(self, A):
        rows = dict.fromkeys(self.cell, ZERO)
        cols = dict.fromkeys(self.m, ZERO)
        for (i, q), a in A.items():
            rows[i] = add(rows[i], a)
            cols[q] = add(cols[q], a)
        require(vsum(rows.values()) == vsum(cols.values()), "packet row and column sums")
        return rows, cols

    def state(self, grains, velocity):
        k = sum(g.energy() for g in grains) + sum(self.mf[f] * x**2 for f, x in velocity.items())
        p = vsum(g.momentum() for g in grains)
        h = vsum(g.angular() for g in grains)
        for f, x in velocity.items():
            normal = mul(self.mf[f] * x, E[f[0]])
            p = add(p, normal)
            h = add(h, cross(self.y[f], normal))
        return k, p, h

    def apply(self, A):
        """Direct updates and pre/post energies. No gap is formed by subtraction."""
        rows, cols = self.totals(A)
        rigid_cost = rigid_gap = R()
        grains = []
        for b, g in enumerate(self.g):
            nodes = self.by_body[b]
            impulse = vsum(cols[q] for q in nodes)
            torque = vsum(cross(self.r[q], cols[q]) for q in nodes)
            dv = mul(1 / g.mass, impulse)
            dw = g.inverse(torque)
            grains.append(replace(g, v=add(g.v, dv), omega=add(g.omega, dw)))
            rigid_cost += g.mass * sq(dv) + dot(dw, torque)
            require(sum(dot(self.s[q], cols[q]) for q in nodes)
                    == dot(g.v, impulse) + dot(g.omega, torque), "sample work")
            for q in nodes:
                actual = add(dv, cross(dw, self.r[q]))
                rigid_gap += self.m[q] * sq(sub(actual, mul(1 / self.m[q], cols[q])))
        require(rigid_cost + rigid_gap == sum(sq(j) / self.m[q] for q, j in cols.items()),
                "rigid projection")
        fluid_cost = face_variance = wall_gap = R()
        wall_p = wall_h = ZERO
        velocity = self.u.copy()
        for f, cells in self.inc.items():
            d = f[0]
            imp = sum(rows[i][d] for i in cells) / 2
            for i, j in combinations(cells, 2):
                slope = rows[i][d] / self.cell[i] - rows[j][d] / self.cell[j]
                face_variance += self.cell[i] * self.cell[j] * slope**2 / (4 * self.mf[f])
            if f in self.free:
                velocity[f] -= imp / self.mf[f]
                fluid_cost += imp**2 / self.mf[f]
            else:
                reaction = mul(-imp, E[d])
                wall_p = add(wall_p, reaction)
                wall_h = add(wall_h, cross(self.y[f], reaction))
                wall_gap += imp**2 / self.mf[f]
        face_gap = face_variance + wall_gap
        require(fluid_cost + face_gap == sum(sq(p) / self.cell[i] for i, p in rows.items()),
                "face variance and wall reactions")
        k0, p0, h0 = self.state(self.g, self.u)
        k1, p1, h1 = self.state(grains, velocity)
        require(p0 == add(p1, wall_p), "total linear momentum")
        drift = sub(add(h1, wall_h), h0)
        require(drift == vsum(cross(sub(self.x[q], i), a) for (i, q), a in A.items()),
                "total angular momentum with packet torques")
        work = sum(dot(sub(self.U[i], self.s[q]), a) for (i, q), a in A.items())
        cost = rigid_cost + fluid_cost
        require(k0 - k1 == 2 * work - cost, "direct energy from packet work")
        require(work**2 <= k0 * cost, "work Cauchy bound")
        require(min(k1, rigid_gap, face_variance, wall_gap, cost) >= 0, "nonnegative pieces")
        return dict(loss=k0 - k1, work=work, cost=cost, rigid_gap=rigid_gap,
                    face_variance=face_variance, wall_gap=wall_gap, torque=drift)

    def mixing(self, J):
        gap = R()
        for i, w in self.by_cell.items():
            for q, r in combinations(w, 2):
                change = sub(mul(1 / self.m[q], J[q]), mul(1 / self.m[r], J[r]))
                gap += w[q] * self.m[q] * w[r] * self.m[r] * sq(change) / self.cell[i]
        return gap

    def cost_diagonal(self, J):
        return sum(self.D[q] * sq(j) / self.m[q] for q, j in J.items())

    def verify(self, J):
        A = self.spread(J)
        trial = self.apply(A)
        work = sum(dot(j, self.delta[q]) for q, j in J.items())
        budget = 2 * work - self.cost_diagonal(J)
        gaps = [trial["rigid_gap"], self.mixing(J), trial["face_variance"] + trial["wall_gap"]]
        require(min(gaps) >= 0 and trial["loss"] == budget + sum(gaps), "three gaps")
        require(trial["work"] == work, "transpose transfer work")
        require(trial["torque"] == vsum(cross(sub(self.x[q], self.cx[q]), j)
                                          for q, j in J.items()), "clamp torque")
        best = self.propose(self.D, R(1))
        regret = self.cost_diagonal({q: sub(J[q], best[q]) for q in J})
        require(budget + regret == self.floor(self.D, R(1)) and (regret == 0) == (J == best),
                "unique optimum of the diagonal guarantee")
        return dict(trial, budget=budget, mixing=gaps[1])

    def propose(self, d, theta):
        return {q: mul(self.m[q] * theta / d[q], x) for q, x in self.delta.items()}

    def floor(self, d, theta):
        return sum(self.m[q] * (theta / d[q]) * (2 - theta) * sq(x)
                   for q, x in self.delta.items())

    def penalty(self, e):
        rows, cols = self.totals(e)
        return (sum(sq(r) / self.cell[i] for i, r in rows.items()) +
                sum(sq(c) / self.m[q] for q, c in cols.items()))

    def marker_gate(self, A, cap):
        """Simultaneously retain exactly the nonnegative marker margins."""
        require(all(cap[i] >= self.load[i] for i in cap), "pre-filter load cover")
        weights = {e: w * self.m[e[1]] for e, w in self.weights.items()}
        by_node = {q: [] for q in self.m}
        for edge in weights:
            by_node[edge[1]].append(edge)
        rows = {i: [(i, q) for q in self.by_cell[i]] for i in self.cell}

        def margin(q):
            return sum(2 * dot(sub(self.U[i], self.s[q]), A[i, q])
                       - (1 + cap[i] / self.cell[i]) * sq(A[i, q]) / weights[i, q]
                       for i, _ in by_node[q])

        values = {q: margin(q) for q in self.m}
        kept = {e: x if values[e[1]] >= 0 else ZERO for e, x in A.items()}
        require(all((values[q] >= 0 or all(kept[e] == ZERO for e in edges))
                    for q, edges in by_node.items()), "rejection removes the full column")
        trial = self.apply(kept)
        margin_sum = sum(max(x, R()) for x in values.values())

        def variance(edges, mass):
            return sum((weights[e] * weights[f] / mass *
                        sq(sub(mul(1 / weights[e], kept[e]), mul(1 / weights[f], kept[f])))
                        for e, f in combinations(edges, 2)), R())

        marker = sum(variance(edges, self.m[q]) for q, edges in by_node.items())
        cell = sum(variance(edges, self.cell[i]) for i, edges in rows.items())
        surplus = sum((cap[i] - self.load[i]) / self.cell[i] * sq(kept[i, q]) / weights[i, q]
                      for i, q in kept)
        require(min(marker, cell, surplus) >= 0, "nonnegative gate costs")
        require(trial["loss"] == margin_sum + marker + cell + surplus + trial["rigid_gap"]
                + trial["face_variance"] + trial["wall_gap"], "marker ledger")
        require(trial["loss"] >= margin_sum >= 0, "local acceptance")
        return dict(rejected=sum(x < 0 for x in values.values()), lower=margin_sum,
                    marker_variance=marker, cell_variance=cell, surplus=surplus, loss=trial["loss"])

    def packets(self, J, ideal, scale):
        A = self.spread(J)
        t = {edge: rounded(v, scale) for edge, v in A.items()}
        result = self.apply(t)
        errors = {edge: sub(t[edge], v) for edge, v in A.items()}
        r = dict.fromkeys(A, (R(1, 2 * scale),) * 3)
        for edge, e in errors.items():
            require(max(absolute(e)) <= r[edge][0], "nearest integer")
        spread = self.totals(A)[0]
        probe = {}
        for i, q in A:
            fluid = sub(self.U[i], mul(1 / self.cell[i], spread[i]))
            grain = add(self.s[q], mul(1 / self.m[q], J[q]))
            probe[i, q] = sub(fluid, grain)
        correction = 2 * sum(dot(v, errors[e]) for e, v in probe.items()) - self.penalty(errors)
        bound = 2 * sum(dot(absolute(v), r[e]) for e, v in probe.items()) + self.penalty(r)
        require(abs(correction) <= bound, "roundoff error radius")
        require(result["loss"] == ideal["budget"] + result["rigid_gap"] + ideal["mixing"]
                + result["face_variance"] + result["wall_gap"] + correction, "signed work defect")
        require(ideal["budget"] - bound <= result["loss"], "guaranteed rounded lower bound")
        delta_tau = vsum(cross(sub(self.x[q], i), e) for (i, q), e in errors.items())
        require(result["torque"] == add(ideal["torque"], delta_tau), "clamp and rounding torque")
        accept = result["cost"] <= 2 * result["work"]
        require(accept == (result["loss"] >= 0), "energy guard")
        local = self.marker_gate(t, self.loads(scale))
        return dict(result, correction=correction, bound=bound, accept=accept, local=local)

    def audit(self, scale=L):
        up_load = self.loads(scale)
        for i, v in up_load.items():
            require(self.load[i] <= v <= self.load[i] + R(len(self.by_cell[i]), scale),
                    "upward rounding of positive weights")
        d = self.diagonal(up_load)
        require(all(1 <= self.D[q] <= v for q, v in d.items()), "safe diagonals")
        arbitrary = {q: vec(R(q[2], 23), R(1 - q[1], 37), R(q[0] - 1, 31))
                     for q in self.m}
        self.verify(arbitrary)
        for theta in (R(), R(1, 2), R(3, 2), R(2)):
            j = self.propose(d, theta)
            result = self.verify(j)
            require(0 <= self.floor(d, theta) <= result["loss"], "interval guarantee")
        j = self.propose(d, R(1))
        ideal = self.verify(j)
        paid = self.floor(d, R(1))
        allowance = sum((d[q] - self.D[q]) * sq(j[q]) / self.m[q] for q in self.m)
        require(ideal["budget"] == paid + allowance and allowance >= 0, "ceiling allowance")
        cost = ideal["cost"]
        require(ideal["work"] == paid and 0 <= cost <= paid, "unit-step work")
        step = paid / cost if cost else R()
        fast = self.verify(self.propose(d, step))
        if cost:
            require(fast["loss"] == paid**2 / cost, "line optimizer")
            require(fast["loss"] - ideal["loss"] == (paid - cost)**2 / cost, "line gain")
            require(step >= 1, "relative step")
        else:
            require(fast["loss"] == paid == 0, "null mode")
        nominal = self.marker_gate(self.spread(j), up_load)
        require(nominal["rejected"] == 0 and nominal["lower"] == paid,
                "all unrounded markers accepted")
        actual = self.packets(j, ideal, scale)
        return dict(bodies=len(self.g), cells=len(self.cell), edges=len(self.weights),
                    clamped_points=sum(self.x[q] != c for q, c in self.cx.items()),
                    max_factor=max(d.values()), floor=paid, allowance=allowance,
                    ideal=ideal, step=step, optimized_loss=fast["loss"], rounded=actual)


def scene(clamp):
    grains = [
        Grain(R(3, 8), R(1, 5), R(2, 7), vec(2, -1, 2), vec(R(6, 5), R(4, 5), R(6, 5)),
              vec(R(1, 3), 1, -2), vec(2, -3, 1)),
        Grain(R(11, 20), R(1, 4), R(1, 8), vec(1, 2, 2), vec(R(7, 4), R(5, 4), R(7, 4)),
              vec(-2, R(1, 2), 1), vec(1, -1, -1)),
        Grain(R(5, 12), R(1, 6), R(1, 3), vec(2, 2, -1),
              vec(R(-1, 16) if clamp else R(1, 2), R(5, 4), R(3, 4)),
              vec(1, 0, R(-1, 4)), vec(0, 1, R(1, 2))),
    ]
    grains = [replace(g, n=mul(R(1, 3), g.n)) for g in grains]

    def mass(i):
        return (R(1, 1024), R(7, 32), R(1))[sum(i) % 3]

    def velocity(f):
        d, i = f
        return R((i[0] * 13 + i[1] * 11 + i[2] * 17 + d * 7) % 23 - 11, 16)

    out = Exchange((3, 3, 3), grains, mass, velocity).audit()
    require((out["ideal"]["torque"] != ZERO) == clamp, "angular distinction")
    require(out["optimized_loss"] > out["ideal"]["loss"], "positive adaptive gain")
    return out


def saturated():
    grains = [Grain(R(1, 4), R(1, 16), R(1, 8), E[2], ZERO) for _ in range(32)]
    model = Exchange((1, 1, 1), grains, lambda _: R(1, 2), lambda f: E[0][f[0]], True)
    require(set(model.D.values()) == {R(17)}, "uniform coverage")
    values = {}
    for theta in (R(-1), R(), R(1), R(2), R(3), R(17)):
        result = model.verify(model.propose(model.D, theta))
        require(result["loss"] == 8 * theta * (2 - theta) / 17, "dense sharpness")
        values[str(theta)] = result["loss"]
    return dict(count=len(grains), factor=R(17), losses=values)


def mask_tradeoff(template, speed):
    """Exhaust all 64 column masks of the moving one-body line example."""
    g = replace(template.g[0], v=vec(-speed / L))
    m = Exchange(template.shape, [g], template.cell.__getitem__, template.u.__getitem__)
    J = m.propose(m.D, R(1))
    packets = {e: rounded(v, L) for e, v in m.spread(J).items()}
    chosen = m.marker_gate(packets, m.load)
    data = []
    for bits in product((0, 1), repeat=len(m.m)):
        flags = dict(zip(m.m, bits))
        a = {e: mul(flags[e[1]], v) for e, v in packets.items()}
        floor_value = sum(2*dot(sub(m.U[i], m.s[q]), v) -
                          (1 + m.load[i]/m.cell[i])*sq(v)/(m.weights[i, q]*m.m[q])
                          for (i, q), v in a.items())
        loss = m.apply(a)["loss"]
        require(floor_value <= loss and floor_value <= chosen["lower"], "arbitrary mask bound")
        data.append((floor_value, loss))
    require(max(data)[0] == chosen["lower"], "mask optimum attained")
    return dict(masks=len(data), retained=len(m.m) - chosen["rejected"],
                max_margin_times_L2=chosen["lower"] * L**2,
                gate_loss_times_L2=chosen["loss"] * L**2,
                all_loss_times_L2=data[-1][1] * L**2,
                max_loss_times_L2=max(y for _, y in data) * L**2)


def reversal():
    g = Grain(R(3, 4), R(3, 8), R(1, 32), E[0], vec(R(7, 4)))
    mesh = Exchange((3, 1, 1), [g], lambda i: R(9 if i[0] == 2 else 3, 16),
                    lambda f: R(96, L) if f == (0, (1, 0, 0)) else R())
    case = mesh.audit()
    require(mesh.loads(L) == mesh.load and set(mesh.D.values()) == {R(2)}, "exact load ceiling")
    require(case["floor"] * L**2 == R(1737, 32), "disk floor")
    require(case["rounded"]["loss"] * L**2 == -72, "disk reversal")
    require(case["rounded"]["work"] == 0 and not case["rounded"]["accept"], "reject disk")
    gate = case["rounded"]["local"]
    require(gate["rejected"] == 6 and gate["loss"] == 0, "local gate rejects harmful markers")
    moving = Exchange((3, 1, 1), [replace(g, v=vec(R(-11, L)))],
                      mesh.cell.__getitem__, mesh.u.__getitem__)
    moved = moving.audit()
    mixed = moved["rounded"]["local"]
    require(mixed["rejected"] == 1 and mixed["lower"] > 0, "one rejection, five accepted")
    mixed["ideal_loss_times_L2"] = moved["ideal"]["loss"] * L**2
    mixed["unfiltered_loss_times_L2"] = moved["rounded"]["loss"] * L**2
    mixed["filtered_loss_times_L2"] = mixed["loss"] * L**2
    require(mixed["ideal_loss_times_L2"] == R(15879261, 65536)
            and mixed["unfiltered_loss_times_L2"] == mixed["filtered_loss_times_L2"] == 60,
            "physical loss independent of mask in the moving example")
    mask = mask_tradeoff(mesh, R(21, 2))
    require(mask["retained"] == 1 and mask["max_margin_times_L2"] == R(13, 25)
            and mask["gate_loss_times_L2"] == 19 and mask["all_loss_times_L2"] == 54
            and mask["max_loss_times_L2"] == 55, "guarantee and physical optima differ")
    j = mesh.propose(mesh.D, R(1))
    samples = sorted({(i[0], v[0] * L) for (i, _), v in mesh.spread(j).items()})
    for cell, value in samples:
        require(abs(round(value) - value) < R(1, 2) and round(value) == (cell == 2),
                "disk strict nearest")
    return dict(ideal_floor_times_L2=case["floor"] * L**2,
                ideal_loss_times_L2=case["ideal"]["loss"] * L**2,
                rounded_loss_times_L2=case["rounded"]["loss"] * L**2,
                rounded_work_times_L2=case["rounded"]["work"] * L**2,
                packet_x_times_L=samples, local=gate, moving_variant=mixed,
                mask_tradeoff=mask, accept=case["rounded"]["accept"])


def interior_reversal(probe=None):
    """All 48 trilinear neighbors are active, without clamping or a load ceiling error."""
    g = Grain(R(3, 4), R(3, 8), R(1, 32), E[0], vec(R(7, 4), R(257, 128), R(257, 128)))
    mesh = Exchange((4, 4, 4), [g], lambda _: R(1),
                    lambda f: R(96, L) if f[0] == 0 and f[1][0] == 1 else R())
    require(mesh.x == mesh.cx and len(mesh.weights) == 48, "interior full trilinear stencil")
    require(mesh.load == mesh.loads(L), "exact dyadic deposits")
    j = mesh.propose(mesh.D, R(1))
    ideal = mesh.verify(j)
    a = mesh.spread(j)
    margin = min(R(1, 2) - abs(x*L - round(x*L)) for v in a.values() for x in v)
    require(margin > R(1, 17), "strict separation from every rounding tie")
    for (i, _), v in a.items():
        require(rounded(v, L) == (vec(R(1, L)) if i == (2, 2, 2) else ZERO),
                "all six impulses come from one stationary cell")
    actual = mesh.packets(j, ideal, L)
    require(ideal["torque"] == ZERO and actual["torque"] == vec(0, R(3, 64*L), R(-3, 64*L)),
            "pure quantization torque")
    require(ideal["loss"] > 0 and actual["loss"] * L**2 == -66, "interior sign reversal")
    require(actual["local"]["rejected"] == 6 and not actual["local"]["loss"],
            "interior local repair")
    if probe is not None:
        margins = dict.fromkeys(mesh.m, R())
        for (i, q), v in a.items():
            packet = rounded(v, L)
            work = dot(sub(mesh.U[i], mesh.s[q]), packet)
            charge = (1 + mesh.load[i]/mesh.cell[i]) * sq(packet) / (mesh.weights[i, q]*mesh.m[q])
            margins[q] += 2*work - charge
        require(all(x < 0 for x in margins.values()), "interior packet gate")
        for (i, q), v in a.items():
            slot = 2*q[1] + (q[2] > 0)
            corner = sum((i[k] - floor(mesh.x[q][k])) << k for k in AXES)
            w = mesh.weights[i, q]
            probe.append((slot, corner, *i, w, ceil(w * mesh.m[q] * L), mesh.load[i],
                          mesh.D[q], mesh.U[i][0] * L, v[0] * L, round(v[0] * L),
                          margins[q]*L**2, int(margins[q] >= 0)))
        probe.sort()
        require([(x[0], x[1]) for x in probe] == list(product(range(6), range(8))),
                "six supports with eight distinct corners")
    return dict(edges=len(a), nearest_margin_in_ticks=margin, ideal_loss_times_L2=ideal["loss"]*L**2,
                rounded_loss_times_L2=actual["loss"]*L**2, torque_times_L=mul(L, actual["torque"]),
                local=actual["local"])


def dyadic_weight(numerator, denominator):
    """Positive dyadic near the minimizer of b*denominator + numerator/b."""
    if not numerator or not denominator:
        return R(1, L) if not numerator else R(L)
    ratio = numerator / denominator
    return R(2)**((ratio.numerator.bit_length() - ratio.denominator.bit_length()) // 2)


def matvec(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def eliminate(matrix, rhs):
    """Independent exact row reduction. For singular systems set free entries to zero."""
    rows, cols = len(matrix), len(matrix[0])
    require(rows == len(rhs) and all(len(row) == cols for row in matrix), "matrix shape")
    a = [list(row) + [value] for row, value in zip(matrix, rhs)]
    pivots = []
    for j in range(cols):
        i = len(pivots)
        pivot = next((k for k in range(i, rows) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x / a[i][j] for x in a[i]]
        for k in range(rows):
            if k != i and a[k][j]:
                a[k] = list(sub(a[k], mul(a[k][j], a[i])))
        pivots.append(j)
        if len(pivots) == rows:
            break
    result = [R()] * cols
    for i, j in enumerate(pivots):
        result[j] = a[i][-1]
    require(matvec(matrix, result) == tuple(rhs), "consistent exact solution")
    return tuple(result), len(pivots)


def cyclic_grade(matrix, rhs, max_steps):
    basis, v = [], rhs
    for n in range(max_steps + 1):
        basis.append(v)
        _, rank = eliminate(basis, [R()] * len(basis))
        if rank == n:
            return n
        v = matvec(matrix, v)
    raise AssertionError("cyclic grade exceeded physical rank")


class Response:
    """Small, explicitly assembled comparator for the matrix-free Lean action."""

    def __init__(self, model, d):
        self.exchange = model
        self.nodes = tuple(model.m)
        self.faces = tuple(sorted(model.free))
        self.n = 3 * len(self.nodes)
        self.zero = (R(),) * self.n
        self.d = d
        self.slip = tuple(x for q in self.nodes for x in model.delta[q])
        self.resistance = tuple(d[q] / model.m[q] for q in self.nodes for _ in AXES)
        self.rhs = tuple(x / h for x, h in zip(self.slip, self.resistance))
        # Z maps velocity increments (body translation, spin and carrier
        # decrement) to removed slip. Assemble it by virtual work on a basis.
        self.Z = []
        for q, k in product(self.nodes, AXES):
            row = []
            for b in range(len(model.g)):
                if q[0] == b:
                    row.extend(E[k])
                    row.extend(cross(model.r[q], E[k]))
                else:
                    row.extend(ZERO + ZERO)
            for f in self.faces:
                coeff = sum((model.weights.get((i, q), R()) for i in model.inc[f]), R()) / 2
                row.append(coeff if f[0] == k else R())
            self.Z.append(tuple(row))
        self.invZ = [self.mass_apply(row, inverse=True) for row in self.Z]
        self.gram = [matvec(self.Z, row) for row in self.invZ]
        require(self.gram == list(zip(*self.gram)), "symmetry of unscaled response")
        self.act = [mul(1 / m, row) for m, row in zip(self.resistance, self.gram)]
        self.rank_limit = min(self.n, 6 * len(model.g) + len(self.faces))
        self.grade = cyclic_grade(self.act, self.rhs, self.rank_limit)

    def mass_apply(self, z, inverse):
        values = []
        for b, g in enumerate(self.exchange.g):
            v, spin = z[6*b:6*b+3], z[6*b+3:6*b+6]
            values.extend(mul(1 / g.mass if inverse else g.mass, v))
            values.extend(g.inverse(spin) if inverse else g.inertia(spin))
        for f, value in zip(self.faces, z[6*len(self.exchange.g):]):
            mass = self.exchange.mf[f]
            values.append(value / mass if inverse else value * mass)
        require(len(values) == len(z), "velocity increment size")
        return tuple(values)

    def weighted(self, x, y):
        return sum(h * a * b for h, a, b in zip(self.resistance, x, y))

    def unpack(self, x):
        return {q: x[3*k:3*k+3] for k, q in enumerate(self.nodes)}

    def increments(self, x):
        return matvec(zip(*self.invZ), x)

    def energy(self, z):
        return dot(z, self.mass_apply(z, inverse=False))

    def observed(self, x, exact, t, rhs_bound):
        """Measure actual state against exact drag, after quantizing the packets."""
        m = self.exchange
        J = self.unpack(x)
        A = {e: rounded(v, L) for e, v in m.spread(J).items()}
        rows, cols = m.totals(A)
        observed = []
        before = []
        for b, g in enumerate(m.g):
            pts = m.by_body[b]
            observed.extend(mul(1 / g.mass, vsum(cols[q] for q in pts)))
            observed.extend(g.inverse(vsum(cross(m.r[q], cols[q]) for q in pts)))
            before.extend(g.v + g.omega)
        for f in self.faces:
            observed.append(sum(rows[i][f[0]] for i in m.inc[f]) / (2 * m.mf[f]))
            before.append(-m.u[f])
        # Quantize the stored updated coordinates separately from the impulse packets.
        post = rounded(add(before, observed), L)
        estimate = add(before, self.increments(x))
        correct = add(before, self.increments(exact))
        state = self.energy(sub(post, correct))
        measured = self.energy(sub(post, estimate))
        b = dyadic_weight(rhs_bound, measured)
        combined = (1+b)*measured + (1+1/b)*rhs_bound
        c = dyadic_weight(combined, self.energy(post))
        change = abs(self.energy(post) - self.energy(correct))
        cap = c*self.energy(post) + (1+1/c)*combined
        require(t > 0 and state <= combined and change <= cap, "observed state and loss bounds")
        return dict(error=state, state_cap=combined, loss_difference=change, loss_cap=cap)

    def check(self, t):
        m = self.exchange
        matrix = [tuple(value + t * (i == j) for j, value in enumerate(row))
                  for i, row in enumerate(self.act)]
        exact, rank = eliminate(matrix, self.rhs)
        if t:
            require(rank == self.n, "positive resistance removes the kernel")
        else:
            require(self.grade <= rank <= self.rank_limit, "rank and grade")
        require(cyclic_grade(matrix, self.rhs, self.rank_limit) == self.grade, "common shifts")
        x, r, p = self.zero, self.rhs, self.rhs
        previous = R()
        first = None
        observed = None
        n = 0
        while True:
            w = dot(x, self.slip)
            cost = dot(x, matvec(self.gram, x))
            loss = 2*w - cost
            value = loss - t*self.weighted(x, x)
            require(self.energy(self.increments(x)) == cost, "Gram energy")
            require(value >= previous >= 0, "monotone CG objective")
            require(0 <= cost <= self.weighted(x, x), "diagonal window")
            require(r == sub(self.rhs, matvec(matrix, x)), "current scaled slip")
            norm = self.weighted(r, r)
            error = sub(exact, x)
            gap = dot(error, matvec(self.gram, error))
            err_sq = self.weighted(error, error)
            exact_value = dot(exact, self.slip)
            require(exact_value - value == gap + t * err_sq, "quadratic error")
            if t:
                cap = 4*t if t <= 1 else (1+t)**2
                require(gap <= norm / cap and err_sq <= norm / t**2, "reference-free bounds")
                require(exact_value <= value + norm / t, "objective certificate")
                if n == 1:
                    first = dict(state_error=gap, residual_bound=norm / cap)
                if n == self.grade and t == 1:
                    observed = self.observed(x, exact, t, norm / cap)
            if n in (0, 1, self.grade):
                require(m.verify(self.unpack(x))["loss"] == loss, "assembled versus direct")
            if norm == 0:
                break
            require(n < self.grade, "finite termination")
            ap = matvec(matrix, p)
            den = self.weighted(p, ap)
            require(den > 0, "CG denominator")
            alpha = norm / den
            if not n:
                pay = m.floor(self.d, R(1))
                q = m.verify(m.propose(self.d, R(1)))["cost"]
                require(alpha == pay / (q + t*pay), "first step = optimal multiplier")
            x = add(x, mul(alpha, p))
            r = sub(r, mul(alpha, ap))
            p = add(r, mul(self.weighted(r, r) / norm, p))
            previous = value
            n += 1
        require(n == self.grade and not gap, "full grade and unique velocity")
        if t:
            require(x == exact, "unique implicit impulse")
        else:
            require(matvec(self.gram, x) == self.slip, "zero final slip")
        result = dict(t=t, steps=n, rank=rank, loss=loss)
        if first is not None:
            result["first"] = first
        if observed is not None:
            result["observed"] = observed
        return result


def coupled_solver():
    grains = [
        Grain(R(3, 8), R(1, 8), R(1, 4), E[0], vec(R(3, 4)), vec(1, -2, 1), vec(1, 2, -1)),
        Grain(R(3, 8), R(1, 4), R(1, 8), E[1], vec(R(5, 4)), vec(-2, 1, 1), vec(-2, 1, 3)),
    ]
    m = Exchange((3, 1, 1), grains, lambda i: R(1 + i[0], 4),
                 lambda f: R(3 if f[1][0] == 1 else -1, 2))
    op = Response(m, m.diagonal(m.loads(L)))
    tests = [op.check(t) for t in (R(), R(1, 4), R(1), R(3))]
    require(tests[0]["rank"] == op.rank_limit < op.n, "singular many-marker system")
    return dict(unknowns=op.n, live_faces=len(op.faces), rank_limit=op.rank_limit,
                grade=op.grade, shifts=tests)


def sharp_bounds():
    g = Grain(R(3, 4), R(1, 8), R(1, 8), E[0], ZERO)
    values = {}
    for t in (R(1, 4), R(1), R(3)):
        e = min(t, R(1))
        d = R(2) / e
        speed = (e+t) * d
        m = Exchange((1, 1, 1), [g], lambda _: g.mass, lambda f: speed*E[0][f[0]], True)
        op = Response(m, dict.fromkeys(m.m, d))
        target = tuple(m.m[q] * E[0][k] for q in m.m for k in AXES)
        require(matvec(op.act, target) == mul(e, target), "translation mode")
        require(op.rhs == mul(e+t, target), "translation solution")
        residual = op.weighted(op.rhs, op.rhs)
        actual = op.energy(op.increments(target))
        cap = 4*t if t <= 1 else (1+t)**2
        require(actual > 0 and actual == residual / cap, "sharp state error constant")
        values[str(t)] = dict(response=e, residual_squared=residual, error_squared=actual)
    return values


def verify(probe=None):
    require([round(R(i, 2)) for i in (-5, -3, -1, 1, 3, 5)] == [-2, -2, 0, 0, 2, 2],
            "ties to even")
    stationary = Exchange((1, 1, 1), [Grain(R(1), R(1, 8), R(1, 8), E[2], ZERO)],
                          lambda _: R(1), lambda _: R()).audit()
    require(stationary["step"] == 0 and stationary["rounded"]["loss"] == 0, "rest")
    return dict(scale=L, quantity="twice kinetic energy lost", arithmetic="fractions",
                interior=scene(False), clamped=scene(True), uniform=saturated(),
                reversal=reversal(), interior_reversal=interior_reversal(probe), rest_verified=True,
                solver=coupled_solver(),
                sharp=sharp_bounds())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="directory for the exact JSON record")
    parser.add_argument("--exact", action="store_true", help="also print long fractions exactly")
    args = parser.parse_args()
    probe = []
    record = verify(probe)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        with (args.out / "interior_packets.csv").open("w", newline="", encoding="utf-8") as fp:
            writer = csv.writer(fp, lineterminator="\n")
            writer.writerow(("slot", "corner", "i", "j", "k", "weight", "ceil_mass_ticks",
                             "cell_load", "D", "cell_velocity_x_times_L", "packet_x_times_L",
                             "nearest_x_ticks", "marker_margin_times_L2", "accept_marker"))
            writer.writerows(probe)
        (args.out / "grain_exchange.json").write_text(
            json.dumps(record, default=str, sort_keys=True, indent=2) + "\n", encoding="utf-8")

    def display(x):
        if args.exact or len(str(x)) < 32:
            return str(x)
        return format(float(x), ".12g")

    print(json.dumps(record, default=display, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
