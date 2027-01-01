"""State and observation operators for the conforming three-phase sweep."""

from fractions import Fraction as Q

from .coupled_grid import SOLID
from .sweep_box import Box
from .sweep_kernel import (
    ZERO,
    enclose,
    gradient,
    incidence,
    line,
    propose,
    receiver,
    stored,
)
from .sweep_mesh import seed


def pair(m, n, u, v, hd):
    """Implicit midpoint pair. hd includes the heat-dependent multiplier."""
    if hd.lo < 0 or m.lo <= 0 or n.lo <= 0:
        raise ValueError("negative damping or nonpositive nodal mass")
    z = (u - v) / (1 + hd * (1 / m + 1 / n) / 2)
    impulse = hd * z
    return u - impulse / m, v + impulse / n, hd * z.square()


def bounds(box):
    return [box.lo, box.hi]


class State:
    def __init__(self, mesh, p, step, speed, gain):
        k, drag, slip, swirl = (
            Q(str(p[key])) for key in ("modulus", "drag", "slip", "swirl")
        )
        if type(step) is not int or step <= 0 or min(k, drag, slip, gain) < 0:
            raise ValueError(
                "positive time denominator and nonnegative material coefficients required"
            )
        self.mesh = mesh
        self.scale = 6 * mesh.n**3
        self.step = step
        self.number = 0
        self.wind = Box.of(speed)
        self.gain = Box.of(gain)
        self.rates = [
            Box.of(d * mesh.n**2 / step) for d in (Q(0), drag, Q(1, 16), Q(1, 8), slip)
        ]
        self.inc = incidence(mesh)
        self.mass = [Box.of(m) for m in mesh.mass]
        self.area = [Box.of(a) for a in mesh.port]
        self.shear = [Box.of(k) if phase == SOLID else ZERO for phase in mesh.phase]
        self.v = list(map(Box.of, seed(mesh, swirl)))
        self.q = [ZERO] * len(self.v)
        self.heat = [ZERO] * 5
        self.local = [[ZERO] * len(mesh.nodes) for _ in range(5)]
        self.mach = [ZERO] * len(mesh.nodes)
        self.supplied = self.rev = ZERO
        self.trial_work = self.row_upper = 0
        self.initial = self.observe()[1]

    def move(self, a):
        node, axis = divmod(a, 3)
        A = self.area[node] if axis == 0 else ZERO
        patch = [
            line(gradient(self.mesh, t, self.q), axis, g, self.shear[t])
            for t, g in self.inc[node]
        ]
        args = patch, self.step, self.mass[node], self.v[a], A, self.wind
        trial = propose(*args)
        w, budget = enclose(*args, trial)
        self.trial_work += budget
        self.q[a] += w / self.step
        # Only this row of each incident gradient changed. Along each
        # reference path its three columns are successive differences.
        for t, _ in self.inc[node]:
            u, v, r, s = (self.q[3 * j + axis] for j in self.mesh.tets[t])
            row = self.mesh.n * ((v - u).mag + (r - v).mag + (s - r).mag)
            self.row_upper = max(self.row_upper, row)
        self.v[a] = 2 * w - self.v[a]
        if A.hi:
            mach, loss, rev, supplied = receiver(self.wind, w, A / self.step)
            self.mach[node] = mach
            self.heat[0] += loss
            self.local[0][node] += loss
            self.rev += rev
            self.supplied += supplied

    def damp(self, c, a, b):
        i, j = a // 3, b // 3
        hd = self.rates[c] * (1 + self.gain * sum(self.heat) / self.scale)
        self.v[a], self.v[b], loss = pair(
            self.mass[i], self.mass[j], self.v[a], self.v[b], hd
        )
        self.heat[c] += loss
        self.local[c][i] += loss / 2
        self.local[c][j] += loss / 2

    def advance(self):
        order = reversed if self.number % 2 else iter
        for a in order(self.mesh.active):
            self.move(a)
        for edge in order(self.mesh.edges):
            self.damp(*edge)
        self.number += 1

    def observe(self):
        energy = sum(
            (self.mass[a // 3] * v.square() / 2 for a, v in enumerate(self.v)), ZERO
        )
        volumes = []
        for t, k in enumerate(self.shear):
            J, e = stored(gradient(self.mesh, t, self.q), k)
            volumes.append(J)
            energy += e
        return volumes, energy / self.scale

    def report(self):
        volumes, energy = self.observe()
        heat = [q / self.scale for q in self.heat]
        rev = self.rev / self.scale
        work = self.supplied / self.scale
        defect = energy - self.initial + sum(heat) + rev - work
        if not defect.lo <= 0 <= defect.hi:
            raise ArithmeticError("energy balance excludes zero")
        report = {
            "step": self.number,
            "row_upper": self.row_upper,
            "energy": bounds(energy),
            "input": bounds(work),
            "heat": [bounds(x) for x in heat],
            "rev": bounds(rev),
            "closure": bounds(defect),
            "trial_work_upper": -(-self.trial_work // self.scale),
            "min_J": min(J.lo for J in volumes),
            "max_J": max(J.hi for J in volumes),
            "max_q_radius": max(x.rad for x in self.q),
            "max_v_radius": max(x.rad for x in self.v),
            "max_J_radius": max(x.rad for x in volumes),
            "max_mach": [max(x.lo for x in self.mach), max(x.hi for x in self.mach)],
            "surface_y": max(
                max(0, x.lo, -x.hi)
                for x in (self.q[3 * i + 1] for i in self.mesh.surface)
            ),
        }
        return report, volumes
