"""Velocity-gradient spectrum at one preassigned gas vertex.

A vorticity component alone can also respond to simple shear. Check
whether a real 3 x 3 stencil has a non-real pair, with the same dyadic
motion and the same per-face radius as the other arrival observations.
The discriminant convention is that of the monic characteristic cubic.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

from .coupled_grid import GAS, VEL


@dataclass(frozen=True)
class Band:
    center: Q
    radius: Q = Q(0)

    def __add__(self, other):
        return Band(self.center + other.center, self.radius + other.radius)

    def __sub__(self, other):
        return Band(self.center - other.center, self.radius + other.radius)

    def __mul__(self, other):
        return Band(
            self.center * other.center,
            abs(self.center) * other.radius
            + abs(other.center) * self.radius
            + self.radius * other.radius,
        )

    @property
    def negative(self):
        return self.center + self.radius < 0


def discriminant(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    t = a + e + i
    s = (a * e - b * d) + (a * i - c * g) + (e * i - f * h)
    p = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return (
        t * t * (s * s)
        - s * s * s * Band(Q(4))
        - t * t * t * p * Band(Q(4))
        - p * p * Band(Q(27))
        + t * s * p * Band(Q(18))
    )


@dataclass(frozen=True)
class Rotation:
    vertex: tuple
    gas: bool
    start: Band
    arrival: Band

    def display(self, interval):
        return {
            "vertex": list(self.vertex),
            "gas": self.gas,
            "start": interval(self.start.center, self.start.radius),
            "arrival": interval(self.arrival.center, self.arrival.radius),
            "confirmed": self.gas and self.start.negative and self.arrival.negative,
        }


def observe(g, initial, stored, scale, bound):
    """All distances and velocity-gradient entries use reference coordinates."""
    n = g.n
    # Round the nominal vortex centre to a vertex with ties upwards.
    vertex = ((31 * n + 10) // 20, (3 * n + 2) // 4, (n + 1) // 2)
    x, y, z = (i - 1 for i in vertex)
    step = (1, 2 * n, 2 * n**2)
    base = x + step[1] * y + step[2] * z
    cube = [
        base + i + step[1] * j + step[2] * k for i, j, k in product(range(2), repeat=3)
    ]
    gas = all(int(g.material.flat[id_]) == GAS for id_ in cube)

    def measure(v, unit, delta):
        def entry(i, j):
            def face(index, side=1):
                k = int(g.ids[i, side, index])
                return Band(Q(int(v[k]), unit), delta) if k >= 0 else Band(Q(0))

            if i == j:
                pairs = [face(p) - face(p, 0) for p in cube]
            else:
                other = 3 - i - j
                pairs = [
                    face(p + step[j]) - face(p) for p in (base, base + step[other])
                ]
            return sum(pairs, Band(Q(0))) * Band(Q(n, len(pairs)))

        return discriminant([[entry(i, j) for j in range(3)] for i in range(3)])

    return Rotation(
        vertex, gas, measure(initial, VEL, Q(0)), measure(stored, scale, bound)
    )
