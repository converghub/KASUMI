"""Exact reference geometry for affine motions of labelled tetrahedra.

Each tetrahedron has constant density 1, 2 or 3 for gas, liquid or solid.
Interfaces of any dimension below three have zero material volume.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm

_PHASES = ("gas", "liquid", "solid")


@dataclass(frozen=True, slots=True)
class Domain:
    volumes: tuple[Q, ...]  # gas, liquid, solid
    inverse: tuple[Q, ...]  # row-major inverse of integral rho X X^T
    moment: tuple[Q, ...]  # row-major integral rho X X^T
    bound: Q  # common evaluation and gradient bound


def _point(v):
    if not isinstance(v, (list, tuple)) or len(v) != 3:
        raise ValueError("expected a three-dimensional vertex")
    if any(type(x) not in (int, Q) for x in v):
        raise TypeError("vertices need integer or Fraction coordinates")
    return tuple(map(Q, v))


def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


class _Cell:
    """Use a local denominator so the separating-axis test uses only integers."""

    def __init__(self, phase, vertices):
        if phase not in _PHASES:
            raise ValueError("expected gas, liquid or solid")
        if not isinstance(vertices, (tuple, list)) or len(vertices) != 4:
            raise ValueError("expected four vertices")
        points = tuple(map(_point, vertices))
        self.phase = _PHASES.index(phase)
        self.lo = tuple(map(min, zip(*points, strict=True)))
        self.hi = tuple(map(max, zip(*points, strict=True)))
        s = self.scale = lcm(*(x.denominator for p in points for x in p))
        self.pts = tuple(tuple(int(x * s) for x in p) for p in points)
        self.edges = tuple(_sub(b, a) for a, b in combinations(self.pts, 2))
        self.normals = tuple(
            _cross(_sub(b, a), _sub(c, a)) for a, b, c in combinations(self.pts, 3)
        )
        # The first three edges start at vertex 0. Face 012 has the first normal.
        self.volume = Q(abs(_dot(self.normals[0], self.edges[2])), 6 * s**3)
        if not self.volume:
            raise ValueError("degenerate tetrahedron")


def _separate(a, b):
    """Candidate axes are face normals and pairwise edge cross products."""

    def separates(n):
        if not any(n):
            return False
        u = [_dot(v, n) for v in a.pts]
        v = [_dot(v, n) for v in b.pts]
        return (
            max(u) * b.scale <= min(v) * a.scale or max(v) * a.scale <= min(u) * b.scale
        )

    return any(map(separates, a.normals + b.normals)) or any(
        separates(_cross(e, f)) for e, f in product(a.edges, b.edges)
    )


def _inverse(h):
    # h is symmetric positive definite for every nonempty volume mesh.
    rows = tuple(_cross(h[i], h[j]) for i, j in ((1, 2), (2, 0), (0, 1)))
    det = _dot(h[0], rows[0])
    if det <= 0:
        raise ValueError("non-positive mass moment")
    return tuple(x / det for row in rows for x in row)


def domain(cells):
    """Integrate a finite collection of phase/vertex pairs, rejecting overlap."""
    mesh = sorted((_Cell(*item) for item in cells), key=lambda c: c.lo[0])
    if not mesh:
        raise ValueError("empty domain")
    volumes = [Q(0)] * 3
    h = [[Q(0)] * 3 for _ in range(3)]
    bound = Q(1)
    active = []
    for cell in mesh:
        active = [other for other in active if other.hi[0] > cell.lo[0]]
        for other in active:
            if any(
                other.hi[i] <= cell.lo[i] or cell.hi[i] <= other.lo[i] for i in (1, 2)
            ):
                continue
            if not _separate(other, cell):
                raise ValueError("tetrahedra overlap in positive volume")
        active.append(cell)
        volumes[cell.phase] += cell.volume
        bound = max(bound, 2 * max(map(abs, cell.lo + cell.hi)))
        # A uniform tetrahedron has E[lambda_i lambda_j]=(1+[i=j])/20.
        sums = tuple(map(sum, zip(*cell.pts, strict=True)))
        weight = cell.volume * (cell.phase + 1) / (20 * cell.scale**2)
        for i, j in product(range(3), repeat=2):
            h[i][j] += weight * (sums[i] * sums[j] + sum(p[i] * p[j] for p in cell.pts))
    return Domain(
        tuple(volumes), _inverse(h), tuple(x for row in h for x in row), bound
    )


def box_cells(phase, lo, hi):
    """Triangulate an axis-aligned box along its main diagonal."""
    a, b = _point(lo), _point(hi)
    if phase not in _PHASES or any(a[i] >= b[i] for i in range(3)):
        raise ValueError("invalid material box")
    out = []
    for order in permutations(range(3)):
        p = list(a)
        vertices = [a]
        for i in order:
            p[i] = b[i]
            vertices.append(tuple(p))
        out.append((phase, tuple(vertices)))
    return out


def cube_cells():
    """Solid half-size cube in water below z=0 and gas above."""
    a = Q(1, 2)
    out = box_cells("solid", (-a,) * 3, (a,) * 3)
    for phase, z0, z1, z2, z3 in (("liquid", -1, 0, -1, -a), ("gas", 0, 1, a, 1)):
        out.extend(box_cells(phase, (-a, -a, z2), (a, a, z3)))
        for l, r in ((-1, -a), (a, 1)):
            out.extend(box_cells(phase, (l, -1, z0), (r, 1, z1)))
            out.extend(box_cells(phase, (-a, l, z0), (a, r, z1)))
    return out


def skew_cells():
    """Solid, liquid and gas where x, y or z is respectively largest."""
    cube = box_cells("solid", (-1,) * 3, (1,) * 3)
    return [
        (phase, cell[1])
        for phase, cell in zip(
            ("solid", "solid", "liquid", "liquid", "gas", "gas"), cube, strict=True
        )
    ]
