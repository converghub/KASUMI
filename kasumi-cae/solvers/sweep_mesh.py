"""Conforming Freudenthal tetrahedra on the coupled tank's reference labels.

All lengths in nodes are integers in units of 1/n. Dividing mass and port
by 6 n³ restores physical nodal mass and area. The phase geometry is sampled
by coupled_grid before this rational construction.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise, permutations, product

from .coupled_grid import GAS, SOLID, WATER, geometry

_AXES = tuple(permutations(range(3)))


@dataclass(frozen=True)
class Mesh:
    n: int
    nodes: tuple[tuple[int, int, int], ...]
    tets: tuple[tuple[int, int, int, int], ...]
    axes: tuple[tuple[int, int, int], ...]
    phase: tuple[int, ...]
    mass: tuple[Q, ...]
    port: tuple[Q, ...]
    active: tuple[int, ...]
    surface: tuple[int, ...]
    edges: tuple[tuple[int, int, int], ...]


def _crossings(cells, xyz, base, strides, edges, surface):
    """Tangential contrasts across a material face, one grid step either side.

    Shared nodes have just one velocity. These are inter-layer surrogates
    for drag and slip, not jumps of the trace at a common point.
    """
    x, y, z = xyz
    left = cells[z, y, x]
    for axis, step in enumerate(strides):
        if xyz[axis] + 1 == cells.shape[2 - axis]:
            continue
        other = list(xyz)
        other[axis] += 1
        right = cells[tuple(reversed(other))]
        if left == right:
            continue
        channel = 4 if SOLID in (left, right) else 1
        tangent = [j for j in range(3) if j != axis]
        u, v = (strides[j] for j in tangent)
        for offset in (0, u, v, u + v):
            node = base + offset
            if channel == 1:
                surface.add(node + step)
            for j in tangent:
                edges.add((channel, 3 * node + j, 3 * (node + 2 * step) + j))


def build(p):
    """Build a conforming three-phase patch, with x=0 open at gas nodes."""
    n = p["grid"]
    if type(n) is not int or not 4 <= n <= 48:
        raise ValueError("grid must be an integer in [4, 48]")
    density = Q(str(p["density"]))
    if density <= 0:
        raise ValueError("solid density must be positive")
    rho = {GAS: Q(1), WATER: Q(2), SOLID: density}
    cells = geometry(p)
    extent = (2 * n, n, n)
    stride = (1, 2 * n + 1, (2 * n + 1) * (n + 1))
    nodes = tuple(
        (x, y, z) for z, y, x in product(range(n + 1), range(n + 1), range(2 * n + 1))
    )
    axes, tets, phase = [], [], []
    counts = [[0] * len(nodes) for _ in range(4)]
    ports = [0] * len(nodes)
    surface, edges = set(), set()
    for z, y, x in product(range(n), range(n), range(2 * n)):
        base = z * stride[2] + y * stride[1] + x
        kind = int(cells[z, y, x])
        channel = 3 if kind == SOLID else 2
        for order in _AXES:
            a, b, c = order
            first = base + stride[a]
            second = first + stride[b]
            tet = (base, first, second, second + stride[c])
            tets.append(tet)
            axes.append(order)
            phase.append(kind)
            for node in tet:
                counts[kind][node] += 1
            # The first three vertices form a triangle of area 1/(2*n²).
            if x == 0 and kind == GAS and c == 0:
                for node in tet[:3]:
                    ports[node] += n
            for u, v in pairwise(tet):
                for j in range(3):
                    edges.add((channel, 3 * u + j, 3 * v + j))
        _crossings(cells, (x, y, z), base, stride, edges, surface)
    if not surface or not any(ports):
        raise ValueError("A gas-water interface and a gas inlet are required")
    masses = tuple(
        sum(counts[k][i] * r for k, r in rho.items()) / 4 for i in range(len(nodes))
    )
    active = tuple(
        3 * i + j
        for i, node in enumerate(nodes)
        for j in range(3)
        if 0 < node[j] < extent[j] or (j == 0 and ports[i])
    )
    free = set(active)
    live_edges = tuple(sorted(e for e in edges if e[1] in free and e[2] in free))
    return Mesh(
        n,
        nodes,
        tuple(tets),
        tuple(axes),
        tuple(phase),
        masses,
        tuple(map(Q, ports)),
        active,
        tuple(sorted(surface)),
        live_edges,
    )


def seed(mesh, swirl: Q) -> tuple[Q, ...]:
    """Compact gas rotation about (1/5, 7/10), strongest at mid-depth.

    Remove non-gas and wall-normal components of the sampled rotation.
    This is a vortex in a compressible gas with no solenoidal constraint.
    """
    amplitude = Q(swirl)
    values = [Q(0)] * (3 * len(mesh.nodes))
    if not amplitude:
        return tuple(values)
    mixed = {
        v for tet, k in zip(mesh.tets, mesh.phase, strict=True) if k != GAS for v in tet
    }
    free = set(mesh.active)
    radius = Q(2, 5)
    for i, (x, y, z) in enumerate(mesh.nodes):
        if i in mixed or 5 * x >= 3 * mesh.n:
            continue
        dx = (Q(x, mesh.n) - Q(1, 5)) / radius
        dy = (Q(y, mesh.n) - Q(7, 10)) / radius
        depth = Q(z, mesh.n)
        bump = 1 - dx**2 - dy**2
        if bump > 0:
            # 3*t*(1-t²)² <= 48/(25*sqrt(5)) < 1 on [0,1].
            factor = 3 * amplitude * bump**2 * (4 * depth * (1 - depth)) ** 2
            for j, component in enumerate((-dy, dx)):
                if 3 * i + j in free:
                    values[3 * i + j] = factor * component
    return tuple(values)
