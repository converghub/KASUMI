"""Exact-arithmetic enclosure of backflow on curved P2 outlet faces.

The velocity, geometry and applied RT increments are frozen binary64 data.
No approximation to a root or floating-point normal enters the bounds.
See docs/outlet.md for the derivation and the limits of this diagnostic.
"""

from __future__ import annotations

from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, inf, isfinite, nextafter

import numpy as np

from .orientation import _dyadic
from .simplex import vertices


@lru_cache(maxsize=2)
def _indices(d):
    # A degree d+1 Bernstein index is a sorted list of d+1 vertex slots.
    return tuple(combinations_with_replacement(range(d), d + 1))


@lru_cache(maxsize=2)
def _orbits(d):
    return tuple(tuple(set(permutations(row))) for row in _indices(d))


def _controls(point, d):
    # Twice the quadratic controls, converted from vertex/mid-edge values.
    c = {(i, i): tuple(2 * x for x in point[i]) for i in range(d)}
    for k, (i, j) in enumerate(combinations(range(d), 2), d):
        c[i, j] = c[j, i] = tuple(
            4 * m - a - b for m, a, b in zip(point[k], point[i], point[j])
        )
    return c


def _area(t, u=None):
    if u is None:
        return (t[1], -t[0])
    return (
        t[1] * u[2] - t[2] * u[1],
        t[2] * u[0] - t[0] * u[2],
        t[0] * u[1] - t[1] * u[0],
    )


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def _coefficients(d, x, u, rt):
    """Return the integer control net of a single oriented normal trace.

    x and u use the local face order. Two extra x rows are the opposite
    cell vertex and the midpoint of its edge to the first face vertex.
    rt is a constant already scaled to the output denominator.
    """
    X, V = _controls(x, d), _controls(u, d)
    tangents = [
        [tuple(a - b for a, b in zip(X[i, j], X[i, 0])) for i in range(d)]
        for j in range(1, d)
    ]
    area = {
        idx: _area(*(t[i] for t, i in zip(tangents, idx)))
        for idx in product(range(d), repeat=d - 1)
    }
    inward = [4 * m - 3 * a - c for m, a, c in zip(x[-1], x[0], x[-2])]
    test = _dot(inward, area[(0,) * (d - 1)])
    if not test:
        raise ValueError("出口の要素で面の向きを確認できません。")
    sign = -1 if test > 0 else 1
    factor = factorial(d + 1)
    return tuple(
        rt
        + sign
        * (factor // len(group))
        * sum(_dot(V[p[:2]], area[p[2:]]) for p in group)
        for group in _orbits(d)
    )


def _trace(flow):
    """A common positive denominator and one control net per outlet face."""
    f, g = flow.faces, flow.g
    d = g.d
    ids = np.flatnonzero(f.outlet)
    if d not in (2, 3) or not len(ids):
        raise ValueError("出口を含む二次元または三次元の格子を指定してください。")
    # No global orientation convention on the stored cells is needed.
    slot = {pair: k for k, pair in enumerate(combinations(range(d + 1), 2), d + 1)}
    order = []
    for j in range(d + 1):
        face = vertices(d, j)
        order.append([*face, j, slot[tuple(sorted((face[0], j)))]])
    cell = g.nodes[f.owner[ids]]
    local = np.take_along_axis(cell, np.array(order)[f.local[ids]], axis=1)
    points = g.points[local]
    values = np.column_stack(
        (flow.u[local[:, :-2]].reshape(len(ids), -1), flow.change[ids])
    )
    if not (np.isfinite(points).all() and np.isfinite(values).all()):
        raise ValueError("出口の座標、速度または流量補正に非有限値があります。")
    x, sx = _dyadic(points)
    v, sv = _dyadic(values)
    u = v[:, :-1].reshape(len(ids), -1, d)
    scale = 2 * factorial(d + 1) * sx ** (d - 1)
    rt = scale * factorial(d - 1)
    nets = [
        _coefficients(d, a, b, rt * c)
        for a, b, c in zip(x.tolist(), u.tolist(), v[:, -1].tolist())
    ]
    return nets, scale * sv


_BITS = 3
_BASE = 1 << _BITS


@lru_cache(maxsize=64)
def _restriction(d, i, j, r):
    """Move vertex i a fraction r / BASE towards j.

    Include the child's volume fraction (BASE-r)/BASE in its controls.
    All entries have the same denominator BASE**(d+2).
    """
    p = d + 1
    indices = {row: k for k, row in enumerate(_indices(d))}
    rows = []
    for row in indices:
        c = row.count(i)
        slots = list(row)
        rule = []
        for n in range(c + 1):
            weight = comb(c, n) * r**n * (_BASE - r) ** (c - n + 1) * _BASE ** (p - c)
            rule.append((indices[tuple(sorted(slots))], weight))
            if n < c:
                slots[slots.index(i)] = j
        rows.append(tuple(rule))
    return tuple(rows)


@lru_cache(maxsize=2)
def _directions(d):
    # Adjacent control pairs are proportional to the directional derivatives.
    idx = {row: k for k, row in enumerate(_indices(d))}
    dirs = {}
    for i, j in combinations(range(d), 2):
        dirs[i, j] = [
            (idx[tuple(sorted((*a, i)))], idx[tuple(sorted((*a, j)))])
            for a in combinations_with_replacement(range(d), d)
        ]
    return dirs


@lru_cache(maxsize=2)
def _corners(d):
    return tuple(_indices(d).index((j,) * (d + 1)) for j in range(d))


def _children(d, net):
    v = [net[i] for i in _corners(d)]
    a, b = min(v), max(v)
    if a < 0 < b:
        # Approximate a crossing only to choose the cut. Both sides of
        # the cut are always evaluated, including any other roots.
        i, j = v.index(a), v.index(b)
        r = (-a * _BASE + (b - a) // 2) // (b - a)
        r = max(1, min(r, _BASE - 1))
    else:
        # The corners alone can miss a sign change in the interior.
        dirs = _directions(d)
        i, j = max(dirs, key=lambda ij: max(abs(net[s] - net[t]) for s, t in dirs[ij]))
        r = _BASE // 2
    for left, right, h in ((i, j, r), (j, i, _BASE - r)):
        child = []
        for row in _restriction(d, left, right, h):
            val = 0
            for k, weight in row:
                val += net[k] * weight
            child.append(val)
        yield tuple(child)


def _positive_mean(values):
    """Exact mean of max(affine, 0) on an edge or triangle as a ratio."""
    a = sorted(values)
    d = len(a)
    if a[-1] <= 0:
        return 0, 1
    if a[0] >= 0:
        return sum(a), d
    if d == 2:
        return a[1] ** 2, 2 * (a[1] - a[0])
    if a[1] <= 0:
        return a[2] ** 3, 3 * (a[2] - a[0]) * (a[2] - a[1])
    # One negative vertex. Add the integral of the negative part.
    area = (a[1] - a[0]) * (a[2] - a[0])
    return sum(a) * area - a[0] ** 3, 3 * area


def _bounds(d, b):
    # Units are sum of controls (mean times number of coefficients).
    low = max(0, -sum(b))
    high = sum(-q for q in b if q < 0)
    if low == high:
        return low, high
    # Enclose -q by two parallel translates of its affine interpolant.
    p = d + 1
    v = [-b[i] for i in _corners(d)]
    r = [-p * q - sum(v[i] for i in a) for q, a in zip(b, _indices(d))]
    rmin, rmax = min(r), max(r)
    n, den = _positive_mean([p * t + rmin for t in v])
    low = max(low, n * len(b) // (den * p))
    n, den = _positive_mean([p * t + rmax for t in v])
    high = min(high, -((-n * len(b)) // (den * p)))
    return low, high


def _enclose(d, nets, scale):
    # The heap refines the largest remaining *absolute* gap first.
    # Limits control cost only. Every stopping point yields an enclosure.
    depth = 32
    precision = 70 if d == 2 else 32
    guard = 80
    shift = (d + 2) * _BITS
    unit = depth * shift
    den = scale * len(_indices(d)) * factorial(d - 1) << (guard + unit)
    heap = []
    lower = upper = mass = 0

    def record(net, remaining):
        nonlocal lower, upper
        a, b = _bounds(d, net)
        lower += a << remaining
        upper += b << remaining
        if remaining and a < b:
            heappush(heap, ((a - b) << remaining, remaining, net, a, b))

    for row in nets:
        mass += sum(map(abs, row))
        record(tuple(x << guard for x in row), unit)
    budget = mass << (guard + unit - precision)
    lo, hi = lower, upper
    for _ in range(4096):
        if hi - lo <= budget or not heap:
            break
        _, remaining, net, left, right = heappop(heap)
        lower -= left << remaining
        upper -= right << remaining
        for child in _children(d, net):
            record(child, remaining - shift)
        # Every partition yields valid bounds. Keep their intersection.
        lo, hi = max(lo, lower), min(hi, upper)
    if not 0 <= lo <= hi:
        raise ArithmeticError("出口逆流量の区間が不正です。")
    return lo, hi, den


def _outward(n, d, side):
    try:
        x = n / d
    except OverflowError as exc:
        raise OverflowError("出口逆流量が表現範囲を超えています。") from exc
    a, b = x.as_integer_ratio()
    if (a * d - n * b) * side < 0:
        x = nextafter(x, side * inf)
    if not isfinite(x):
        raise OverflowError("出口逆流量が表現範囲を超えています。")
    a, b = x.as_integer_ratio()
    if (a * d - n * b) * side < 0:
        raise ArithmeticError("出口逆流量を外向きに丸められません。")
    return x


def backflow(flow):
    """Lower and upper binary64 bounds on dimensionless inward outlet flux.

    Sum over the entire outlet, before normalization by the inlet area.
    Assumes the fixed, orientation-checked KASUMI curved simplex mesh.
    """
    nets, scale = _trace(flow)
    lo, hi, den = _enclose(flow.g.d, nets, scale)
    return _outward(lo, den, -1), _outward(hi, den, 1)
