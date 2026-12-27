"""Exact range of a stored P2 field on triangles and tetrahedra.

The Bernstein hull discards cells which cannot improve either extremum.
On remaining cells visit the relative interiors of all subsimplices. An
interior extremum of the restricted quadratic is stationary. If the
restricted Hessian is singular, a null direction from a stationary point
reaches the boundary at the same value. Consequently vertices and the
unique interior stationary points of nonsingular restrictions suffice.
"""

from fractions import Fraction
from itertools import combinations

import numpy as np

from .orientation import _dyadic


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        (b, c), (d, e) = a
        return b * e - c * d
    (b, c, d), (e, f, g), (h, i, j) = a
    return b * (f * j - g * i) + c * (g * h - e * j) + d * (e * i - f * h)


def stationary(M, indices):
    """Value of lambda' M lambda with positive barycentric coordinates."""
    first, *rest = indices
    base = M[first][first]
    rhs = [base - M[first][j] for j in rest]
    columns = [[M[i][j] - M[first][j] - M[i][first] + base for j in rest] for i in rest]
    den = determinant(columns)
    if not den:
        return None
    coordinate = [
        determinant(columns[:i] + [rhs] + columns[i + 1 :]) for i in range(len(rest))
    ]
    if den < 0:
        coordinate = [-t for t in coordinate]
        den = -den
    if min(coordinate) <= 0 or sum(coordinate) >= den:
        return None
    # At the stationary point M lambda is constant on the support.
    return Fraction(
        base * den - sum(b * v for b, v in zip(rhs, coordinate, strict=True)), den
    )


def exact_range(nodes, field):
    """Exact rational range over all *used* coefficients of a finite mesh."""
    if (
        nodes.ndim != 2
        or nodes.shape[1] not in (6, 10)
        or not len(nodes)
        or field.ndim != 1
        or not np.isfinite(field).all()
        or not np.issubdtype(nodes.dtype, np.integer)
        or nodes.min() < 0
        or nodes.max() >= len(field)
    ):
        raise ValueError("二次要素と節点値を確認してください。")
    n = 3 if nodes.shape[1] == 6 else 4
    edges = list(combinations(range(n), 2))
    faces = [side for k in range(2, n + 1) for side in combinations(range(n), k)]
    integer, den = _dyadic(field)
    data = integer[nodes]
    lo, hi = Fraction(2 * data.min()), Fraction(2 * data.max())
    bound = np.stack(
        [
            4 * data[:, n + k] - data[:, i] - data[:, j]
            for k, (i, j) in enumerate(edges)
        ],
        axis=1,
    )
    selected = np.flatnonzero(
        (bound.min(axis=1) < lo.numerator) | (bound.max(axis=1) > hi.numerator)
    )
    for idx in selected:
        outer = bound[idx]
        if min(outer) >= lo and max(outer) <= hi:
            continue
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            M[i][i] = 2 * data[idx, i]
        for (i, j), value in zip(edges, outer, strict=True):
            M[i][j] = M[j][i] = value
        for side in faces:
            # The barycentric expansion on the side is a convex
            # combination of its entries. Diagonal entries are nodal.
            if not any(M[i][j] < lo or M[i][j] > hi for i, j in combinations(side, 2)):
                continue
            q = stationary(M, side)
            if q is not None:
                lo, hi = min(lo, q), max(hi, q)
    return lo / (2 * den), hi / (2 * den)
