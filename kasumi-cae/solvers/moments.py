"""Exact integrated normal flux of the frozen curved P2 predictor.

A face has d vertices. Velocity is quadratic, its oriented vector-area
density has degree d-1. Multiply all integrals by (2d)! so that after
rescaling coordinates and velocities onto integer lattices, only integer
operations remain. Both incident elements are checked on each free face.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod

import numpy as np

from .orientation import _dyadic, certify, check_faces, conforming


@lru_cache(maxsize=3)
def _derivative(n):
    # Reference derivatives of each shape function at the n vertices.
    # The first vertex is the origin. The others are coordinate vectors.
    a = np.eye(n, dtype=int)
    grad = a[:, 1:] - a[:, 0, None]
    mid = [
        4 * (a[:, i, None] * grad[j] + a[:, j, None] * grad[i])
        for i, j in combinations(range(n), 2)
    ]
    return np.concatenate(
        ((4 * a - 1)[:, :, None] * grad[None], np.stack(mid, axis=1)), axis=1
    )


@lru_cache(maxsize=2)
def _table(d):
    # The ordered tangents yield outward or inward area depending on the
    # cell orientation. A derivative towards the opposite vertex decides.
    slots = range(d + 1)
    mid = {pair: i for i, pair in enumerate(combinations(slots, 2), d + 1)}
    order = []
    for j in slots:
        vs = [s for s in slots if s != j]
        order.append(
            [
                *vs,
                *[mid[p] for p in combinations(vs, 2)],
                j,
                mid[tuple(sorted((vs[0], j)))],
            ]
        )

    def moment(seq):
        return (
            factorial(2 * d)
            // factorial(d - 1 + len(seq))
            * prod(factorial(seq.count(k)) for k in range(d))
        )

    weights = []
    for q in product(range(d), repeat=d - 1):
        weights.append(
            [2 * moment((j, j) + q) - moment((j,) + q) for j in range(d)]
            + [4 * moment(pair + q) for pair in combinations(range(d), 2)]
        )
    return (
        np.array(order),
        _derivative(d).astype(object),
        np.array(weights, dtype=object),
    )


def _dot(a, b):
    return np.sum(a * b, axis=-1)


def _flux(x, v, d, derivative, M):
    # x includes the opposite vertex and midpoint to it. v contains only
    # the trace nodes. All entries are unbounded Python integers.
    J = x[:, :-2].transpose(0, 2, 1)[:, None] @ derivative
    if d == 2:
        area = np.stack((J[:, :, 1, 0], -J[:, :, 0, 0]), axis=-1)
    else:
        a, b = J[:, :, None, :, 0], J[:, None, :, :, 1]
        area = np.stack(
            [
                a[..., (i + 1) % 3] * b[..., (i + 2) % 3]
                - a[..., (i + 2) % 3] * b[..., (i + 1) % 3]
                for i in range(3)
            ],
            axis=-1,
        ).reshape(len(x), d * d, d)
    inward = 4 * x[:, -1] - 3 * x[:, 0] - x[:, -2]
    side = _dot(inward, area[:, 0])
    if np.any(side == 0):
        raise ValueError("Singular face orientation")
    total = _dot(M @ v, area).sum(axis=1)
    return np.where(side > 0, -total, total), np.where(side > 0, -1, 1)


def integrated(data, points):
    """Numerators and common denominator; shared-face consistency checked."""
    cells, faces, sign = data["nodes"], data["face"], data["sign"]
    velocity = data["velocity"]
    d = velocity.shape[1]
    if (
        points.shape != velocity.shape
        or points.dtype != np.float64
        or not np.isfinite(points).all()
    ):
        raise ValueError("Invalid P2 coordinates")
    conforming(cells, d)
    check_faces(cells, d, faces)
    certify(points, cells, _derivative(d + 1))
    order, D, M = _table(d)
    X, sx = _dyadic(points)
    V, sv = _dyadic(velocity)
    out = np.empty(len(data["raw"]), dtype=object)
    visited = np.zeros(len(out), dtype=bool)
    orientation = np.zeros(len(out), dtype=np.int8)
    for start in range(0, len(cells), 2048):
        part = cells[start : start + 2048]
        local = part[:, order].reshape(-1, order.shape[1])
        values, sense = _flux(X[local], V[local[:, :-2]], d, D, M)
        which = faces[start : start + 2048].ravel()
        s = sign[start : start + 2048].ravel()
        # The first occurrence can have either sign in an exported table.
        candidate = np.where(s > 0, values, -values)
        seen = visited[which]
        # Express the outward sense relative to globally sorted vertices.
        # Coincident zero velocities must not mask a flipped neighbor.
        for a, b in combinations(range(d), 2):
            sense *= np.where(local[:, a] > local[:, b], -1, 1)
        sense = np.where(s > 0, sense, -sense)
        if not np.array_equal(orientation[which[seen]], sense[seen]):
            raise ValueError("Face neighbors have inconsistent orientations")
        orientation[which] = sense
        if not np.array_equal(orientation[which], sense):
            raise ValueError("Face neighbors have inconsistent orientations")
        if not np.array_equal(out[which[seen]], candidate[seen]):
            raise ValueError("Mismatched normal moments across blocks")
        out[which] = candidate
        visited[which] = True
        if not np.array_equal(out[which], candidate):
            raise ValueError("Mismatched normal moments on a shared face")
    if not visited.all():
        raise ValueError("Missing face")
    return out.tolist(), factorial(2 * d) * sx ** (d - 1) * sv
