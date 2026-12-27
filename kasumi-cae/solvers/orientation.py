"""Local orientation proof for the stored binary64 P2 mesh, using integers.

Each column of the Jacobian is affine in barycentric coordinates. Multiply
these d linear interpolants in the determinant and collect identical
monomials. The sums of integer mixed determinants have the same signs as
the Bernstein coefficients (the omitted multinomial factors are positive).
"""

from __future__ import annotations

from itertools import combinations, combinations_with_replacement, permutations
from math import factorial

import numpy as np


def _dyadic(values):
    pairs = [float(x).as_integer_ratio() for x in values.flat]
    power = max(b for a, b in pairs)
    ints = np.asarray([a * (power // b) for a, b in pairs], dtype=object)
    return ints.reshape(values.shape), power


def _mixed(J, seq):
    if len(seq) == 2:
        a, b = seq
        return J[:, a, 0, 0] * J[:, b, 1, 1] - J[:, a, 1, 0] * J[:, b, 0, 1]
    a, b, c = seq
    p, q, r = J[:, a, :, 0].T
    s, t, u = J[:, b, :, 1].T
    v, w, x = J[:, c, :, 2].T
    return p * (t * x - u * w) + q * (u * v - s * x) + r * (s * w - t * v)


def certify(points, nodes, corner_grad, block=4096, *, orientations=False):
    """Reject ambiguous signs. Does not test global self-intersection."""
    if not np.isfinite(points).all():
        raise ValueError("格子点に非有限値があります。")
    d = points.shape[1]
    if d not in (2, 3) or not np.all(corner_grad == np.rint(corner_grad)):
        raise ValueError("単体基底の頂点微分が不正です。")
    D = corner_grad.astype(np.int64).astype(object)
    groups = [
        (sorted(set(permutations(n))))
        for n in combinations_with_replacement(range(d + 1), d)
    ]
    lower, upper, positive = [], [], []
    base = factorial(d)
    for i in range(0, len(nodes), block):
        part = nodes[i : i + block]
        used, inds = np.unique(part, return_inverse=True)
        pos, scale = _dyadic(points[used])
        coord = pos[inds.reshape(part.shape)]
        J = coord.transpose(0, 2, 1)[:, None, :, :] @ D
        # Choose the orientation independently in every cell. The mesh
        # does not need a globally consistent ordering of its vertices.
        signed = []
        for group in groups:
            mixed = sum(_mixed(J, seq) for seq in group)
            signed.append(mixed * (base // len(group)))
        v = np.stack(signed, axis=1)
        small, large = v.min(axis=1), v.max(axis=1)
        bad = (small <= 0) & (large >= 0)
        if bad.any():
            k = i + int(np.flatnonzero(bad)[0])
            raise ValueError(
                f"要素 {k + 1} のヤコビアンが領域全体で同符号と確認できません。"
                "形状の狭い隙間と格子幅を調整してください。"
            )
        positive.append(small > 0)
        den = scale**d * base
        lo = np.minimum(abs(small), abs(large))
        hi = np.maximum(abs(small), abs(large))
        lower.append(np.fromiter((int(n) / den for n in lo), float))
        upper.append(np.fromiter((int(n) / den for n in hi), float))
    limits = (
        np.nextafter(np.concatenate(lower), 0),
        np.nextafter(np.concatenate(upper), np.inf),
    )
    return (*limits, np.concatenate(positive)) if orientations else limits


def conforming(nodes, d, boundary=None):
    """Match every undirected P2 edge globally, including boundary elements."""
    a = nodes[:, : d + 1]
    v = np.sort(a, axis=1)
    if np.any(v[:, 1:] == v[:, :-1]):
        raise ValueError("一つの要素に同じ頂点が二度現れます。")

    def edges(arr, n):
        pairs = list(combinations(range(n), 2))
        return np.sort(arr[:, pairs].reshape(-1, 2), axis=1), arr[:, n:].ravel()

    pair, mid = edges(nodes, d + 1)
    if boundary is not None:
        rank = d * (d + 1) // 2
        if boundary.ndim != 2 or boundary.shape[1] != rank or boundary.min() < 0:
            raise ValueError("二次境界要素の接続が不正です。")
        side, extra = edges(boundary, d)
        if np.any(~np.isin(boundary.ravel(), nodes)):
            raise ValueError("境界に未接続の節点が含まれます。")
        pair = np.vstack((pair, side))
        mid = np.concatenate((mid, extra))
    order = np.lexsort((pair[:, 1], pair[:, 0]))
    edge = pair[order]
    equal = np.all(edge[1:] == edge[:-1], axis=1)
    middle = mid[order]
    if np.any(equal & (middle[1:] != middle[:-1])):
        raise ValueError("共有辺の中間節点が一致しません。")
    unique = np.unique(mid)
    if len(unique) != len(mid) - np.sum(equal) or np.intersect1d(unique, v).size:
        raise ValueError("異なる辺や頂点が同じ中間節点を参照しています。")


def corners(nodes, d):
    indices = np.arange(d + 1)
    slots = np.array([indices[indices != i] for i in indices])
    return nodes[:, slots].reshape(-1, d)


def check_faces(nodes, d, ids):
    """An incidence must match unordered faces in both directions."""
    ordered = np.sort(corners(nodes, d), axis=1)
    index = ids.ravel()
    m = int(index.max()) + 1
    if m > len(index) or index.min() < 0 or np.any(np.bincount(index) == 0):
        raise ValueError("面番号に欠番があります。")
    ref = np.empty((m, d), dtype=ordered.dtype)
    ref[index] = ordered
    if not np.array_equal(ref[index], ordered) or len(np.unique(ref, axis=0)) != m:
        raise ValueError("面番号と要素の頂点が対応しません。")
