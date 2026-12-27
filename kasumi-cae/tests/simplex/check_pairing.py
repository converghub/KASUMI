"""Synthetic same-side and opposite-side cell pairs at zero velocity."""

from itertools import combinations, permutations, product
from math import factorial

import numpy as np
import polys as P
from check_arithmetic import stamp
from check_domain import Grid, p2order

from solvers import face, moments, orientation, simplex


def pair(d, opposite):
    verts = np.vstack((np.zeros(d), np.eye(d), np.eye(d)[0] * (-1 if opposite else 2)))
    nodes = [[0, *range(1, d + 1)], [0, d + 1, *range(2, d + 1)]]
    mids = {}
    pts = list(verts)
    for row in nodes:
        for edge in combinations(row[: d + 1], 2):
            key = tuple(sorted(edge))
            if key not in mids:
                mids[key] = len(pts)
                pts.append((verts[edge[0]] + verts[edge[1]]) / 2)
            row.append(mids[key])
    return np.asarray(pts), np.asarray(nodes)


def data(g):
    ids = {}
    faces = np.zeros((2, g.d + 1), dtype=int)
    signs = np.ones_like(faces)
    for i, row in enumerate(g.nodes):
        for j in range(g.d + 1):
            key = tuple(sorted(np.delete(row[: g.d + 1], j)))
            if key in ids:
                signs[i, j] = -1
            else:
                ids[key] = len(ids)
            faces[i, j] = ids[key]
    return {
        "nodes": g.nodes,
        "face": faces,
        "sign": signs,
        "velocity": np.zeros_like(g.points),
        "raw": np.zeros(len(ids)),
    }


if __name__ == "__main__":
    hashes = stamp()
    for d in (2, 3):
        for correct in (True, False):
            pts, base = pair(d, correct)
            accepted = solver = checker = cached = 0
            rng = np.random.default_rng(1337 + d)
            for left, right in product(permutations(range(d + 1)), repeat=2):
                ids = rng.permutation(len(pts))
                cells = ids[
                    np.asarray([base[0][p2order(left)], base[1][p2order(right)]])
                ]
                positions = pts[np.argsort(ids)]
                g = Grid(positions, cells)
                # Verify actual sign against the rational cell Jacobian.
                limits = orientation.certify(
                    g.points,
                    cells,
                    simplex.basis(np.eye(d + 1))[1],
                    block=1,
                    orientations=True,
                )
                assert np.array_equal(limits[0], g.det_lo) and np.array_equal(
                    limits[1], g.det_hi
                )
                sides = []
                common = set(cells[0, : d + 1]) & set(cells[1, : d + 1])
                assert len(common) == d
                for row, actual in zip(cells, limits[2], strict=True):
                    x = g.points[row[: d + 1]]
                    J = [
                        [
                            P.constant(d, P.F(x[j + 1, a]) - P.F(x[0, a]))
                            for j in range(d)
                        ]
                        for a in range(d)
                    ]
                    assert bool(actual) == (P.value(P.det(J), (0,) * d) > 0)
                    f = next(k for k in range(d + 1) if row[k] not in common)
                    seq = [row[k] for k in range(d + 1) if k != f]
                    inv = sum(a > b for a, b in combinations(seq, 2))
                    perm = sorted(
                        (k for k in range(d + 1) if k != f), key=row.__getitem__
                    ) + [f]
                    y = np.asarray(P.nodes(d)[: d + 1])[perm]
                    A = [
                        [P.constant(d, int(y[j + 1, a] - y[0, a])) for j in range(d)]
                        for a in range(d)
                    ]
                    parity = (-1) ** int(d - f + inv)
                    assert P.value(P.det(A), (0,) * d) == parity
                    sides.append((1 if actual else -1) * parity)
                assert (sides[0] == -sides[1]) == correct
                try:
                    f = face.Faces(g)
                except ValueError as error:
                    if correct:
                        raise
                    assert (
                        "向き" in str(error)
                        or "orientation" in str(error)
                        or "同じ側" in str(error)
                    ), error
                    solver += 1
                g.positive = limits[2].copy()
                try:
                    fast = face.Faces(g)
                except ValueError as error:
                    assert not correct and "同じ側" in str(error), error
                    cached += 1
                else:
                    assert correct
                    assert np.array_equal(fast.idx, f.idx) and np.array_equal(
                        fast.sign, f.sign
                    )
                assert np.array_equal(g.positive, limits[2])
                try:
                    n, _ = moments.integrated(data(g), g.points)
                except ValueError as error:
                    assert not correct and (
                        "orientation" in str(error) or "向き" in str(error)
                    ), error
                    checker += 1
                else:
                    assert correct and not any(n)
                    accepted += 1
            expected = factorial(d + 1) ** 2
            assert accepted + checker == expected
            assert solver == checker == cached
            print(
                f"{d}D opposite_sides={correct} exact_accepted={accepted} "
                f"exact_rejected={checker} face_constructor_rejected={solver} cached_rejected={cached}"
            )
    assert stamp() == hashes
    print("PASS for exact moment, constructor and parity checks")
