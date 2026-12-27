"""Independent weak-force, graph-center and primal-dual gap checks."""

from math import factorial
from statistics import median

import numpy as np
import polys as P
from check_arithmetic import p2order, stamp
from check_domain import Grid, bound, dot, graph
from check_pairing import pair

from solvers import face, reaction

F = P.F


def local_sensed(d, x, u, test, target):
    # Direct integrals of the entire convective reaction with boundary
    # term. No lookup table, ray coefficient or dual weight is used.
    v = P.solve_pull(x, u, target)[-1]
    chi = P.add(*(p for p, yes in zip(P.shape(d), test, strict=True) if yes))

    def advect(p):
        return P.add(*(P.mul(t, P.deriv(p, j)) for j, t in enumerate(v)))

    def evaluate(q):
        skew = P.sub(P.mul(q, advect(chi)), P.mul(chi, advect(q)))
        flux = sum(
            P.integral(P.mul(P.mul(q, chi), P.normal(v, j)), d, j)
            for j in range(d + 1)
            if j != 1
        )
        return (P.integral(skew, d) - flux) / 2

    return list(map(evaluate, P.field(u)))


def sub(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def add(a, b):
    return [x + y for x, y in zip(a, b, strict=True)]


def run(d):
    rng = np.random.default_rng(7414 + d)
    counts = exact = 0
    ratios = []
    direct = []
    for j in range(4):
        pts, cells = pair(d, True)
        # Permute the shared face but keep its opposite vertex in slot 1.
        for row in cells:
            perm = list(rng.permutation([k for k in range(d + 1) if k != 1]))
            perm.insert(1, 1)
            row[:] = row[p2order(perm)]
        pts = pts + rng.integers(-1, 2, pts.shape) / 128.0
        g = Grid(pts, cells)
        # Fix the *physical* wall opposite vertex 0 across relabelings.
        g.labels = np.where((g.boundary[:, :d] == 0).any(axis=1), "outlet", "wall")
        assert np.sum(g.labels == "wall") == 2
        f = face.Faces(g)
        assert f.idx[0, 1] == f.idx[1, 1]
        u = rng.integers(-12, 13, g.points.shape) / 16.0
        body = sorted(
            set(g.boundary[g.labels == "wall"].ravel())
            - set(g.boundary[g.labels == "outlet"].ravel())
        )
        assert body
        mask = np.zeros(g.n, dtype=bool)
        mask[body] = True
        assert not mask[g.boundary[g.labels == "outlet"]].any()
        raw, Pstar, p, project, W, B = graph(g, f, u)
        den = 2 * factorial(d + 4) * 16
        units = reaction.force_loads(g.nodes, body, u, f.idx, f.sign, f.free, den)
        f.velocity(u)
        written = add(raw, list(map(F, f.change)))
        w = [
            z + (F((-1) ** k, 8192) if f.free[k] else F(0))
            for k, z in enumerate(written)
        ]

        def response(Fg, g=g, f=f, pts=pts, u=u, mask=mask):
            total = [F(0)] * d
            for i, ids in enumerate(g.nodes):
                local = [
                    Fg[k] * int(s) for k, s in zip(f.idx[i], f.sign[i], strict=True)
                ]
                total = add(total, local_sensed(d, pts[ids], u[ids], mask[ids], local))
            return total

        measured = sub(response(Pstar), response(w))

        def balance(trial, B=B, f=f):
            s = trial[:]
            for row in B:
                k = next(k for k, c in enumerate(row) if c and f.outlet[k])
                s[k] -= row[k] * dot(row, trial)
            assert all(dot(row, s) == 0 for row in B)
            return s

        def inner(a, b, W=W):
            return sum(x * y / z for x, y, z in zip(a, b, W, strict=True) if z)

        def energy(a):
            return inner(a, a)

        gram = P.inverse(
            [
                [
                    sum(z * a * b for z, a, b in zip(W, left, right, strict=True))
                    for right in B
                ]
                for left in B
            ]
        )
        for charge, actual in zip(units, measured, strict=True):
            it = iter(charge)
            L = [F(next(it), den) if h else F(0) for h in f.free]
            assert actual == dot(L, sub(Pstar, w)) and actual
            direct.append(float(abs(actual)))
            load = [z * a for z, a in zip(W, L, strict=True)]
            ystar = [dot(row, [dot(inc, load) for inc in B]) for row in gram]
            for pr, du in [(0, 0), (0, 1), (1, 0), (1, 1), (100, -100)]:
                q = [x + F((-1) ** i * pr, 1024 + i) for i, x in enumerate(p)]
                y = [x + F((-1) ** i * du, 4194304 + i) for i, x in enumerate(ystar)]
                Q = project(q)
                S = balance(Q)
                A = [
                    z * (a - dot(col, y))
                    for z, a, col in zip(W, L, zip(*B, strict=True), strict=True)
                ]
                D = balance(A)
                rp, rd = sub(S, Q), sub(A, D)
                b = bound(energy(rp) * energy(rd), 100)
                center = dot(L, sub(S, w)) + inner(add(A, D), sub(Q, S)) / 2
                err = actual - center
                reflected = sub(sub(add(Pstar, Pstar), S), Q)
                assert 2 * err == inner(rd, reflected)
                assert 4 * err**2 <= energy(rp) * energy(rd) <= b * b
                if not pr or not du:
                    assert not b and not err
                    exact += 1
                else:
                    assert b
                    ratios.append(float(abs(2 * err) / b))
                counts += 1
    print(
        f"{d}D direct_force_components={len(direct)} identities={counts} "
        f"zero_radius_exact={exact} nonzero_radius={len(ratios)} "
        f"max_scaled_error={max(ratios):.8g} median_scaled_error={median(ratios):.8g}"
    )


if __name__ == "__main__":
    hashes = stamp()
    for d in (2, 3):
        run(d)
    assert hashes == stamp()
    print("PASS")
