"""Conforming two-element examples with every labeling of the second cell."""

from itertools import combinations, permutations
from math import factorial, isqrt

import numpy as np
import polys as P
from check_arithmetic import p2order, stamp

from solvers import face, moments, orientation, simplex

F = P.F


def dot(v, w):
    return sum((a * b for a, b in zip(v, w, strict=True)), F(0))


class Grid:
    assemble = simplex.Mesh.assemble
    integrate = simplex.Mesh.integrate

    def __init__(self, points, nodes):
        self.points = np.asarray(points, dtype=float)
        self.nodes = np.asarray(nodes, dtype=int)
        self.n, self.d = self.points.shape
        self.m, self.np2 = self.nodes.shape
        d = self.d
        slots = {}
        for row in self.nodes:
            for f in range(d + 1):
                ids = row[simplex.vertices(d, f)]
                key = tuple(sorted(ids[:d]))
                slots.setdefault(key, []).append(ids)
        self.boundary = np.asarray([v[0] for v in slots.values() if len(v) == 1])
        self.labels = np.asarray(
            ["wall" if i % d == 0 else "outlet" for i in range(len(self.boundary))]
        )
        self.coords = self.points[self.nodes]
        self.lam, w = simplex.quadrature(d, 4)
        self.phi, df = simplex.basis(self.lam)
        self.J, self.det, inv = simplex.geometry(self.coords, df)
        self.weights = self.det * w[None]
        self.vol = self.weights.sum(axis=1)
        self.grad = np.einsum("qib,kqba->kqia", df, inv)
        self.det_lo, self.det_hi = orientation.certify(
            self.points, self.nodes, simplex.basis(np.eye(d + 1))[1]
        )


def graph(g, f, u):
    B = f.B.toarray().astype(int).tolist()
    W = [F(w) if on else F(0) for w, on in zip(f.W, f.free, strict=True)]
    out = [None] * len(W)
    for i, row in enumerate(g.nodes):
        rates = P.solve_pull(g.points[row], u[row], [F(0)] * (g.d + 1))[3]
        for a, k in enumerate(f.idx[i]):
            r = int(f.sign[i, a]) * rates[a]
            assert out[k] in (None, r)
            out[k] = r
    assert None not in out
    n, den = moments.integrated(
        {"nodes": g.nodes, "face": f.idx, "sign": f.sign, "velocity": u, "raw": out},
        g.points,
    )
    assert out == [F(z, den) for z in n]

    def project(p):
        return [
            r - w * dot(col, p)
            for r, w, col in zip(out, W, zip(*B, strict=True), strict=True)
        ]

    A = [
        [sum(w * x * y for w, x, y in zip(W, left, right, strict=True)) for right in B]
        for left in B
    ]
    rhs = [dot(row, out) for row in B]
    p = [dot(row, rhs) for row in P.inverse(A)]
    target = project(p)
    assert all(not dot(row, target) for row in B)
    return out, target, p, project, W, B


def bound(x, k=40):
    return (
        F(isqrt((x.numerator << (2 * k)) // x.denominator) + 1, 1 << k) if x else F(0)
    )


def certificate(g, f, u, out, target, p, project, W, B):
    q = [x + F((-1) ** i, 128 + 8 * i) for i, x in enumerate(p)]
    trial = project(q)
    repair = trial[:]
    for i, row in enumerate(B):
        k = next(k for k, c in enumerate(row) if c and f.outlet[k])
        repair[k] -= dot(row, trial) * row[k]
    assert all(dot(row, repair) == 0 for row in B)

    def effort(v):
        return sum(x * x / w for x, w in zip(v, W, strict=True) if w)

    E = effort([s - r for s, r in zip(repair, trial, strict=True)])
    assert E > 0
    reflected = [2 * z - s - r for z, s, r in zip(target, repair, trial, strict=True)]
    assert effort(reflected) == E
    b = [bound(w * E) for w in W]
    assert all(abs(z) <= q for z, q in zip(reflected, b, strict=True))
    d = g.d
    potential, waves = P.modes(d)
    cost = [sum(abs(u) * sum(a) for a, u in c.items()) / 2 for c in potential]
    e = [F((-1) ** i * (i + 1), 65536) for i in range(len(potential))]
    velocity_cap, div_cap = F(0), F(0)
    ratios = []
    issued = [z + F((-1) ** j, 32768) for j, z in enumerate(trial)]
    grad_v, grad_u, flux, mp, mq, source = [F(0)] * 6
    face_count = np.bincount(f.idx.ravel())
    for i, row in enumerate(g.nodes):

        def local(r, i=i):
            return [r[k] * int(s) for k, s in zip(f.idx[i], f.sign[i], strict=True)]

        J, D, raw, rates, rhs, _, v = P.solve_pull(g.points[row], u[row], local(target))
        H = P.bernstein(D, d, d)
        floor = min(H.values())
        assert floor > 0
        emitted = local(issued)
        delta = [t - r for t, r in zip(emitted, rates, strict=True)]
        beta = [
            (abs(2 * t - s - r) + b[k]) / 2
            for t, s, r, k in zip(
                emitted, local(repair), local(trial), f.idx[i], strict=True
            )
        ]
        assert all(
            abs(z - t) <= bb
            for z, t, bb in zip(local(target), emitted, beta, strict=True)
        )
        modeshat = P.combine(waves, [r - z for r, z in zip(rhs, e, strict=True)])
        approx = [
            P.add(r, a, c) for r, a, c in zip(raw, P.rt(delta), modeshat, strict=True)
        ]
        difference = P.apply(J, [P.sub(r, a) for r, a in zip(v, approx, strict=True)])
        numerator = P.div(approx)
        vp, vq = P.field(u[row])[:2]
        product = P.mul(vp, vq)

        def conv(test, trial, approx=approx):
            derivative = P.add(
                *(P.mul(w, P.deriv(trial, i)) for i, w in enumerate(approx))
            )
            return P.integral(P.mul(test, derivative), d)

        grad_v += conv(vp, vq)
        grad_u += conv(vq, vp)
        mp += P.integral(P.mul(D, P.mul(vp, vp)), d)
        mq += P.integral(P.mul(D, P.mul(vq, vq)), d)
        source += P.integral(P.mul(numerator, product), d)
        flux += sum(
            P.integral(P.mul(P.normal(approx, a), product), d, a)
            for a, k in enumerate(f.idx[i])
            if face_count[k] == 1
        )
        # Exact degree-d Bernstein coefficients of the perturbed divergence.
        den = P.bernstein(numerator, d, d)
        T = max(abs(k) / H[a] for a, k in den.items())
        div_cap = max(div_cap, T)
        predicted = F(factorial(d - 1)) * sum(beta) + dot(list(map(abs, e)), cost)
        for j, component in enumerate(difference):
            Bmax = max(
                sum(abs(P.value(p, x)) for p in J[j]) for x in P.nodes(d)[: d + 1]
            )
            cap = Bmax * predicted / floor
            velocity_cap = max(velocity_cap, cap)
            # Stronger independent all-point check by degree elevation.
            controls = P.bernstein(component, d, d + 2)
            upper = max(map(abs, controls.values())) / floor
            assert upper <= cap
            ratios.append(float(upper / cap))
        for a, x in enumerate(P.lattice(d, d)):
            mean_error = sum(
                P.value(poly, (0,) * d) * z
                for poly, z in zip(potential, e, strict=True)
            )
            assert (
                P.value(numerator, x) == factorial(d) * sum(emitted) + e[a] - mean_error
            )
            assert abs(P.value(numerator, x)) <= T * P.value(D, x)
    skew = (grad_v - grad_u + flux) / 2
    assert 2 * (skew - grad_v) == source and source**2 <= div_cap**2 * mp * mq
    assert source and div_cap**2 * mp * mq
    print(
        f"{d}D exact_jump_and_mass_bound=PASS scaled_mass_ratio={float(source**2 / (div_cap**2 * mp * mq)) ** 0.5:.6g}"
    )
    print(
        f"{d}D exact_sphere=PASS perturbed_diagnostic_cells={g.m} uniform_velocity_cap={float(velocity_cap):.8g} "
        f"independent_Bernstein_upper_over_cap={max(ratios):.5g} uniform_divergence_cap={float(div_cap):.8g}"
    )


def run(d):
    rng = np.random.default_rng(801 + d)
    verts = [[0] * d, *[list(P.unit(d, i)) for i in range(d)], list(P.unit(d, 0))]
    verts[-1][0] = -1
    nodes = [[0, *range(1, d + 1)], [0, d + 1, *range(2, d + 1)]]
    points = list(np.array(verts, float))
    mids = {}
    for row in nodes:
        corners = row[: d + 1]
        for i, j in combinations(corners, 2):
            pair = tuple(sorted((i, j)))
            if pair not in mids:
                mids[pair] = len(points)
                points.append((points[i] + points[j]) / 2)
            row.append(mids[pair])
    points = np.asarray(points) + rng.integers(-1, 2, (len(points), d)) / 64.0
    u = rng.integers(-7, 8, points.shape) / 8.0
    velocity_error, raw_error, graph_error, adv_error, constant_error = (
        0.0,
        0.0,
        0.0,
        0.0,
        0.0,
    )
    count = 0
    for perm in permutations(range(d + 1)):
        g = Grid(points, [nodes[0], np.array(nodes[1])[p2order(perm)]])
        f = face.Faces(g)
        w, t, _psi, r = f.velocity(u)
        out, target, p, project, W, B = graph(g, f, u)
        if count == 0:
            certificate(g, f, u, out, target, p, project, W, B)
        raw_error = max(raw_error, abs(r - np.array(out, float)).max())
        graph_error = max(graph_error, abs(t - np.array(target, float)).max())
        S = f.advection(u, w, t, r).toarray()
        independent = np.zeros(S.shape)
        for i, row in enumerate(g.nodes):
            local = [
                target[k] * int(sign)
                for k, sign in zip(f.idx[i], f.sign[i], strict=True)
            ]
            J, D, _, _, _, _, v = P.solve_pull(points[row], u[row], local)
            mat = P.rational_advection(v, d)
            independent[np.ix_(row, row)] += np.asarray(mat, float)
            physical = P.apply(J, v)
            for a in (0, len(g.lam) // 2, -1):
                x = tuple(map(F, g.lam[a, 1:]))
                expected = np.array(
                    [P.value(poly, x) / P.value(D, x) for poly in physical], float
                )
                velocity_error = max(velocity_error, abs(expected - w[i, a]).max())
        adv_error = max(adv_error, abs(S - independent).max())
        constant_error = max(constant_error, abs(S @ np.ones(g.n)).max())
        count += 1
    print(
        f"{d}D two_cell_permutations={count} max_abs_raw={raw_error:.4g} max_abs_graph={graph_error:.4g} "
        f"max_abs_transport={velocity_error:.4g} max_abs_advection_matrix={adv_error:.4g} "
        f"max_abs_S1={constant_error:.4g}"
    )
    assert (
        max(velocity_error, raw_error, graph_error, adv_error, constant_error) < 5e-12
    )


if __name__ == "__main__":
    hashes = stamp()
    for d in (2, 3):
        run(d)
    assert hashes == stamp()
    print("PASS")
