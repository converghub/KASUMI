"""Independent exact checks against frozen KASUMI Python routines."""

import hashlib
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import polys as P

from solvers import face, lift, moments, orientation, reaction, simplex

F = P.F
modules = (simplex, lift, orientation, moments, reaction, face)


def stamp():
    return {
        m.__name__: hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
        for m in modules
    }


def p2order(perm):
    n = len(perm)
    edges = list(combinations(range(n), 2))
    return list(perm) + [
        n + edges.index(tuple(sorted(e))) for e in combinations(perm, 2)
    ]


def integer_net(points):
    d = points.shape[1]
    df = simplex.basis(np.eye(d + 1))[1].astype(int).astype(object)
    pos, s = orientation._dyadic(points)
    J = (pos.T @ df)[None]
    return {
        seq: F(
            int(sum(orientation._mixed(J, q)[0] for q in set(permutations(seq)))),
            len(set(permutations(seq))) * s**d,
        )
        for seq in P.bernstein({}, d, d)
    }


def check_map(d):
    assert lift.monomials(d) == P.powers(d, d)
    test = P.lattice(d, d + 1) + P.nodes(d) + [(F(1, d + 1),) * d]
    lam = np.asarray([(1 - sum(x), *x) for x in test], float)
    actual = lift.lift_map(lam)
    potential, field = P.modes(d)
    expected = np.asarray(
        [[[P.value(w[i], x) for w in field] for i in range(d)] for x in test], float
    )
    error = abs(actual - expected).max()
    assert error < 2e-13, error
    print(
        f"{d}D lift_map columns={len(field)} entries={expected.size} max_abs={error:.3g}",
        f"gradCost_max={float(max(sum(abs(u) * sum(a) for a, u in p.items()) for p in potential)):.8g}",
    )


def check_geometry(d, samples):
    comb_count, moment_count, pos_count, neg_count = 0, 0, 0, 0
    error, valerror, lift_error = 0.0, 0.0, 0.0
    for x, v in samples:
        nodes = np.arange(len(x))[None]
        _, D, _, rates, coeff, interior, _ = P.solve_pull(x, v, [F(0)] * (d + 1))
        det = P.geometry(x)[1]
        expected = P.bernstein(det, d, d)
        actual = integer_net(x)
        assert actual == expected
        comb_count += len(expected)
        ispos = all(c > 0 for c in expected.values())
        isneg = all(c < 0 for c in expected.values())
        assert ispos or isneg
        pos_count += int(ispos)
        neg_count += int(isneg)
        low, high, positive = orientation.certify(
            x, nodes, simplex.basis(np.eye(d + 1))[1], orientations=True
        )
        assert positive.shape == (1,) and bool(positive[0]) == ispos
        lo, hi = min(map(abs, expected.values())), max(map(abs, expected.values()))
        assert F(low[0]) <= lo and hi <= F(high[0])
        assert low[0] == np.nextafter(float(lo), 0.0) and high[0] == np.nextafter(
            float(hi), np.inf
        )
        fids = np.arange(d + 1)[None]
        signs = np.where(fids % 2, -1, 1)
        data = {
            "nodes": nodes,
            "face": fids,
            "sign": signs,
            "velocity": v,
            "raw": np.zeros(d + 1),
        }
        num, den = moments.integrated(data, x)
        assert rates == [
            int(z) * F(a, den) for a, z in zip(num, signs.ravel(), strict=True)
        ]
        moment_count += d + 1
        test = P.nodes(d) + [(F(1, d + 1),) * d]
        lam = np.asarray([(1 - sum(r), *r) for r in test], float)
        g = SimpleNamespace(d=d, m=1, nodes=nodes, coords=x[None], lam=lam)
        op = lift.DivergenceLift(g)
        values = np.asarray([[P.value(p, t) for p in interior] for t in test], float)
        error = max(error, abs(np.asarray(coeff, float) - op.coefficients(v)[0]).max())
        lift_error = max(lift_error, abs(values - op.evaluate(v)[0]).max())
        _, detvals, _ = simplex.geometry(g.coords, simplex.basis(lam)[1])
        valerror = max(
            valerror,
            abs(np.asarray([P.value(D, t) for t in test], float) - detvals[0]).max(),
        )
    assert error < 2e-12 and lift_error < 2e-12 and valerror < 2e-12
    print(
        f"{d}D geometries={pos_count + neg_count} (+{pos_count}/-{neg_count}) "
        f"exact_det_coefficients={comb_count} exact_face_rates={moment_count} "
        f"max_abs_det={valerror:.3g} max_abs_rhs={error:.3g} max_abs_bubble={lift_error:.3g}"
    )


def check_force(d):
    basis = P.shape(d)
    tensor, den = reaction.tensor(d)
    expected = np.zeros(tensor.shape, dtype=object)
    for f in range(d + 1):

        def direction(p, f=f):
            return P.add(
                *(
                    P.mul(
                        P.sub(P.basis(P.unit(d, i)), P.constant(d, int(i + 1 == f))),
                        P.deriv(p, i),
                    )
                    for i in range(d)
                )
            )

        D = [direction(p) for p in basis]
        for a, u in enumerate(basis):
            for b, v in enumerate(basis):
                expr = P.sub(P.mul(v, D[a]), P.mul(u, D[b]))
                expected[f, a, b] = F(factorial(d - 1), 2) * P.integral(expr, d)
    assert den == 2 * factorial(d + 4)
    assert np.all(expected * den == tensor)
    n = len(basis)
    body = [0, n - 1]
    state = (np.arange(n * d).reshape(n, d) - 5) / 32.0
    ids = np.arange(d + 1)[None]
    signs = np.where(ids % 2, -1, 1)
    free = np.arange(d + 1) != 1
    loads = reaction.force_loads(
        np.arange(n)[None], body, state, ids, signs, free, den * 32
    )
    for j in range(d):
        check = [
            sum(expected[f, a, b] * F(state[b, j]) for a in body for b in range(n))
            * int(signs[0, f])
            for f in range(d + 1)
            if free[f]
        ]
        assert check == [F(k, den * 32) for k in loads[j]]
    print(
        f"{d}D frozen_reaction_exact={tensor.size} integer_denominator={den} tested_loads={sum(map(len, loads))}"
    )


def reject_ambiguous():
    pts = np.asarray(P.nodes(2), float)
    x, y = pts.T
    bend = np.stack([0.5 * (x - 0.5) ** 2 - y / 8, (x - 0.5) * y + x / 8], axis=1)
    cut = np.stack([0.5 * (x - 0.375) ** 2 + y / (2**20), (x - 0.375) * y], axis=1)
    for points in [bend, cut]:
        try:
            orientation.certify(points, np.arange(6)[None], simplex.basis(np.eye(3))[1])
        except ValueError as e:
            assert "ヤコビアン" in str(e)
        else:
            raise AssertionError("an ambiguous cell was not rejected")
    D = P.geometry(cut)[1]
    trial = np.vstack(
        (
            simplex.quadrature(2, 4)[0],
            lift.samples(2),
            *[np.insert(simplex.quadrature(1, 4)[0], k, 0.0, axis=1) for k in range(3)],
        )
    )
    vals = [P.value(D, tuple(map(F, p))) for p in trial[:, 1:]]
    hidden = P.value(D, (F(3, 8), F(1, 4)))
    assert min(vals) > 0 and hidden < 0
    print(
        f"ambiguous_rejected=2 folded_positive_probes={len(vals)} "
        f"min_probe={float(min(vals)):.7g} hidden_det={hidden}"
    )


def trials(d, rng):
    size = len(P.nodes(d))
    points = np.asarray(P.nodes(d), float)
    x = points + rng.integers(-1, 2, (size, d)) / 64.0
    v = rng.integers(-31, 32, (size, d)) / 32.0
    for perm in permutations(range(d + 1)):
        ids = p2order(perm)
        yield x[ids], v[ids]
    for _ in range(12):
        perturb = rng.integers(-3, 4, (size, d)) / 128.0
        v = rng.integers(-16, 17, (size, d)) / 16.0
        yield points + perturb, v


if __name__ == "__main__":
    hashes = stamp()
    for mod, digest in hashes.items():
        print(digest, mod)
    rng = np.random.default_rng(47291)
    for d in (2, 3):
        check_map(d)
        check_geometry(d, trials(d, rng))
        check_force(d)
    reject_ambiguous()
    assert stamp() == hashes
    print("PASS")
