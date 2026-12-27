"""Rational outlet checks. Executed read-only against the solver working tree."""

from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, factorial, floor, lcm, prod
from pathlib import Path
from types import SimpleNamespace

import numpy as np
import polys as P
from check_arithmetic import stamp, trials
from check_domain import Grid, bound, dot, graph

from solvers import face, outlet

F = P.F


def versions():
    return {
        **stamp(),
        "solvers.outlet": sha256(Path(outlet.__file__).read_bytes()).hexdigest(),
    }


def affine_mean(values):
    # Clip the triangle in its (x,y,value) coordinates; fan triangulation
    # integrates each surviving piece at its centroid.
    if len(values) == 2:
        a, b = map(F, values)
        if min(a, b) >= 0:
            return (a + b) / 2
        if max(a, b) <= 0:
            return F(0)
        t = -a / (b - a)
        return (t * max(a, 0) + (1 - t) * max(b, 0)) / 2
    poly = []
    corners = [
        (F(x), F(y), F(c))
        for (x, y), c in zip(((0, 0), (1, 0), (0, 1)), values, strict=True)
    ]
    for u, v in zip(corners, corners[1:] + corners[:1], strict=True):
        if u[2] >= 0:
            poly.append(u)
        if u[2] * v[2] < 0:
            t = u[2] / (u[2] - v[2])
            poly.append(tuple(a + t * (b - a) for a, b in zip(u, v, strict=True)))
    total = F(0)
    for i in range(1, len(poly) - 1):
        x, y, z = poly[0]
        a, b, c = poly[i]
        t, u, v = poly[i + 1]
        area = (a - x) * (u - y) - (b - y) * (t - x)
        assert area >= 0
        total += area * (z + c + v) / 3
    return total


def sorted_words(d):
    return tuple(combinations_with_replacement(range(d), d + 1))


def bounds(net, d):
    # Independent affine interpolation, linear field in physical coordinates
    # followed by degree elevation via the exact monomial oracle.
    words = sorted_words(d)
    corners = [-net[words.index((i,) * (d + 1))] for i in range(d)]
    field = P.add(
        P.constant(d - 1, corners[0]),
        *(
            P.scale(c - corners[0], P.basis(P.unit(d - 1, i)))
            for i, c in enumerate(corners[1:])
        ),
    )
    ref = P.bernstein(field, d - 1, d + 1)
    res = [-z - ref[k] for k, z in zip(words, net, strict=True)]

    def trial(s):
        return affine_mean([s + t for t in corners]) * len(words)

    return (
        max(0, -sum(net), floor(trial(min(res)))),
        min(sum(max(0, -v) for v in net), ceil(trial(max(res)))),
    )


def exact_restrictions(d):
    # Uncompressed tensor map. Sum over all ordered words, never use
    # sorted occurrence counts or a binomial coefficient.
    N = outlet._BASE
    assert N == 8
    words = sorted_words(d)
    assert words == outlet._indices(d)
    oldslots = [
        (w, words.index(tuple(sorted(w)))) for w in product(range(d), repeat=d + 1)
    ]
    count = 0
    for i, j in permutations(range(d), 2):
        for r in range(1, N):
            M = [[N * int(a == b) for b in range(d)] for a in range(d)]
            M[i][i] = N - r
            M[i][j] = r
            for w, entries in zip(words, outlet._restriction(d, i, j, r), strict=True):
                row = [0] * len(words)
                for u, k in oldslots:
                    row[k] += (N - r) * prod(M[s][t] for s, t in zip(w, u, strict=True))
                actual = [0] * len(words)
                for k, v in entries:
                    actual[k] += v
                assert row == actual
                assert sum(row) == (N - r) * N ** (d + 1)
                count += len(row)
    return count


def check_integer(d, rng):
    npos = 0
    for values in product([*range(-4, 5), -(1 << 1100), 1 << 1200], repeat=d):
        a, b = outlet._positive_mean(values)
        assert b > 0 and F(a, b) == affine_mean(values)
        npos += 1
    samples = []
    for values in product(range(-3, 4), repeat=d):
        net = tuple(sum(values[j] for j in w) for w in sorted_words(d))
        samples.append(net)
    for k in range(192):
        samples.append(
            tuple(
                (int(v) << (w % 5 * 111 if k % 2 else 0)) + k % 2
                for w, v in enumerate(rng.integers(-27, 28, len(sorted_words(d))))
            )
        )
    for net in samples:
        actual = outlet._bounds(d, net)
        assert actual == bounds(net, d) and 0 <= actual[0] <= actual[1]
    print(
        f"{d}D polygon_means={npos} exact_restriction_entries={exact_restrictions(d)} "
        f"leaf_intervals={len(samples)}"
    )


def check_traces(d, rng):
    count = hits = nets = 0
    for x, u in trials(d, rng):
        n = d + 1
        nodes = np.arange(len(u))[None]
        g = SimpleNamespace(points=x, nodes=nodes, d=d)
        f = SimpleNamespace(
            outlet=np.ones(n, dtype=bool),
            owner=np.zeros(n, dtype=int),
            local=np.arange(n),
        )
        delta = rng.integers(-23, 24, n) / 128.0
        rates = P.solve_pull(x, u, [F(0)] * n)[3]
        target = [r + F(t) for r, t in zip(rates, delta, strict=True)]
        updated = P.solve_pull(x, u, target)[-1]
        flow = SimpleNamespace(faces=f, g=g, u=u, change=delta)
        table, D = outlet._trace(flow)
        assert D > 0 and len(table) == n
        for j, row in enumerate(table):
            # Restrict a degree-d+1 CELL Bernstein net, including internal lift.
            full = P.bernstein(P.normal(updated, j), d, d + 1)
            expected = [val for key, val in full.items() if j not in key]
            assert expected == [F(t, D) for t in row]
            assert F(sum(row), len(row) * D * factorial(d - 1)) == target[j]
            assert bounds(row, d) == outlet._bounds(d, row)
            count += len(row)
            nets += 1
            hits += int(min(row) < 0 < max(row))
    print(f"{d}D full_cell_trace_entries={count} nets={nets} mixed_sign_nets={hits}")


def analytic_rows(d):
    # The clipped region is a slab a < x < b with a strictly positive
    # polynomial multiplier, or its complement. This includes traces
    # with all corner values positive and a negative interior island.
    rows = []
    oracle = []
    D = 1
    for a, b in [
        (F(1, 7), F(4, 9)),
        (F(19, 64), F(21, 64)),
        (F(0), F(5, 6)),
        (F(1, 2), F(1, 2)),
        (F(0), F(1)),
    ]:
        for sign in (1, -1):
            x = P.basis(P.unit(d - 1, 0))
            k = lambda a: P.constant(d - 1, a)
            poly = P.scale(sign, P.mul(P.sub(x, k(a)), P.sub(x, k(b))))
            for i in range(1, d):
                poly = P.mul(poly, P.add(k(1), P.scale(F(i, 3), x)))
            row = tuple(P.bernstein(poly, d - 1, d + 1).values())
            D = lcm(D, *(c.denominator for c in row))
            rows.append(row)
            if d == 3:
                poly = P.mul(poly, P.sub(k(1), x))

            def primitive(t, poly=poly):
                return sum(c * t ** (e[0] + 1) / (e[0] + 1) for e, c in poly.items())

            slab = primitive(b) - primitive(a)
            oracle.append(-slab if sign > 0 else slab - primitive(F(1)))
    assert all(q >= 0 for q in oracle)
    return [tuple(int(c * D) for c in row) for row in rows], D, oracle


def check_enclose(d):
    rows, D, oracle = analytic_rows(d)
    assert (
        all(rows[0][i] > 0 for i in outlet._corners(d))
        and min(rows[0]) < 0
        and oracle[0] > 0
    )
    widths = []
    for nets, expected in [
        *(([r], q) for r, q in zip(rows, oracle, strict=True)),
        (rows, sum(oracle)),
    ]:
        lo, hi, den = outlet._enclose(d, nets, D)
        assert den == D * len(rows[0]) * factorial(d - 1) * (
            1 << (80 + 3 * 32 * (d + 2))
        )
        assert 0 <= lo <= hi and F(lo, den) <= expected <= F(hi, den)
        assert F(outlet._outward(lo, den, -1)) <= F(lo, den)
        assert F(hi, den) <= F(outlet._outward(hi, den, 1))
        widths.append(float(F(hi - lo, den)))
    print(
        f"{d}D degree_{d + 1}_slabs={len(rows)} and_joint_sum=PASS "
        f"max_width={max(widths):.5g} inward_island={float(oracle[0]):.6g}"
    )


def check_graph(d, rng):
    # Two straight-sided cells with shared P2 data. Affine predictor,
    # so every positive-part face integral is an exact clipped polygon.
    verts = [[0] * d, *[list(P.unit(d, i)) for i in range(d)], list(P.unit(d, 0))]
    verts[-1][0] = -1
    nodes = [[0, *range(1, d + 1)], [0, d + 1, *range(2, d + 1)]]
    points = list(np.array(verts, float))
    mids = {}
    for row in nodes:
        for i, j in combinations(row[: d + 1], 2):
            pair = tuple(sorted((i, j)))
            if pair not in mids:
                mids[pair] = len(points)
                points.append((points[i] + points[j]) / 2)
            row.append(mids[pair])
    g = Grid(np.asarray(points), nodes)
    f = face.Faces(g)
    active = [int(z) for z in np.flatnonzero(f.outlet)]
    assert len(active) == 2 * (d - 1)
    assert sorted(map(int, f.owner[active])) == [0] * (d - 1) + [1] * (d - 1)
    widths = []
    ratios = []
    centers = []
    count = 0
    for it in range(9):
        u = (g.points @ rng.integers(-11, 12, (d, d)) + rng.integers(-7, 8, d)) / 32.0
        raw, Pstar, p, project, W, B = graph(g, f, u)
        assert all(sum(row[k] for row in B) == 1 and W[k] > 0 for k in active)
        q = [p[i] + F((-1) ** i * (it + 1), 4096) for i in range(g.m)]
        Q = project(q)
        S = Q[:]
        for i, row in enumerate(B):
            k = next(k for k in active if row[k])
            S[k] -= dot(row, Q) * row[k]
        assert all(dot(row, S) == 0 for row in B)
        assert sum(S[k] - Pstar[k] for k in active) == 0
        E = sum((a - b) ** 2 / w for a, b, w in zip(S, Q, W, strict=True) if w)
        radius = bound(sum(W[k] for k in active) * E, 85)
        assert sum(abs(2 * Pstar[k] - S[k] - Q[k]) for k in active) <= radius
        corners = {}
        for i, row in enumerate(g.nodes):
            pull = P.solve_pull(g.points[row], u[row], [0] * (d + 1))[2]
            for j, k in enumerate(f.idx[i]):
                if k not in active:
                    continue
                normal = P.normal(pull, j)
                assert all(sum(a) <= 1 for a in normal)
                corners[k] = [
                    P.value(normal, t)
                    for l, t in enumerate(P.nodes(d)[: d + 1])
                    if l != j
                ]
        c = factorial(d - 1)

        def clip(flow, k, c=c, raw=raw, corners=corners):
            return affine_mean([-a - c * (flow[k] - raw[k]) for a in corners[k]]) / c

        def amount(flow):
            return sum(clip(flow, k) for k in active)

        truth = amount(Pstar)
        f.velocity(u)
        flow = SimpleNamespace(g=g, faces=f, u=u, change=f.change)
        issued = [a + F(v) for a, v in zip(raw, f.change, strict=True)]
        lo, hi = map(F, outlet.backflow(flow))
        assert lo <= amount(issued) <= hi
        for w in (
            issued,
            [(a + b) / 2 for a, b in zip(S, Q, strict=True)],
            Q,
            [x + F((-1) ** j * (it + 1), 512) for j, x in enumerate(Q)],
        ):
            h = amount(w)
            for k in active:
                assert abs(2 * (clip(Pstar, k) - clip(w, k)) + Pstar[k] - w[k]) <= abs(
                    Pstar[k] - w[k]
                )
            offset = sum(S[k] - w[k] for k in active) / 2
            R = (sum(abs(S[k] + Q[k] - 2 * w[k]) for k in active) + radius) / 4
            assert abs(truth - h + offset) <= R
            ratios.append(float(abs(truth - h + offset) / R))
            centers.append(abs(offset))
            if w is issued:
                assert abs((lo + hi) / 2 - offset - truth) <= (hi - lo) / 2 + R
                widths.append(float(hi - lo))
            count += 1
    print(
        f"{d}D total_graph_cases={count} outward_live_intervals={len(widths)} "
        f"max_clipping_width={max(widths):.5g} max_centered_ratio={max(ratios):.6g} "
        f"max_abs_offset={float(max(centers)):.6g}"
    )


if __name__ == "__main__":
    hashes = versions()
    for mod, digest in hashes.items():
        print(digest, mod)
    rng = np.random.default_rng(94219)
    for d in (2, 3):
        check_integer(d, rng)
        check_traces(d, rng)
        check_enclose(d)
        check_graph(d, rng)
    assert hashes == versions()
    print("PASS")
