"""Independent exact graph solve and cubic reaction cubature on small grids."""

import itertools
import random
import unittest
from fractions import Fraction as F

import numpy as np

from solvers.certify import Graph, contrast


def fixture(d, seed):
    # Triangular annulus with 3 inner and 3 outer vertices.
    cells = []
    for a in range(3):
        b = (a + 1) % 3
        cells.extend([(a, b, a + 3), (a + 3, b, b + 3)])
    if d == 3:
        extruded = []
        for tri in cells:
            i, j, k = sorted(tri)
            extruded.extend(
                [(i, j, k, k + 6), (i, j, j + 6, k + 6), (i, i + 6, j + 6, k + 6)]
            )
        cells = extruded
    body = set([0, 1, 2, 6, 7, 8] if d == 3 else [0, 1, 2])
    N = max(max(c) for c in cells) + 1
    mids = {}
    nodes = []
    faces = {}
    idx = []
    sign = []
    for c in cells:
        row = list(c)
        for pair in itertools.combinations(c, 2):
            pair = tuple(sorted(pair))
            k = mids.setdefault(pair, N + len(mids))
            row.append(k)
            if set(pair) <= body:
                body.add(k)
        nodes.append(row)
        fs = [tuple(sorted(c[:i] + c[i + 1 :])) for i in range(d + 1)]
        sign.append([1 if f not in faces else -1 for f in fs])
        idx.append([faces.setdefault(f, len(faces)) for f in fs])
    idx = np.array(idx)
    rng = np.random.default_rng(seed)
    raw = rng.normal(size=len(faces))
    weight = rng.uniform(0.125, 8.0, size=len(faces))
    free = np.bincount(idx.ravel()) == 2
    # The outer face from 3 to 4 supplies a nonzero affine load,
    # the remaining outer faces lead to the slack vertex.
    for verts, j in faces.items():
        ids = {v % 6 for v in verts}
        if ids in ({4, 5}, {3, 5}):
            free[j] = True
        if not free[j] and ids != {3, 4}:
            raw[j] = 0.0
    stored = raw.copy()
    stored[free] += rng.normal(size=sum(free))
    return {
        "raw": raw,
        "stored": stored,
        "weight": weight,
        "free": free,
        "nodes": np.array(nodes),
        "face": idx,
        "sign": np.array(sign),
        "body": np.array(sorted(body)),
        "velocity": rng.normal(size=(N + len(mids), d)),
        "pressure": rng.normal(size=len(cells)),
    }


def oracle(data):
    # Assemble the entire incidence from the local sign tables. Compute
    # unconstrained right-hand side including prescribed boundary faces.
    raw = list(map(F, data["raw"]))
    weight = list(map(F, data["weight"]))
    n, m = len(data["nodes"]), len(raw)
    B = [[0] * m for _ in range(n)]
    for k, row in enumerate(data["face"]):
        for f, s in zip(row, data["sign"][k]):
            B[k][f] = int(s)
    A = [
        [
            sum(a * b * w for a, b, w, free in zip(r, q, weight, data["free"]) if free)
            for q in B
        ]
        + [sum(a * t for a, t in zip(r, raw))]
        for r in B
    ]
    # Dense Gauss-Jordan over Q. No tree, floating solve or stored pressure.
    for i in range(n):
        row = [x / A[i][i] for x in A[i]]
        for j in range(n):
            if j != i and A[j][i]:
                b = A[j][i]
                A[j] = [v - b * x for v, x in zip(A[j], row)]
        A[i] = row
    pressure = [r[-1] for r in A]
    f = [
        t - w * sum(p * a for p, a in zip(pressure, col)) if free else t
        for t, w, col, free in zip(raw, weight, zip(*B), data["free"])
    ]
    if any(sum(x * y for x, y in zip(r, f)) for r in B):
        raise ValueError("Not balanced")
    return f


def cubic(d):
    n = d + 1
    yield [F(1, n)] * n, F(-n * n, 4 * (n + 1))
    for k in range(n):
        yield (
            [F(3 if i == k else 1, n + 2) for i in range(n)],
            F((n + 2) ** 2, 4 * n * (n + 1)),
        )


def functional(data, delta):
    # Evaluate the two skew terms independently via the cubic Hammer rule.
    # The top degree cancels in the antisymmetric product.
    u = [[F(t) for t in r] for r in data["velocity"]]
    d = len(u[0])
    test = set(data["body"])
    force = [F(0)] * d
    for k, ids in enumerate(data["nodes"]):
        local = [
            delta[f] * int(sign) for sign, f in zip(data["sign"][k], data["face"][k])
        ]
        if not test.intersection(ids):
            continue
        for bary, w in cubic(d):
            v = [sum(local) * x - t for x, t in zip(bary, local)]
            phi = [x * (2 * x - 1) for x in bary]
            grad = [(4 * x - 1) * g for x, g in zip(bary, v)]
            for a, b in itertools.combinations(range(d + 1), 2):
                phi.append(4 * bary[a] * bary[b])
                grad.append(4 * (bary[a] * v[b] + bary[b] * v[a]))
            c = sum(value for i, value in zip(ids, phi) if i in test)
            dc = sum(value for i, value in zip(ids, grad) if i in test)
            for i, b, g in zip(ids, phi, grad):
                for j in range(d):
                    force[j] += w * u[i][j] * (b * dc - g * c) / (2 * d)
    return force


class ExactProjection(unittest.TestCase):
    def test_manufactured(self):
        n = 0
        for d, seed in itertools.product([2, 3], range(6)):
            data = fixture(d, seed)
            truth = oracle(data)
            for rounded in [False, True]:
                if rounded:
                    data["stored"] = np.array(list(map(float, truth)))
                v = list(map(F, data["stored"]))
                e = [x - y for x, y in zip(v, truth)]
                t = [
                    sum(
                        (x * x - y * y) / F(w)
                        for x, y, w in zip(v, truth, data["weight"])
                    ),
                    sum(x * x / F(w) for x, w in zip(e, data["weight"])),
                    *functional(data, e),
                ]
                self.assertTrue(all(t))
                written = [
                    F(u) + F(s) - g
                    for u, s, g in zip(
                        data["raw"], data["stored"] - data["raw"], truth, strict=True
                    )
                ]
                applied = t[:2] + functional(data, written)
                G = Graph(data)
                linear = [
                    sum(
                        F(a, G.P) * b
                        for a, b in zip(row, itertools.compress(e, data["free"]))
                    )
                    for row in G.goals
                ]
                self.assertEqual(linear, t[2:])
                # Independent floating witness generator, accurate and
                # intentionally wrong pressures must both give valid claims.
                B = np.zeros((G.n, len(data["weight"])))
                for k, r in enumerate(data["face"]):
                    B[k, r] = data["sign"][k]
                B = B[:, data["free"]]
                A = (B * data["weight"][data["free"]]) @ B.T
                rng = random.Random(952 + seed)
                for close in [False, True]:
                    if close:
                        correction = G.improve(lambda x, A=A: np.linalg.solve(A, x), 3)
                    else:
                        correction = np.random.default_rng(333 + seed).normal(
                            size=(1, G.n, 1 + len(G.dual_data()))
                        )
                    result = G.record(correction)
                    labels = result["labels"]
                    choices = [{key: 1} for key in labels]
                    choices.extend(
                        [
                            {key: rng.randint(-30, 30) for key in labels}
                            for _ in range(15)
                        ]
                    )
                    for c in choices:
                        a, b = contrast(result, c)
                        v0 = sum(c.get(key, 0) * x for key, x in zip(labels, t))
                        self.assertLessEqual(a, v0)
                        self.assertLessEqual(v0, b)
                        lo, hi = contrast(result, c, lift=True)
                        v1 = sum(c.get(key, 0) * x for key, x in zip(labels, applied))
                        self.assertLessEqual(lo, v1)
                        self.assertLessEqual(v1, hi)
                        self.assertEqual((v1 - v0, v1 - v0), (lo - a, hi - b))
                        if close:
                            self.assertLess(b - a, F(1, 10**60))
                        n += 1
        self.assertEqual(n, 936)

    def test_reject(self):
        data = fixture(2, 7)
        data["stored"][~data["free"]] += 1.0e-10
        with self.assertRaises(ValueError):
            Graph(data)
        data = fixture(3, 4)
        data["sign"][0, 0] *= -1
        with self.assertRaises(ValueError):
            Graph(data)

    def test_body_at_open_boundary(self):
        for d in (2, 3):
            data = fixture(d, 8)
            data["body"] = np.arange(len(data["velocity"]))
            with self.assertRaisesRegex(ValueError, "open boundary"):
                Graph(data)

    def test_zero_and_correlated(self):
        data = fixture(3, 4)
        data["velocity"][:, 1] = -data["velocity"][:, 0]
        G = Graph(data)
        doc = G.record(np.zeros((1, G.n, 1 + len(G.dual_data()))))
        self.assertEqual(contrast(doc, {"force_x": 1, "force_y": 1}), (0, 0))
        data["pressure"].fill(0.0)
        data["raw"].fill(0.0)
        data["stored"].fill(0.0)
        G = Graph(data)
        doc = G.record(np.zeros((1, G.n, 1 + len(G.dual_data()))))
        for name in doc["labels"]:
            self.assertEqual(contrast(doc, {name: 1}), (0, 0))


if __name__ == "__main__":
    unittest.main()
