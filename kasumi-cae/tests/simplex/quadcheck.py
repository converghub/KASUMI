"""One P2 element manufactured residual for the inlet/outlet term."""

from itertools import combinations

import numpy as np

from solvers import face, simplex


class Grid:
    def __init__(self, a, order):
        I = np.eye(4)
        lam = np.vstack([I, [(I[i] + I[j]) / 2 for i, j in combinations(range(4), 2)]])
        self.lam, w = simplex.quadrature(3, order)
        self.d, self.m, self.n, self.np2 = 3, 1, 10, 10
        self.nodes = np.array([range(10)])
        self.boundary = np.array([simplex.vertices(3, j) for j in range(4)])
        self.labels = np.array(["outlet", "wall", "wall", "wall"])
        x, y, z = lam[:, 1:].T
        self.points = np.array([(1 + a * y) * x, y, (1 + a * y) * z]).T
        self.coords = self.points[None]
        self.phi, df = simplex.basis(self.lam)
        self.J, self.det, inv = simplex.geometry(self.coords, df)
        self.weights = self.det * w[None]
        self.vol = self.weights.sum(axis=1)
        self.grad = np.einsum("qib,kqba->kqia", df, inv)
        self.test = y**2
        self.state = np.column_stack((np.zeros(10), self.test, np.zeros(10)))

    assemble = simplex.Mesh.assemble
    integrate = simplex.Mesh.integrate


def run(a, volOrder, faceOrder):
    g = Grid(a, volOrder)
    original = face.quadrature
    try:
        if faceOrder is not None:
            face.quadrature = lambda d, order=3: simplex.quadrature(d, faceOrder)
        f = face.Faces(g)
    finally:
        face.quadrature = original
    vel, q, _, raw = f.velocity(g.state)
    S = f.advection(g.state, vel, q, raw)
    w = np.asarray(S @ np.ones(10))
    predicted = -(a**2) / 9800 if faceOrder == 3 else 0.0
    print(
        f"a={a:4} volume={volOrder} face={faceOrder} raw={np.sum(raw):.10g} graph={np.linalg.norm(f.B @ q):.2e} tested={g.test @ w:.12g} predicted={predicted:.12g} max={np.max(np.abs(w)):.4g}"
    )
    assert abs(g.test @ w - predicted) < 5e-13
    if faceOrder is None:
        assert len(f.flux_weights) == 25
        assert np.max(np.abs(w)) < 5e-13


if __name__ == "__main__":
    for a in (0.0, 0.5, 1.0):
        for f in (3, 4, 5):
            run(a, 3, f)
        run(a, 4, None)
