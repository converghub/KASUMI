"""Zero-normal polynomial lifting of the unresolved volume divergence.

On the reference d-simplex use H = diag(x) - x x^T. On any face H n=0.
For a monomial x^a of degree m,
    -div(H grad(x^a)) = m(m+d) x^a - sum_j a_j^2 x^(a-e_j).
Inverting this triangular operator on nonconstant coefficients takes
one small matrix, independent of the mesh. A separate graph correction
sets the constant moment, the obstruction to a zero-normal lift.
"""

from __future__ import annotations

from itertools import product

import numpy as np

from .simplex import basis, geometry


def monomials(d):
    return sorted((p for p in product(range(d + 1), repeat=d) if sum(p) <= d), key=sum)


def samples(d):
    points = np.asarray(monomials(d)) / d
    return np.column_stack((1 - points.sum(axis=1), points))


def lift_map(lam):
    d = lam.shape[1] - 1
    orders = monomials(d)
    x = lam[:, 1:]
    grid = samples(d)[:, 1:]
    vand = np.prod(grid[:, None, :] ** np.array(orders)[None, :, :], axis=2)
    L = np.zeros_like(vand)
    L[0, 0] = 1
    deriv = np.zeros((len(x), d, len(orders)))
    for k, a in enumerate(orders[1:], 1):
        m = sum(a)
        L[k, k] = m * (m + d)
        for j in range(d):
            if a[j]:
                low = list(a)
                low[j] -= 1
                L[orders.index(tuple(low)), k] = -(a[j] ** 2)
                deriv[:, j, k] = a[j] * np.prod(x**low, axis=1)
    H = np.eye(d)[None] * x[:, :, None] - x[:, :, None] * x[:, None, :]
    return (H @ deriv) @ np.linalg.inv(vand @ L)


class DivergenceLift:
    def __init__(self, mesh):
        self.mesh = g = mesh
        _, df = basis(samples(g.d))
        _, det, inv = geometry(g.coords, df)
        # Piola divergence of the predicted vector at unisolvent points.
        self.trace = np.einsum("qib,kqba->kqia", df, inv * det[:, :, None, None])
        self.values = lift_map(g.lam)

    def coefficients(self, field):
        return np.einsum("kqia,kia->kq", self.trace, field[self.mesh.nodes])

    def evaluate(self, field):
        values = self.coefficients(field)
        r = values @ self.values.reshape(-1, values.shape[1]).T
        return r.reshape(self.mesh.m, -1, self.mesh.d)

    def delta(self, field):
        g = self.mesh
        return np.einsum("kqab,kqb->kqa", g.J, self.evaluate(field)) / g.det[:, :, None]
