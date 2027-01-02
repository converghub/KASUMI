"""Quadratic simplex geometry and face moments for KASUMI pressure correction."""

from __future__ import annotations

from itertools import combinations, product

import numpy as np
import scipy.sparse as sp
from scipy.special import roots_jacobi


def quadrature(d, order=3):
    """Positive tensor rule on the unit simplex, exact through degree 2*order-1."""
    if d not in (1, 2, 3):
        raise ValueError("Unsupported dimension")
    factors = []
    for power in reversed(range(d)):
        u, w = roots_jacobi(order, power, 0)
        factors.append(list(zip((u + 1) / 2, w / 2 ** (power + 1))))
    points, weights = [], []
    for rule in product(*factors):
        p, rem, weight = [], 1.0, 1.0
        for u, w in rule:
            p.append(rem * u)
            rem *= 1 - u
            weight *= w
        points.append([rem, *p])
        weights.append(weight)
    return np.array(points), np.array(weights)


def basis(lam):
    """P2 shape functions and reference derivatives in vertex then edge order."""
    n = lam.shape[1]
    g = np.vstack((-np.ones(n - 1), np.eye(n - 1)))
    i, j = np.array(list(combinations(range(n), 2))).T
    fn = np.hstack((lam * (2 * lam - 1), 4 * lam[:, i] * lam[:, j]))
    df = np.concatenate(
        (
            (4 * lam - 1)[:, :, None] * g,
            4 * (lam[:, i, None] * g[j] + lam[:, j, None] * g[i]),
        ),
        axis=1,
    )
    return fn, df


def vertices(d, local):
    """Indices of all P2 nodes on a simplex face opposite vertex local."""
    ids = [k for k in range(d + 1) if k != local]
    ids += [
        d + 1 + m
        for m, pair in enumerate(combinations(range(d + 1), 2))
        if local not in pair
    ]
    return ids


def geometry(coords, deriv):
    # J has physical rows and reference columns.
    jac = np.einsum("kia,qib->kqab", coords, deriv, optimize=True)
    if coords.shape[2] == 2:
        a, b = jac[:, :, 0, 0], jac[:, :, 0, 1]
        c, d = jac[:, :, 1, 0], jac[:, :, 1, 1]
        det = a * d - b * c
        adj = np.stack((d, -b, -c, a), axis=-1).reshape(jac.shape)
    else:
        a, b, c = [jac[:, :, :, j] for j in range(3)]
        adj = np.stack((np.cross(b, c), np.cross(c, a), np.cross(a, b)), axis=2)
        det = np.sum(a * adj[:, :, 0, :], axis=-1)
    if (
        not np.isfinite(det).all()
        or (abs(det) < 1e-16).any()
        or (det * det[:, :1] <= 0).any()
    ):
        raise ValueError(
            "曲面要素に反転か極小体積があります。物体の隙間と格子幅を見直してください。"
        )
    return jac, abs(det), adj / det[:, :, None, None]


def split_fixed(points, nodes, parts, fixed):
    """Divide an all-Dirichlet simplex at its barycentre.

    An isolated corner pressure basis in such a tetrahedron can have
    identically zero action on the free velocities. Preserve each old
    boundary face exactly and restrict the same P2 map to the children.
    """
    split = fixed[nodes].all(axis=1)
    if not split.any():
        return points, nodes, parts, 0
    parent = nodes[split]
    n = points.shape[1] + 1
    c = np.ones((1, n)) / n
    bary = np.vstack((c, (np.eye(n) + c) / 2))
    extra = (basis(bary)[0][None] @ points[parent]).reshape(-1, n - 1)
    first = len(points) + np.arange(len(parent), dtype=nodes.dtype) * (n + 1)
    kids = []
    for omitted in range(n):
        child = parent.copy()
        child[:, omitted] = first
        for e, (i, j) in enumerate(combinations(range(n), 2)):
            if omitted == i or omitted == j:
                child[:, n + e] = first + 1 + (j if omitted == i else i)
        kids.append(child)
    return (
        np.vstack((points, extra)),
        np.vstack([nodes[~split], *kids]),
        np.concatenate([parts[~split]] + [parts[split]] * n),
        len(parent),
    )


class MeshCapacityError(ValueError):
    """A mesh can be retried with a shorter transition away from the body."""

    def __init__(self, cells):
        self.cells = cells
        super().__init__(
            f"格子が大きすぎます（{cells:,} 要素）。寸法と最小隙間を確認し、分割数を減らしてください。"
        )


class Mesh:
    """Dimensionless, curved P2 mesh with boundary names and P1 pressure nodes."""

    def __init__(self, mesh):
        mesh.SecondOrder()
        self.points = x = np.array(mesh.Coordinates(), dtype=float, copy=True)
        self.d = d = x.shape[1]
        cells = getattr(mesh, f"Elements{d}D")().NumPy()
        faces = getattr(mesh, f"Elements{d - 1}D")().NumPy()
        reorder = [0, 1, 2, 5, 4, 3] if d == 2 else list(range(10))
        self.nodes = nodes = cells["nodes"][:, reorder].astype(np.int32) - 1
        self.n, self.np2, self.m = len(x), nodes.shape[1], len(nodes)
        if self.m == 0 or nodes.min() < 0 or nodes.max() >= self.n:
            raise ValueError("二次格子の接続を生成できません。")
        limit = 90000 if d == 2 else 24000
        if self.m > limit:
            raise MeshCapacityError(self.m)
        regions = mesh.GetRegionNames(dim=d)
        self.parts = np.array(regions or ["fluid"])[cells["index"] - 1]
        self.labels = np.array(mesh.GetRegionNames(dim=d - 1))[faces["index"] - 1]
        self.boundary = faces["nodes"].astype(np.int32) - 1
        if d == 3:
            self.boundary = self.boundary[:, [0, 1, 2, 5, 4, 3]]
        self.bnodes = {
            label: np.unique(self.boundary[self.labels == label])
            for label in np.unique(self.labels)
        }
        if any(k not in self.bnodes for k in ("inlet", "wall", "outlet")):
            raise ValueError("流入、流出、壁の各境界を設定できません。")
        fixed = np.zeros(len(x), bool)
        for name, ids in self.bnodes.items():
            if name != "outlet":
                fixed[ids] = True
        x, nodes, self.parts, self.splits = split_fixed(x, nodes, self.parts, fixed)
        self.points, self.nodes, self.n, self.m = x, nodes, len(x), len(nodes)
        if self.m > limit:
            raise MeshCapacityError(self.m)
        if len(np.unique(nodes)) != self.n:
            raise ValueError("接続のない節点があります。")
        self.vtx, self.pnodes = np.unique(nodes[:, : d + 1], return_inverse=True)
        self.np1 = len(self.vtx)
        self.pnodes = self.pnodes.reshape(self.m, d + 1)
        self.coords = x[nodes]
        from .orientation import certify

        self.det_lo, self.det_hi, self.positive = certify(
            x, nodes, basis(np.eye(d + 1))[1], orientations=True
        )
        # Degree (d+4) for skew convection after Piola cancellation.
        self.lam, weights = quadrature(d, 4)
        self.phi, df = basis(self.lam)
        self.J, self.det, inv = geometry(self.coords, df)
        self.weights = self.det * weights
        self.vol = self.weights.sum(axis=1)
        self.grad = np.einsum("qib,kqba->kqia", df, inv)
        self.xyq = self.phi[None] @ self.coords

    def assemble(self, local, p=False, q=False):
        """Accumulate an array of element matrices to a sparse matrix."""
        rows, n = (self.pnodes, self.np1) if p else (self.nodes, self.n)
        cols, m = (self.pnodes, self.np1) if q else (self.nodes, self.n)
        r = np.broadcast_to(rows[:, :, None], local.shape)
        c = np.broadcast_to(cols[:, None, :], local.shape)
        return sp.coo_matrix(
            (local.ravel(), (r.ravel(), c.ravel())), shape=(n, m)
        ).tocsr()

    def integrate(self, nodal):
        """Evaluate P2 nodal vector fields at quadrature points."""
        return np.einsum("qi,kia->kqa", self.phi, nodal[self.nodes], optimize=True)

    def derivative(self, u):
        return np.einsum("kqia,kib->kqba", self.grad, u[self.nodes])

    def laplace(self):
        g = self.grad.transpose(0, 2, 1, 3).reshape(self.m, self.np2, -1)
        left = (self.grad * self.weights[:, :, None, None]).transpose(0, 2, 1, 3)
        return self.assemble(left.reshape(g.shape) @ g.transpose(0, 2, 1))

    def divergence(self):
        out = []
        for j in range(self.d):
            local = self.lam.T @ (self.grad[:, :, :, j] * self.weights[:, :, None])
            out.append(self.assemble(local, p=True))
        return out
