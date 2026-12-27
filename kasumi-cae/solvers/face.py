"""KASUMI graph pressure correction on curved simplices.

B is oriented outward here. The graph Laplacian is unchanged by reversing
B and the sign of its dual multiplier. Each outlet connects to one fixed
reservoir, while edges with prescribed flux are omitted from the solve.
"""

from __future__ import annotations

import math
from itertools import combinations

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import splu

from .lift import DivergenceLift
from .orientation import certify, conforming, corners
from .simplex import basis, geometry, quadrature


class Faces:
    def __init__(self, grid):
        self.grid = g = grid
        d, n = g.d, g.m
        conforming(g.nodes, d, g.boundary)
        raw = corners(g.nodes, d)
        sorted_faces = np.sort(raw, axis=1)
        keys, owner, index, count = np.unique(
            sorted_faces,
            axis=0,
            return_index=True,
            return_inverse=True,
            return_counts=True,
        )
        index = index.ravel()
        if np.any(count > 2):
            raise ValueError("一つの面を三つ以上の要素が共有しています。")
        # Each simplex induces its cell orientation times (-1)^local on
        # the opposite facet. Compare in sorted vertex order. Flux equality
        # alone cannot detect two same-side cells at zero velocity.
        positive = getattr(g, "positive", None)
        if positive is None:
            _, _, positive = certify(
                g.points, g.nodes, basis(np.eye(d + 1))[1], orientations=True
            )
        slot = np.arange(index.size)
        sense = np.repeat(positive, d + 1) ^ ((slot % (d + 1)) % 2 == 1)
        for a, b in combinations(range(d), 2):
            sense ^= raw[:, a] > raw[:, b]
        if np.any((owner[index] != slot) & (sense == sense[owner[index]])):
            raise ValueError("共有面の両要素が同じ側にあり、外向きが一致しています。")
        self.bubble = DivergenceLift(g)
        self.keys, self.idx = keys, index.reshape(n, d + 1)
        self.owner, self.local = np.divmod(owner, d + 1)
        self.sign = np.where(owner[index] == np.arange(len(index)), 1.0, -1.0).reshape(
            n, d + 1
        )
        self.B = sp.csr_matrix(
            (self.sign.ravel(), (np.arange(index.size) // (d + 1), index)),
            shape=(n, len(keys)),
        )
        lookup = {
            tuple(k): name
            for k, name in zip(np.sort(g.boundary[:, :d], axis=1), g.labels)
        }
        if len(lookup) != len(g.labels) or set(lookup) != {
            tuple(k) for k in keys[count == 1]
        }:
            raise ValueError("境界の重複または未指定の外面があります。")
        labels = np.full(len(keys), "", dtype="U48")
        for k in np.flatnonzero(count == 1):
            labels[k] = lookup[tuple(keys[k])]
        self.labels = labels
        self.free = (count == 2) | (labels == "outlet")
        self.trace = self.B[:, self.free]
        self.inlet = labels == "inlet"
        self.outlet = labels == "outlet"
        self.body = labels == "body"

        # Quadratic face shape functions integrated against oriented vector area.
        self.moment = np.zeros((len(keys), g.np2, d))
        self.area = np.zeros(len(keys))
        self.center = np.zeros((len(keys), d))
        # P2 trace, two P2 factors and vector area of degree d-1.
        fl, fw = quadrature(d - 1, d + 2)
        self.flux_weights = fw * math.factorial(d - 1)
        self.quad = []
        for side in range(d + 1):
            select = np.flatnonzero(self.local == side)
            cells = self.owner[select]
            l = np.insert(fl, side, 0.0, axis=1)
            phi, df = basis(l)
            _, det, inv = geometry(g.coords[cells], df)
            normal = inv.sum(axis=2) if side == 0 else -inv[:, :, side - 1, :]
            nds = (det * fw)[:, :, None] * normal
            self.moment[select] = phi.T @ nds
            ds = np.linalg.norm(nds, axis=2)
            area = self.area[select] = ds.sum(axis=1)
            self.center[select] = (
                np.einsum("kqa,kq->ka", phi[None] @ g.coords[cells], ds) / area[:, None]
            )
            # Preserve only boundary data for stress/heat recovery.
            at = np.flatnonzero(count[select] == 1)
            self.quad.append((select[at], l, phi, df, nds[at]))
        self.fnodes = g.nodes[self.owner]
        # Lump the normal inertia on each face by equal shares of the
        # incident element volumes. W is inverse mass in flux coordinates.
        self.W = (d + 1) * self.area**2 / (abs(self.B).T @ g.vol)
        self.w = self.W[self.free]
        A = self.trace.multiply(self.w[None]) @ self.trace.T
        components, cc = sp.csgraph.connected_components(A, directed=False)
        live = np.unique(cc[self.owner[self.outlet]])
        if components != 1 or len(live) != 1:
            raise ValueError(
                "閉じた流体領域が含まれます。入口から出口まで一つの流路にしてください。"
            )
        self.solver = splu(A.tocsc(), permc_spec="MMD_AT_PLUS_A")

    def raw(self, state):
        return np.einsum("fia,fia->f", self.moment, state[self.fnodes])

    def project(self, predictor):
        """Return both stored face rates and an impulse on the cell graph."""
        rhs = self.B @ predictor
        psi = self.solver.solve(rhs)
        f = predictor.copy()
        f[self.free] -= self.w * (self.trace.T @ psi)
        return f, psi

    def lift(self, change):
        """Push one RT0 correction per simplex through its curved Piola map."""
        g = self.grid
        delta = change[self.idx] * self.sign
        vec = delta.sum(axis=1)[:, None, None] * g.lam[None, :, 1:] - delta[:, None, 1:]
        return (math.factorial(g.d - 1) / g.det)[:, :, None] * np.einsum(
            "kqab,kqb->kqa", g.J, vec
        )

    def velocity(self, state):
        raw = self.raw(state)
        f, psi = self.project(raw)
        self.change = np.subtract(f, raw)
        w = (
            self.grid.integrate(state)
            + self.lift(self.change)
            + self.bubble.delta(state)
        )
        return w, f, psi, raw

    def boundary_flux(self, velocity, f, raw):
        """Quadrature-weighted signed flow including the RT trace increment."""
        g = self.grid
        fw = self.flux_weights
        for selection, l, phi, df, nds in self.quad:
            owners = self.owner[selection]
            xq = phi[None] @ g.coords[owners]
            trace = phi[None] @ velocity[g.nodes[owners]]
            rate = np.sum(trace * nds, axis=-1) + (f - raw)[selection, None] * fw
            yield selection, owners, xq, trace, rate, l, phi, df, nds

    def advection(self, velocity, field, f, raw, skew=True):
        """Use corrected velocities and normal moments for the same Oseen operator."""
        g = self.grid
        prod = np.einsum("kqia,kqa->kqi", g.grad, field)
        vol = g.phi.T @ (prod * g.weights[:, :, None])
        mat = vol - vol.transpose(0, 2, 1) if skew else -vol.transpose(0, 2, 1).copy()
        for _, own, _, _, rate, _, phi, _, _ in self.boundary_flux(velocity, f, raw):
            mat[own] += phi.T @ (phi[None] * rate[:, :, None])
        return g.assemble(mat * (0.5 if skew else 1.0))
